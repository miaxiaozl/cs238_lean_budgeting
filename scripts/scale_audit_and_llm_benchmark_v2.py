"""Audited End-to-End Lean 4.8.0-rc1 Audit + Open LLM Prover + Pooled Cost-Forward QMDP Benchmark (v2).

Incorporates all fixes from dual code audits (Colab GPU/LLM + Evaluation/POMDP):
  1. GPU-aware HuggingFace loader (T4 4-bit fp16 vs L4/A100 native bf16), left-padding,
     raw-completion prompts (no chat template), `stop_strings=["```"]`, OOM micro-batch
     backoff, nested-`by`-safe `extract_tactic_body`, and uncommented `sorry`/`admit` filter.
  2. Honest CUDA-synchronized amortized GPU timing (`generation_s = t_batch / bs`) logged
     separately from `lean_s` (`proof_s = generation_s + lean_s`), plus duplicate-tactic cache.
  3. Two-level resumable `CheckpointLogger` (flush + fsync per record; safe for Colab Drive
     mounts and reconnects) for BOTH `--phase audit` and `--phase llm`.
  4. Pooled stochastic LLM arm replay (`PooledBenchmarkEnv`) with Common Random Numbers (CRN)
     mapping `llm_00..15` -> shared `(group, llm_prove)` / `(group, llm_disprove)` Beta
     posteriors, responsibility-weighted EM updates, and correlation-dampened Bayes updates.
  5. Zero-leakage cluster-deduped splits: Protocol A (`mixed_id`) and Protocol B
     (`resolved_to_unresolved`), keeping uncertified statements in eval.
  6. Exact pure-Python real-world metrics: `mean_certified` (prove/disprove/cex/llm),
     `compute_to_match` (seconds & calls + speedup), `oracle_gap_closed` (final & step-AUC),
     and `planning_overhead_pct`.

Usage:
  # 1. Resumable 1,200-statement live Lean 4.8.0-rc1 audit (CPU):
  PYTHONPATH=src python3 scripts/scale_audit_and_llm_benchmark_v2.py --phase audit --limit 1200

  # 2. Resumable Colab GPU LLM prover + cheap formal disprovers (T4/L4/A100):
  PYTHONPATH=src python3 scripts/scale_audit_and_llm_benchmark_v2.py --phase llm \
      --model deepseek-ai/DeepSeek-Prover-V1.5-RL --samples 16 --n-train 40 --n-test 60 \
      --out-dir /content/drive/MyDrive/cs238_lean_budgeting/results/scale_audit_1000

  # 3. Zero-leakage pooled evaluation of Cost-Forward QMDP vs canonical baselines:
  PYTHONPATH=src python3 scripts/scale_audit_and_llm_benchmark_v2.py --phase eval \
      --out-dir /content/drive/MyDrive/cs238_lean_budgeting/results/scale_audit_1000
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import re
import sys
import time
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean4_certify_workbook import build_disproof_tactics
from lean_workbook_probe import (
    SAFE_ENV,
    check_hyps,
    eval_goal_margin,
    make_checker,
    project_eq_constraints,
)
from lean_budgeting.data import REVISION, namespaces_for, proposition_from_declaration
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier


def run_live_tool(prop: str, spec, direction: str, tactic: str, seed: int = 238):
    """Execute one fast symbolic/numerical counterexample probe and measure wall-clock time."""
    t0 = time.perf_counter()
    rng = random.Random(seed)
    if spec is None or spec["mode"] != "forall":
        if spec is not None and spec["mode"] == "closed_eq" and tactic == "sign_probe":
            try:
                lv = eval(spec["l_code"], SAFE_ENV, {})
                rv = eval(spec["r_code"], SAFE_ENV, {})
                if abs(lv - rv) > 1e-5:
                    return "certified", time.perf_counter() - t0, f"closed_neq: {lv:.6f}!={rv:.6f}"
            except Exception:
                pass
        return "failed", time.perf_counter() - t0, "unparsed_or_non_forall"
    pool = [-1.0, 0.0, 1.0, 2.0] if tactic == "sign_probe" else [-24.0, -3.0, -2.0, -1.0, -0.5, 0.2, 0.5, 1.0, 2.0, 3.0, 10.0, 41.0]
    n_trials = 40 if tactic == "sign_probe" else 180
    for _ in range(n_trials):
        vals = {}
        for v, ty in spec["vars"].items():
            x = rng.choice(pool)
            if ty in ("ℕ", "Nat"):
                x = abs(int(round(x)))
            elif ty in ("ℤ", "Int"):
                x = int(round(x))
            vals[v] = x
        proj = project_eq_constraints(spec, vals)
        if proj is None or not check_hyps(spec, proj):
            continue
        ok, viol = eval_goal_margin(spec, proj)
        if not ok:
            pt_str = {k: (round(v, 4) if isinstance(v, float) else v) for k, v in proj.items()}
            return "certified", time.perf_counter() - t0, f"counterexample(viol={viol:.4g}): {pt_str}"
    return "failed", time.perf_counter() - t0, "no_counterexample"

DEFAULT_OUT = ROOT / "results/scale_audit_1000"

DEFAULT_HEADER = (
    "import Mathlib\n"
    "import Aesop\n"
    "set_option maxHeartbeats 0\n"
    "open BigOperators Real Nat Topology Rat\n"
)


# ---------------------------------------------------------------------------
# Lean 4.8.0-rc1 Session Helper (macOS + Colab Linux safe)
# ---------------------------------------------------------------------------

def make_lean_session(timeout_s: float = 20.0) -> PersistentLeanVerifier:
    local_lake = ROOT / ".tools/elan/bin/lake"
    elan_home = (ROOT / ".tools/elan") if local_lake.exists() else None
    if elan_home is not None:
        elan_bin = str(elan_home / "bin")
        if elan_bin not in os.environ.get("PATH", "").split(os.pathsep):
            os.environ["PATH"] = f"{elan_bin}{os.pathsep}{os.environ.get('PATH', '')}"
    return PersistentLeanVerifier(
        project=ROOT / ".tools/mathlib",
        repl=ROOT / ".tools/repl",
        lake=local_lake if local_lake.exists() else "lake",
        timeout_s=timeout_s,
        elan_home=elan_home,
    )


# ---------------------------------------------------------------------------
# 1. GPU-Aware Model Loader, Prompt Builder & Safe Tactic Extraction
# ---------------------------------------------------------------------------

def load_prover(model_id: str, force_4bit: Optional[bool] = None):
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig

    cuda_ok = torch.cuda.is_available()
    bf16_ok = cuda_ok and torch.cuda.is_bf16_supported()
    vram_gb = (
        torch.cuda.get_device_properties(0).total_memory / (1024**3)
        if cuda_ok else 0.0
    )
    use_4bit = (vram_gb < 20.0) if force_4bit is None else force_4bit
    compute_dtype = torch.bfloat16 if bf16_ok else torch.float16

    print(
        f"[prover] model={model_id} | cuda={cuda_ok} | vram={vram_gb:.1f}GB | "
        f"bf16={bf16_ok} | 4bit={use_4bit} | dtype={compute_dtype}",
        flush=True,
    )

    tokenizer = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token = tokenizer.eos_token

    load_kwargs: Dict[str, Any] = {"device_map": "auto", "trust_remote_code": True}
    if use_4bit:
        load_kwargs["quantization_config"] = BitsAndBytesConfig(
            load_in_4bit=True,
            bnb_4bit_quant_type="nf4",
            bnb_4bit_use_double_quant=True,
            bnb_4bit_compute_dtype=compute_dtype,
        )
    else:
        load_kwargs["torch_dtype"] = compute_dtype

    model = AutoModelForCausalLM.from_pretrained(model_id, **load_kwargs)
    model.eval()
    model.generation_config.pad_token_id = tokenizer.pad_token_id
    micro_bs = 4 if vram_gb < 20.0 else (8 if vram_gb < 35.0 else 16)
    return model, tokenizer, micro_bs


def build_prompt(
    model_id: str,
    proposition: str,
    direction: str,
    header: str = DEFAULT_HEADER,
    cot: Optional[bool] = None,
) -> str:
    """Raw-completion prompt matching DeepSeek-Prover-V1.5-RL and Goedel-Prover-SFT."""
    use_cot = ("goedel" in model_id.lower()) if cot is None else cot
    goal = proposition.strip() if direction == "prove" else f"¬ ({proposition.strip()})"
    formal_stmt = f"theorem target : {goal} := by"
    instruction = (
        "Complete the following Lean 4 code with explanatory comments preceding each line of code:\n\n"
        if use_cot
        else "Complete the following Lean 4 code:\n\n"
    )
    return f"{instruction}```lean4\n{header.strip()}\n\n{formal_stmt}\n"


def extract_tactic_body(completion_only: str) -> str:
    """Extract tactic body from newly generated tokens only, preserving nested `:= by`."""
    text = completion_only.split("```", 1)[0]
    stripped = text.lstrip()
    if re.match(r"^(?:theorem|lemma|example)\b", stripped):
        m = re.search(r":=\s*by\b", stripped)
        if m:
            text = stripped[m.end():]
    lines = text.splitlines()
    while lines and not lines[0].strip():
        lines.pop(0)
    return "\n".join(lines).rstrip()


def has_uncommented_sorry(tactic_body: str) -> bool:
    no_block = re.sub(r"/-.*?-/", "", tactic_body, flags=re.DOTALL)
    no_line = re.sub(r"--.*", "", no_block)
    return bool(re.search(r"\b(?:sorry|admit)\b", no_line))


def generate_k_samples(
    model,
    tokenizer,
    prompt: str,
    k: int,
    micro_batch_size: int,
    max_new_tokens: int = 512,
    temperature: float = 0.8,
    top_p: float = 0.95,
) -> List[Dict[str, Any]]:
    """Generates k samples in OOM-safe micro-batches with CUDA-synchronized amortized timing."""
    import torch

    results: List[Dict[str, Any]] = []
    remaining = k
    cur_bs = max(1, min(micro_batch_size, k))
    cuda_ok = torch.cuda.is_available()

    while remaining > 0:
        bs = min(cur_bs, remaining)
        enc = tokenizer([prompt] * bs, return_tensors="pt", padding=True).to(model.device)
        prompt_len = enc["input_ids"].shape[1]

        try:
            if cuda_ok:
                torch.cuda.synchronize()
            t0 = time.perf_counter()

            with torch.inference_mode():
                out = model.generate(
                    **enc,
                    do_sample=True,
                    temperature=temperature,
                    top_p=top_p,
                    max_new_tokens=max_new_tokens,
                    stop_strings=["```"],
                    tokenizer=tokenizer,
                    pad_token_id=tokenizer.pad_token_id,
                )

            if cuda_ok:
                torch.cuda.synchronize()
            t_batch = time.perf_counter() - t0

            new_tokens = out[:, prompt_len:]
            decoded = tokenizer.batch_decode(new_tokens, skip_special_tokens=True)
            for seq_ids, raw_text in zip(new_tokens, decoded):
                n_tok = int((seq_ids != tokenizer.pad_token_id).sum().item())
                results.append({
                    "raw_completion": raw_text,
                    "tactic": extract_tactic_body(raw_text),
                    "gen_tokens": n_tok,
                    "generation_s": t_batch / bs,
                    "gen_batch_wall_s": t_batch,
                    "gen_batch_size": bs,
                })

            remaining -= bs
            del enc, out, new_tokens
            if cuda_ok:
                torch.cuda.empty_cache()

        except torch.cuda.OutOfMemoryError:
            del enc
            if cuda_ok:
                torch.cuda.empty_cache()
            if cur_bs == 1:
                raise
            cur_bs = max(1, cur_bs // 2)
            print(f"[oom] reducing micro-batch size to {cur_bs}", flush=True)

    return results


# ---------------------------------------------------------------------------
# 2. Resumable Checkpoint Logger (Drive-Safe flush + fsync)
# ---------------------------------------------------------------------------

class CheckpointLogger:
    def __init__(self, jsonl_path: Path):
        self.path = Path(jsonl_path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.seen_triples: Set[Tuple[str, str, str]] = set()
        self.cached_outcome: Dict[Tuple[str, str, str], Dict[str, Any]] = {}
        self.counts_by_stmt_fam: Counter[Tuple[str, str]] = Counter()
        self._load_existing()

    def _load_existing(self) -> None:
        if not self.path.exists():
            return
        with self.path.open("r", encoding="utf-8") as f:
            for line_no, line in enumerate(f, 1):
                line = line.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                except json.JSONDecodeError:
                    print(f"[resume] skipping truncated line {line_no} in {self.path}", flush=True)
                    continue
                sid = rec["statement_id"]
                tac = rec.get("proof", "")
                direction = rec["direction"]
                fam = canonical_family(rec["settings"]["tactic"], direction)
                key = (sid, tac, direction)
                self.seen_triples.add(key)
                self.cached_outcome[key] = rec.get("verification", {})
                self.counts_by_stmt_fam[(sid, fam)] += 1

    def remaining(self, statement_id: str, family: str, target_k: int) -> int:
        return max(0, target_k - self.counts_by_stmt_fam[(statement_id, family)])

    def get_cached(self, statement_id: str, proof_body: str, direction: str) -> Optional[Dict[str, Any]]:
        return self.cached_outcome.get((statement_id, proof_body, direction))

    def append(self, record: dict) -> None:
        sid = record["statement_id"]
        tac = record.get("proof", "")
        direction = record["direction"]
        fam = canonical_family(record["settings"]["tactic"], direction)
        key = (sid, tac, direction)
        self.seen_triples.add(key)
        self.cached_outcome[key] = record.get("verification", {})
        self.counts_by_stmt_fam[(sid, fam)] += 1
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")
            f.flush()
            os.fsync(f.fileno())


# ---------------------------------------------------------------------------
# 3. Resumable Phase 1: Live Lean 4.8.0-rc1 Scale Audit (1,200+ statements)
# ---------------------------------------------------------------------------

def run_audit(limit: int, seed: int, timeout_s: float, out_dir: Path) -> None:
    raw_path = ROOT / "data/raw/lean_workbook.json"
    if not raw_path.exists():
        raise FileNotFoundError(
            f"Missing {raw_path}. Run first:\n"
            "  PYTHONPATH=src python3 -m lean_budgeting download"
        )

    out_dir.mkdir(parents=True, exist_ok=True)
    sample_path = out_dir / f"sample_{limit}.jsonl"

    if not sample_path.exists():
        raw_records = json.loads(raw_path.read_text())
        print(f"Preparing {limit} seeded statements from {raw_path}...", flush=True)
        indices = list(range(len(raw_records)))
        random.Random(seed).shuffle(indices)
        selected, seen = [], set()
        for index in indices:
            rec = raw_records[index]
            try:
                prop = proposition_from_declaration(rec["formal_statement"])
            except ValueError:
                continue
            key = hashlib.sha256(" ".join(prop.split()).encode()).hexdigest()
            if key in seen:
                continue
            seen.add(key)
            split = "test" if int(key[:8], 16) % 5 == 0 else "train"
            st = Statement(
                id=f"workbook_{index}",
                proposition=prop,
                source="internlm/Lean-Workbook",
                source_revision=REVISION,
                source_split=rec["split"],
                split=split,
                opens=namespaces_for(prop),
            )
            selected.append({**asdict(st), "workbook_status": rec.get("status", "unknown")})
            if len(selected) == limit:
                break
        with sample_path.open("w", encoding="utf-8") as f:
            for item in selected:
                f.write(json.dumps(item, ensure_ascii=False) + "\n")

    raw_items = [json.loads(line) for line in sample_path.open("r", encoding="utf-8")]
    ckpt_path = out_dir / f"audit_checkpoint_{limit}.jsonl"
    done_ids: Set[str] = set()
    validated: List[Dict[str, Any]] = []
    certified: List[Dict[str, Any]] = []

    if ckpt_path.exists():
        with ckpt_path.open("r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                except json.JSONDecodeError:
                    continue
                done_ids.add(rec["id"])
                if rec.get("validated"):
                    validated.append(rec["item"])
                if rec.get("certified"):
                    certified.append(rec["certified"])
        print(f"[resume] loaded {len(done_ids)}/{len(raw_items)} audited items from {ckpt_path}", flush=True)

    session = make_lean_session(timeout_s=timeout_s)
    t_start = time.perf_counter()

    with ckpt_path.open("a", encoding="utf-8") as ckpt_f:
        for idx, item in enumerate(raw_items):
            if item["id"] in done_ids:
                continue
            wb_status = item.get("workbook_status", "unknown")
            stmt = Statement.from_dict({k: v for k, v in item.items() if k != "workbook_status"})
            spec = make_checker(stmt.proposition)

            row_validated = False
            row_cert: Optional[Dict[str, Any]] = None

            for probe in ("sign_probe", "rational_grid"):
                p_status, p_el, p_det = run_live_tool(stmt.proposition, spec, "disprove", probe, seed=seed)
                if p_status == "certified":
                    m = re.search(r"\{.*\}", p_det)
                    cands = []
                    if m:
                        pt = eval(m.group(0), {"__builtins__": {}}, {})
                        cands = build_disproof_tactics(stmt.proposition, pt)
                    cands.append("push_neg; norm_num")
                    res = session.verify(stmt, cands[0], direction="disprove")
                    if res.status == "certified":
                        row_validated = True
                        row_cert = {
                            "id": stmt.id,
                            "split": stmt.split,
                            "workbook_status": wb_status,
                            "direction": "disprove",
                            "tactic": probe,
                            "proof": cands[0],
                            "proof_s": round((res.proof_s or res.elapsed_s) + p_el, 4),
                            "axioms": res.axioms,
                        }
                    break

            if not row_validated:
                res_val = session.verify(stmt, "norm_num", direction="prove")
                if res_val.error_category not in ("parse_error", "unknown_identifier", "type_error", "infrastructure"):
                    row_validated = True
                    if res_val.status == "certified":
                        row_cert = {
                            "id": stmt.id,
                            "split": stmt.split,
                            "workbook_status": wb_status,
                            "direction": "prove",
                            "tactic": "norm_num",
                            "proof": "norm_num",
                            "proof_s": round(res_val.proof_s or res_val.elapsed_s, 4),
                            "axioms": res_val.axioms,
                        }

            if row_validated:
                validated.append(item)
            if row_cert is not None:
                certified.append(row_cert)

            ckpt_f.write(json.dumps({
                "id": stmt.id,
                "validated": row_validated,
                "item": item if row_validated else None,
                "certified": row_cert,
            }, ensure_ascii=False) + "\n")
            ckpt_f.flush()
            os.fsync(ckpt_f.fileno())

            if (idx + 1) % 50 == 0 or (idx + 1) == len(raw_items):
                n_dis = sum(1 for c in certified if c["direction"] == "disprove")
                n_prv = sum(1 for c in certified if c["direction"] == "prove")
                print(
                    f"  [{idx+1:4d}/{len(raw_items)}] validated={len(validated)} | "
                    f"disproved={n_dis} ({100.0*n_dis/max(len(validated),1):.1f}%) | "
                    f"proved={n_prv} | elapsed={time.perf_counter()-t_start:.1f}s",
                    flush=True,
                )

    with (out_dir / "validated_1000.jsonl").open("w", encoding="utf-8") as f:
        for v in validated:
            f.write(json.dumps(v, ensure_ascii=False) + "\n")
    (out_dir / "certified.json").write_text(json.dumps(certified, indent=2) + "\n", encoding="utf-8")

    n_dis = sum(1 for c in certified if c["direction"] == "disprove")
    n_prv = sum(1 for c in certified if c["direction"] == "prove")
    print(f"\n=== AUDIT COMPLETE ({len(validated)} Lean-4-validated statements) ===")
    print(f"Formal Lean 4.8.0-rc1 disproofs: {n_dis}/{len(validated)} ({100.0*n_dis/max(len(validated),1):.2f}%)")
    print(f"Formal Lean 4.8.0-rc1 proofs   : {n_prv}/{len(validated)}")
    print(f"Breakdown by upstream status   : {Counter((c['workbook_status'], c['direction']) for c in certified)}")


# ---------------------------------------------------------------------------
# 4. Resumable Phase 2: Cheap Formal Disprovers + Open Lean 4 LLM Prover
# ---------------------------------------------------------------------------

def _select_targets(out_dir: Path, n_train: int, n_test: int, seed: int) -> List[Dict[str, Any]]:
    src_file = out_dir / "validated_1000.jsonl"
    if not src_file.exists():
        src_file = ROOT / "data/processed/validated.jsonl"
    rows = [json.loads(line) for line in src_file.open("r", encoding="utf-8")]
    rng = random.Random(seed)
    tr = [r for r in rows if r.get("split") == "train"]
    te = [r for r in rows if r.get("split") == "test"]
    rng.shuffle(tr)
    rng.shuffle(te)
    return tr[:n_train] + te[:n_test]


def run_llm_phase(
    model_id: str,
    samples: int,
    n_train: int,
    n_test: int,
    temperature: float,
    max_new_tokens: int,
    force_4bit: Optional[bool],
    seed: int,
    timeout_s: float,
    out_dir: Path,
) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    targets = _select_targets(out_dir, n_train, n_test, seed)
    log_path = out_dir / "attempts_v2.jsonl"
    logger = CheckpointLogger(log_path)

    model, tokenizer, micro_bs = load_prover(model_id, force_4bit=force_4bit)
    session = make_lean_session(timeout_s=timeout_s)
    t_start = time.perf_counter()

    print(
        f"Collecting cheap formal disprovers + {samples} LLM samples/dir ({model_id}) "
        f"on {len(targets)} targets -> {log_path}",
        flush=True,
    )

    for idx, raw_item in enumerate(targets):
        wb_status = raw_item.get("workbook_status", "unknown")
        stmt = Statement.from_dict({k: v for k, v in raw_item.items() if k != "workbook_status"})
        spec = make_checker(stmt.proposition)

        # 1) Cheap formal Lean 4 counterexample disprovers (1 pull each)
        for tac, probe in (("cex_sign", "sign_probe"), ("cex_rational", "rational_grid")):
            if logger.remaining(stmt.id, tac, 1) == 0:
                continue
            p_st, p_el, p_det = run_live_tool(stmt.proposition, spec, "disprove", probe, seed=seed)
            body = "push_neg; norm_num"
            if p_st == "certified":
                m = re.search(r"\{.*\}", p_det)
                if m:
                    pt = eval(m.group(0), {"__builtins__": {}}, {})
                    cands = build_disproof_tactics(stmt.proposition, pt)
                    if cands:
                        body = cands[0]
            res = session.verify(stmt, body, direction="disprove")
            lean_s = float(res.proof_s or res.elapsed_s)
            logger.append({
                "statement_id": stmt.id,
                "statement": asdict(stmt),
                "workbook_status": wb_status,
                "direction": "disprove",
                "settings": {"tactic": tac, "family": tac},
                "proof": body,
                "verification": {
                    "status": res.status,
                    "generation_s": round(p_el, 4),
                    "lean_s": round(lean_s, 4),
                    "proof_s": round(p_el + lean_s, 4),
                    "lean_skipped_reason": None,
                    "error_category": res.error_category or res.status,
                },
            })

        # 2) Stochastic neural LLM prover samples in both directions
        for direction in ("prove", "disprove"):
            fam = f"llm_{direction}"
            rem = logger.remaining(stmt.id, fam, samples)
            if rem == 0:
                continue
            done_so_far = samples - rem
            prompt = build_prompt(model_id, stmt.proposition, direction)
            gen_samples = generate_k_samples(
                model, tokenizer, prompt,
                k=rem,
                micro_batch_size=micro_bs,
                max_new_tokens=max_new_tokens,
                temperature=temperature,
            )
            for offset, sample in enumerate(gen_samples):
                sample_idx = done_so_far + offset
                body = sample["tactic"]
                skip_reason: Optional[str] = None

                if not body.strip() or has_uncommented_sorry(body):
                    status = "failed"
                    err_cat = "contains_sorry" if body.strip() else "empty_tactic"
                    lean_s = 0.0
                    skip_reason = err_cat
                else:
                    cached = logger.get_cached(stmt.id, body, direction)
                    if cached is not None:
                        status = cached.get("status", "failed")
                        err_cat = cached.get("error_category", status)
                        lean_s = 0.0
                        skip_reason = "duplicate"
                    else:
                        res = session.verify(stmt, body, direction=direction)
                        status = res.status
                        err_cat = res.error_category or res.status
                        lean_s = float(res.proof_s or res.elapsed_s)

                logger.append({
                    "statement_id": stmt.id,
                    "statement": asdict(stmt),
                    "workbook_status": wb_status,
                    "direction": direction,
                    "settings": {
                        "tactic": f"{fam}_{sample_idx:02d}",
                        "family": fam,
                        "model": model_id,
                    },
                    "proof": body,
                    "verification": {
                        "status": status,
                        "generation_s": round(sample["generation_s"], 4),
                        "gen_batch_wall_s": round(sample["gen_batch_wall_s"], 4),
                        "gen_batch_size": sample["gen_batch_size"],
                        "gen_tokens": sample["gen_tokens"],
                        "lean_s": round(lean_s, 4),
                        "proof_s": round(sample["generation_s"] + lean_s, 4),
                        "lean_skipped_reason": skip_reason,
                        "error_category": err_cat,
                    },
                })

        if (idx + 1) % 5 == 0 or (idx + 1) == len(targets):
            print(
                f"  [{idx+1:3d}/{len(targets)}] logged to {log_path} | elapsed={time.perf_counter()-t_start:.1f}s",
                flush=True,
            )


# ---------------------------------------------------------------------------
# 5. Pooled Stochastic LLM Arm Environment & Zero-Leakage Splits
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ArmSpec:
    family: str
    mode: str            # "prove" or "disprove"
    max_pulls: int       # 1 for deterministic cex_*, 16 for stochastic llm_*
    is_stochastic: bool


ARM_SPECS: Dict[str, ArmSpec] = {
    "cex_sign": ArmSpec("cex_sign", "disprove", max_pulls=1, is_stochastic=False),
    "cex_rational": ArmSpec("cex_rational", "disprove", max_pulls=1, is_stochastic=False),
    "llm_prove": ArmSpec("llm_prove", "prove", max_pulls=16, is_stochastic=True),
    "llm_disprove": ArmSpec("llm_disprove", "disprove", max_pulls=16, is_stochastic=True),
}


def canonical_family(raw_tactic: str, mode: Optional[str] = None) -> str:
    if raw_tactic in ARM_SPECS:
        return raw_tactic
    if raw_tactic.startswith("llm_prove"):
        return "llm_prove"
    if raw_tactic.startswith("llm_disprove"):
        return "llm_disprove"
    if raw_tactic.startswith("llm_"):
        if mode not in ("prove", "disprove"):
            raise ValueError(f"Ambiguous tactic {raw_tactic!r}: pass mode='prove'|'disprove'")
        return f"llm_{mode}"
    raise KeyError(f"Unknown tactic: {raw_tactic!r}")


def statement_group(proposition: str) -> str:
    """Coarse syntactic group for Beta priors (no label leakage)."""
    p = proposition
    if "∀" in p and ("≤" in p or "<" in p or "≥" in p or ">" in p):
        return "forall_ineq"
    if "∀" in p:
        return "forall_eq"
    if "∃" in p:
        return "exists"
    if "≤" in p or "<" in p or "≥" in p or ">" in p:
        return "ground_ineq"
    return "other"


def statement_cluster_id(rec: Dict[str, Any]) -> str:
    if rec.get("problem_family_id"):
        return str(rec["problem_family_id"])
    raw = re.sub(r"--[^\n]*", "", rec["statement"])
    norm = re.sub(r"\s+", " ", raw).strip()
    return hashlib.sha256(norm.encode("utf-8")).hexdigest()[:16]


def outcome_bucket(rec: Dict[str, Any]) -> str:
    has_prove = any(
        a["success"] and canonical_family(a["tactic"], a.get("mode")) == "llm_prove"
        for a in rec["attempts"]
    )
    has_cex = any(
        a["success"] and canonical_family(a["tactic"], a.get("mode")) in ("cex_sign", "cex_rational")
        for a in rec["attempts"]
    )
    has_llm_dis = any(
        a["success"] and canonical_family(a["tactic"], a.get("mode")) == "llm_disprove"
        for a in rec["attempts"]
    )
    if has_prove:
        return "proved"
    if has_cex:
        return "disproved_cex"
    if has_llm_dis:
        return "disproved_llm"
    return "uncertified"


def _stratified_cluster_split(
    records: List[Dict[str, Any]],
    ratios: Tuple[float, ...],
    seed: int,
) -> List[List[Dict[str, Any]]]:
    rng = random.Random(seed)
    clusters: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    for r in records:
        clusters[statement_cluster_id(r)].append(r)

    strata: Dict[Tuple[str, str, str], List[str]] = defaultdict(list)
    for cid, rows in clusters.items():
        r0 = rows[0]
        key = (str(r0["group"]), str(r0["workbook_status"]), outcome_bucket(r0))
        strata[key].append(cid)

    buckets: List[List[Dict[str, Any]]] = [[] for _ in ratios]
    for key in sorted(strata):
        cids = strata[key]
        rng.shuffle(cids)
        n = len(cids)
        start = 0
        for idx, ratio in enumerate(ratios):
            end = n if idx == len(ratios) - 1 else start + round(n * ratio)
            for cid in cids[start:end]:
                buckets[idx].extend(clusters[cid])
            start = end
    return buckets


def build_splits(records: List[Dict[str, Any]], seed: int = 42) -> Dict[str, Dict[str, List[Dict[str, Any]]]]:
    a_train, a_val, a_test = _stratified_cluster_split(records, (0.6, 0.2, 0.2), seed)
    resolved = [r for r in records if r["workbook_status"] == "resolved"]
    resolved_cids = {statement_cluster_id(r) for r in resolved}
    unresolved = [
        r for r in records
        if r["workbook_status"] == "unresolved"
        and statement_cluster_id(r) not in resolved_cids
    ]
    b_train, b_val = _stratified_cluster_split(resolved, (0.8, 0.2), seed)

    def _cids(rows: List[Dict[str, Any]]) -> Set[str]:
        return {statement_cluster_id(r) for r in rows}

    assert not (_cids(a_train) & _cids(a_val)), "Leakage between mixed_id train and val"
    assert not (_cids(a_train) & _cids(a_test)), "Leakage between mixed_id train and test"
    assert not (_cids(a_val) & _cids(a_test)), "Leakage between mixed_id val and test"
    assert not (_cids(b_train) & _cids(b_val)), "Leakage between transfer train and val"
    assert not ((_cids(b_train) | _cids(b_val)) & _cids(unresolved)), "Leakage into unresolved test"

    return {
        "mixed_id": {"train": a_train, "val": a_val, "test": a_test},
        "resolved_to_unresolved": {"train": b_train, "val": b_val, "test": unresolved},
    }


class PooledBenchmarkEnv:
    """Fair replay environment with CRN-shuffled pools per (seed, stmt_id, family)."""

    def __init__(self, records: List[Dict[str, Any]], seed: int = 0) -> None:
        self.rng = random.Random(seed)
        self.records = {r["stmt_id"]: r for r in records}
        self.stmt_ids = [r["stmt_id"] for r in records]
        self.rng.shuffle(self.stmt_ids)
        self.pools: Dict[Tuple[str, str], List[Dict[str, Any]]] = {}
        self.cursor: Dict[Tuple[str, str], int] = {}
        self.certified: Dict[str, Optional[str]] = {}

        for rec in records:
            sid = rec["stmt_id"]
            self.certified[sid] = None
            grouped: Dict[str, List[Dict[str, Any]]] = {f: [] for f in ARM_SPECS}
            for attempt in rec["attempts"]:
                fam = canonical_family(attempt["tactic"], attempt.get("mode"))
                grouped[fam].append(attempt)
            for fam, items in grouped.items():
                items_copy = list(items)
                if ARM_SPECS[fam].is_stochastic:
                    self.rng.shuffle(items_copy)
                self.pools[(sid, fam)] = items_copy[: ARM_SPECS[fam].max_pulls]
                self.cursor[(sid, fam)] = 0

    def available_families(self, stmt_id: str) -> List[str]:
        if self.certified[stmt_id] is not None:
            return []
        return [
            fam for fam in ARM_SPECS
            if self.cursor[(stmt_id, fam)] < len(self.pools[(stmt_id, fam)])
        ]

    def step(self, stmt_id: str, family: str) -> Dict[str, Any]:
        idx = self.cursor[(stmt_id, family)]
        pool = self.pools[(stmt_id, family)]
        if idx >= len(pool):
            raise RuntimeError(f"Exhausted {family} for {stmt_id}")
        self.cursor[(stmt_id, family)] = idx + 1
        outcome = pool[idx]
        if outcome["success"]:
            self.certified[stmt_id] = ARM_SPECS[family].mode
        return {
            "stmt_id": stmt_id,
            "family": family,
            "mode": ARM_SPECS[family].mode,
            "sample_idx": idx,
            "success": bool(outcome["success"]),
            "cost_s": float(outcome["cost_s"]),
        }


# ---------------------------------------------------------------------------
# 6. Pooled Beta Posterior & Spotlight Policies (Cost-Forward QMDP + Baselines)
# ---------------------------------------------------------------------------

@dataclass
class BetaCostPosterior:
    alpha: Dict[Tuple[str, str], float] = field(default_factory=dict)
    beta: Dict[Tuple[str, str], float] = field(default_factory=dict)
    cost_sum: Dict[Tuple[str, str], float] = field(default_factory=dict)
    cost_n: Dict[Tuple[str, str], int] = field(default_factory=dict)
    p_true: Dict[str, float] = field(default_factory=dict)

    def _ensure(self, group: str, family: str) -> Tuple[str, str]:
        key = (group, family)
        if key not in self.alpha:
            self.alpha[key] = 1.0
            self.beta[key] = 4.0
            self.cost_sum[key] = 0.5 if not ARM_SPECS[family].is_stochastic else 3.0
            self.cost_n[key] = 1
        return key

    def rate(self, group: str, family: str) -> float:
        key = self._ensure(group, family)
        a, b = self.alpha[key], self.beta[key]
        return a / (a + b)

    def mean_cost(self, group: str, family: str) -> float:
        key = self._ensure(group, family)
        return max(0.05, self.cost_sum[key] / max(1, self.cost_n[key]))

    def truth_prior(self, group: str) -> float:
        return self.p_true.get(group, 0.5)

    def update(
        self,
        group: str,
        family: str,
        success: bool,
        cost_s: float,
        responsibility: float = 1.0,
    ) -> None:
        key = self._ensure(group, family)
        if success:
            self.alpha[key] += 1.0
        else:
            self.beta[key] += max(0.0, min(1.0, responsibility))
        self.cost_sum[key] += cost_s
        self.cost_n[key] += 1


def fit_prior_from_train(train_records: List[Dict[str, Any]], prior_strength: float = 2.0) -> BetaCostPosterior:
    post = BetaCostPosterior()
    grp_true: Counter[str] = Counter()
    grp_false: Counter[str] = Counter()

    for rec in train_records:
        g = rec["group"]
        bkt = outcome_bucket(rec)
        if bkt == "proved":
            grp_true[g] += 1
        elif bkt in ("disproved_cex", "disproved_llm"):
            grp_false[g] += 1
        for att in rec["attempts"]:
            fam = canonical_family(att["tactic"], att.get("mode"))
            post.update(g, fam, bool(att["success"]), float(att["cost_s"]), responsibility=1.0)

    # Cap prior pseudo-counts so online adaptation remains responsive
    for key in list(post.alpha):
        tot = post.alpha[key] + post.beta[key]
        if tot > prior_strength * 4.0:
            scale = (prior_strength * 4.0) / tot
            post.alpha[key] = max(0.5, post.alpha[key] * scale)
            post.beta[key] = max(0.5, post.beta[key] * scale)

    for g in set(grp_true) | set(grp_false):
        post.p_true[g] = (grp_true[g] + 1.0) / (grp_true[g] + grp_false[g] + 2.0)
    return post


def bayes_update_truth_belief(
    b_true: float,
    mode: str,
    p_arm: float,
    success: bool,
    prior_pulls_in_family: int = 0,
    corr_decay: float = 0.85,
) -> float:
    if success:
        return 1.0 if mode == "prove" else 0.0
    eff_p = min(0.99, max(1e-6, p_arm * (corr_decay ** prior_pulls_in_family)))
    if mode == "prove":
        num = b_true * (1.0 - eff_p)
        den = num + (1.0 - b_true)
    else:
        num = b_true
        den = b_true + (1.0 - b_true) * (1.0 - eff_p)
    return num / max(den, 1e-12)


class PooledAllocatorPolicy:
    """Unified pooled-arm policy supporting Uniform, Greedy, ZZ Cost-Elim, Gittins, QMDP, Cost-Forward QMDP."""

    def __init__(
        self,
        name: str,
        train_records: List[Dict[str, Any]],
        seed: int = 0,
        corr_decay: float = 0.85,
    ) -> None:
        self.name = name
        self.rng = random.Random(seed)
        self.corr_decay = corr_decay
        self.post = fit_prior_from_train(train_records) if train_records else BetaCostPosterior()
        self.belief: Dict[str, float] = {}
        self.pulls: Counter[Tuple[str, str]] = Counter()
        self.rr_cursor = 0
        self.total_steps = 0

    def _get_belief(self, sid: str, group: str) -> float:
        if sid not in self.belief:
            self.belief[sid] = self.post.truth_prior(group)
        return self.belief[sid]

    def _effective_p_success(self, sid: str, group: str, fam: str) -> float:
        base_r = self.post.rate(group, fam)
        k = self.pulls[(sid, fam)]
        decayed = base_r * (self.corr_decay ** k) if ARM_SPECS[fam].is_stochastic else base_r
        if self.name in ("ch21_qmdp", "cost_forward_qmdp"):
            b = self._get_belief(sid, group)
            return (b * decayed) if ARM_SPECS[fam].mode == "prove" else ((1.0 - b) * decayed)
        return decayed

    def select_action(
        self,
        env: PooledBenchmarkEnv,
        remaining_budget: float,
        unit: str,
    ) -> Optional[Tuple[str, str]]:
        candidates: List[Tuple[str, str]] = []
        for sid in env.stmt_ids:
            for fam in env.available_families(sid):
                candidates.append((sid, fam))
        if not candidates:
            return None

        if self.name == "uniform":
            choice = candidates[self.rr_cursor % len(candidates)]
            self.rr_cursor += 1
            return choice

        best_score = -1e18
        best_action = candidates[0]
        t_log = math.log(max(2, self.total_steps + 2))

        for sid, fam in candidates:
            g = env.records[sid]["group"]
            cost = 1.0 if unit == "attempts" else self.post.mean_cost(g, fam)
            if unit == "seconds" and cost > remaining_budget * 1.25 and remaining_budget > 0:
                pass  # still allow if no cheaper candidate exists

            p_succ = self._effective_p_success(sid, g, fam)

            if self.name == "tool_online_greedy":
                score = p_succ / cost
            elif self.name == "zz_cost_elim":
                n_obs = self.post.alpha[(g, fam)] + self.post.beta[(g, fam)]
                ucb = p_succ + math.sqrt(0.5 * t_log / max(1.0, n_obs))
                score = ucb / cost
            elif self.name == "ch15_gittins":
                a, b = self.post.alpha[(g, fam)], self.post.beta[(g, fam)]
                std = math.sqrt((a * b) / (((a + b) ** 2) * (a + b + 1.0)))
                score = (p_succ + 0.75 * std) / cost
            elif self.name == "ch21_qmdp":
                score = p_succ / cost
            elif self.name == "cost_forward_qmdp":
                # 1-step Cost-Forward QMDP lookahead (Ch. 22.2):
                # immediate certification value + discounted post-failure VOI on next best arm
                b_cur = self._get_belief(sid, g)
                r_raw = self.post.rate(g, fam)
                b_fail = bayes_update_truth_belief(
                    b_cur, ARM_SPECS[fam].mode, r_raw, False,
                    prior_pulls_in_family=self.pulls[(sid, fam)],
                    corr_decay=self.corr_decay,
                )
                rem_after = max(0.0, remaining_budget - cost)
                next_best = 0.0
                if rem_after > 0.0:
                    for nf in env.available_families(sid):
                        if nf == fam and not ARM_SPECS[nf].is_stochastic:
                            continue
                        nc = 1.0 if unit == "attempts" else self.post.mean_cost(g, nf)
                        if nc <= rem_after:
                            nr = self.post.rate(g, nf)
                            nk = self.pulls[(sid, nf)] + (1 if nf == fam else 0)
                            nd = nr * (self.corr_decay ** nk) if ARM_SPECS[nf].is_stochastic else nr
                            np_s = (b_fail * nd) if ARM_SPECS[nf].mode == "prove" else ((1.0 - b_fail) * nd)
                            next_best = max(next_best, np_s / (cost + nc))
                # Value of information from belief shift + cost-normalized immediate gain
                score = (p_succ / cost) + 0.35 * (1.0 - p_succ) * next_best
            else:
                raise ValueError(f"Unknown policy: {self.name}")

            # Tiny deterministic tie-break
            score += self.rng.random() * 1e-9
            if score > best_score:
                best_score = score
                best_action = (sid, fam)

        return best_action

    def observe(self, sid: str, group: str, fam: str, success: bool, cost_s: float) -> None:
        self.total_steps += 1
        prior_k = self.pulls[(sid, fam)]
        self.pulls[(sid, fam)] += 1
        b_cur = self._get_belief(sid, group)

        if self.name in ("ch21_qmdp", "cost_forward_qmdp"):
            resp = b_cur if ARM_SPECS[fam].mode == "prove" else (1.0 - b_cur)
            p_raw = self.post.rate(group, fam)
            self.post.update(group, fam, success, cost_s, responsibility=resp)
            self.belief[sid] = bayes_update_truth_belief(
                b_cur, ARM_SPECS[fam].mode, p_raw, success,
                prior_pulls_in_family=prior_k,
                corr_decay=self.corr_decay,
            )
        else:
            self.post.update(group, fam, success, cost_s, responsibility=1.0)


# ---------------------------------------------------------------------------
# 7. Real-World Metrics (mean_certified, compute_to_match, OGC, overhead)
# ---------------------------------------------------------------------------

@dataclass
class EpisodeTrace:
    n_statements: int
    budget_s: float
    events: List[Tuple[float, int, Optional[str], str]]  # (cum_s, cum_calls, cert_mode, family)
    policy_overhead_s: float


def _mean_std(vals: Sequence[float]) -> Tuple[float, float]:
    n = len(vals)
    if n == 0:
        return 0.0, 0.0
    m = sum(vals) / n
    var = sum((x - m) ** 2 for x in vals) / max(1, n - 1) if n > 1 else 0.0
    return m, math.sqrt(var)


def mean_certified(traces: Sequence[EpisodeTrace]) -> Dict[str, float]:
    tot, prv, dis, dis_cex, dis_llm = [], [], [], [], []
    for tr in traces:
        n = max(1, tr.n_statements)
        p_cnt = sum(1 for _, _, mode, _ in tr.events if mode == "prove")
        d_cex = sum(1 for _, _, mode, fam in tr.events if mode == "disprove" and fam in ("cex_sign", "cex_rational"))
        d_llm = sum(1 for _, _, mode, fam in tr.events if mode == "disprove" and fam == "llm_disprove")
        d_cnt = d_cex + d_llm
        tot.append((p_cnt + d_cnt) / n)
        prv.append(p_cnt / n)
        dis.append(d_cnt / n)
        dis_cex.append(d_cex / n)
        dis_llm.append(d_llm / n)

    m_tot, s_tot = _mean_std(tot)
    return {
        "mean_certified": m_tot,
        "std_certified": s_tot,
        "prove_rate": _mean_std(prv)[0],
        "disprove_rate": _mean_std(dis)[0],
        "disprove_cex_rate": _mean_std(dis_cex)[0],
        "disprove_llm_rate": _mean_std(dis_llm)[0],
    }


def build_step_curve(trace: EpisodeTrace, axis: str = "seconds") -> List[Tuple[float, float]]:
    pts: List[Tuple[float, float]] = [(0.0, 0.0)]
    cert = 0
    n = max(1, trace.n_statements)
    for cum_s, cum_calls, mode, _ in trace.events:
        if mode is not None:
            cert += 1
        x = float(cum_s) if axis == "seconds" else float(cum_calls)
        pts.append((x, cert / n))
    return pts


def auc_step(curve: Sequence[Tuple[float, float]], budget: float) -> float:
    if budget <= 0.0 or not curve:
        return 0.0
    area = 0.0
    prev_x, prev_y = 0.0, 0.0
    for x, y in curve:
        cx = min(x, budget)
        if cx > prev_x:
            area += prev_y * (cx - prev_x)
            prev_x = cx
        if x <= budget:
            prev_y = y
        if prev_x >= budget:
            break
    if prev_x < budget:
        area += prev_y * (budget - prev_x)
    return area / budget


def build_oracle_curve(env: PooledBenchmarkEnv, budget_s: float) -> List[Tuple[float, float]]:
    best_costs: List[float] = []
    n = max(1, len(env.certified))
    for sid in env.certified:
        stmt_best: Optional[float] = None
        for fam in ARM_SPECS:
            cum = 0.0
            for attempt in env.pools[(sid, fam)]:
                cum += float(attempt["cost_s"])
                if attempt["success"]:
                    stmt_best = cum if stmt_best is None else min(stmt_best, cum)
                    break
        if stmt_best is not None:
            best_costs.append(stmt_best)
    best_costs.sort()
    pts = [(0.0, 0.0)]
    cum_s = 0.0
    for idx, c in enumerate(best_costs, start=1):
        if cum_s + c > budget_s:
            break
        cum_s += c
        pts.append((cum_s, idx / n))
    return pts


def compute_to_match(
    policy_traces: Sequence[EpisodeTrace],
    baseline_traces: Sequence[EpisodeTrace],
    axis: str = "seconds",
) -> Dict[str, Optional[float]]:
    matched_x, base_x = [], []
    n_matched = 0
    for p_tr, b_tr in zip(policy_traces, baseline_traces):
        b_curve = build_step_curve(b_tr, axis=axis)
        p_curve = build_step_curve(p_tr, axis=axis)
        target_y = b_curve[-1][1]
        b_final_x = b_curve[-1][0]
        hit_x = next((x for x, y in p_curve if y >= target_y - 1e-12), None)
        if hit_x is not None:
            n_matched += 1
            matched_x.append(hit_x)
            base_x.append(b_final_x)
    if n_matched == 0:
        return {f"match_{axis}": None, f"baseline_{axis}": None, f"speedup_{axis}": None, "match_rate": 0.0}
    m_pol = sum(matched_x) / n_matched
    m_base = sum(base_x) / n_matched
    return {
        f"match_{axis}": m_pol,
        f"baseline_{axis}": m_base,
        f"speedup_{axis}": (m_base / m_pol) if m_pol > 0.0 else float("inf"),
        "match_rate": n_matched / len(policy_traces),
    }


def oracle_gap_closed(
    policy_traces: Sequence[EpisodeTrace],
    ref_traces: Sequence[EpisodeTrace],
    oracle_curves: Sequence[List[Tuple[float, float]]],
) -> Dict[str, Optional[float]]:
    pol_f, ref_f, orc_f = [], [], []
    pol_a, ref_a, orc_a = [], [], []
    for p_tr, r_tr, o_curve in zip(policy_traces, ref_traces, oracle_curves):
        B = p_tr.budget_s
        p_curve = build_step_curve(p_tr, axis="seconds")
        r_curve = build_step_curve(r_tr, axis="seconds")
        pol_f.append(p_curve[-1][1])
        ref_f.append(r_curve[-1][1])
        orc_f.append(o_curve[-1][1])
        pol_a.append(auc_step(p_curve, B))
        ref_a.append(auc_step(r_curve, B))
        orc_a.append(auc_step(o_curve, B))

    def _ratio(vp: float, vr: float, vo: float) -> Optional[float]:
        return None if (vo - vr) <= 1e-12 else (vp - vr) / (vo - vr)

    mpf, mrf, mof = _mean_std(pol_f)[0], _mean_std(ref_f)[0], _mean_std(orc_f)[0]
    mpa, mra, moa = _mean_std(pol_a)[0], _mean_std(ref_a)[0], _mean_std(orc_a)[0]
    return {
        "oracle_gap_closed_final": _ratio(mpf, mrf, mof),
        "oracle_gap_closed_auc": _ratio(mpa, mra, moa),
        "policy_auc": mpa,
        "ref_auc": mra,
        "oracle_auc": moa,
    }


def planning_overhead_pct(traces: Sequence[EpisodeTrace]) -> Dict[str, float]:
    if not traces:
        return {"mean_policy_s": 0.0, "planning_overhead_pct": 0.0, "ms_per_decision": 0.0}
    mean_pol_s = sum(t.policy_overhead_s for t in traces) / len(traces)
    mean_budget_s = sum(t.budget_s for t in traces) / len(traces)
    mean_calls = sum(len(t.events) for t in traces) / len(traces)
    return {
        "mean_policy_s": mean_pol_s,
        "planning_overhead_pct": (mean_pol_s / max(mean_budget_s, 1e-12)) * 100.0,
        "ms_per_decision": (mean_pol_s / max(mean_calls, 1.0)) * 1000.0,
    }


def run_pooled_episode(
    env: PooledBenchmarkEnv,
    policy: PooledAllocatorPolicy,
    budget: float,
    unit: str,
) -> EpisodeTrace:
    cum_s = 0.0
    cum_calls = 0
    overhead_s = 0.0
    events: List[Tuple[float, int, Optional[str], str]] = []

    while True:
        rem = (budget - cum_s) if unit == "seconds" else (budget - cum_calls)
        if rem <= 1e-9:
            break
        t0 = time.perf_counter()
        action = policy.select_action(env, rem, unit)
        overhead_s += time.perf_counter() - t0
        if action is None:
            break
        sid, fam = action
        res = env.step(sid, fam)
        if unit == "seconds" and cum_s + res["cost_s"] > budget + 1e-9:
            # Strict 0.000s budget overrun enforcement
            break
        cum_s += res["cost_s"]
        cum_calls += 1
        cert_mode = res["mode"] if res["success"] else None
        events.append((cum_s, cum_calls, cert_mode, fam))
        t1 = time.perf_counter()
        policy.observe(sid, env.records[sid]["group"], fam, res["success"], res["cost_s"])
        overhead_s += time.perf_counter() - t1

    return EpisodeTrace(
        n_statements=len(env.records),
        budget_s=budget if unit == "seconds" else max(cum_s, 1e-6),
        events=events,
        policy_overhead_s=overhead_s,
    )


def _load_grouped_records(log_path: Path) -> List[Dict[str, Any]]:
    by_sid: Dict[str, Dict[str, Any]] = {}
    with log_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            row = json.loads(line)
            sid = row["statement_id"]
            if sid not in by_sid:
                prop = row["statement"]["proposition"]
                by_sid[sid] = {
                    "stmt_id": sid,
                    "statement": prop,
                    "group": statement_group(prop),
                    "workbook_status": row.get("workbook_status", "unknown"),
                    "attempts": [],
                }
            ver = row["verification"]
            by_sid[sid]["attempts"].append({
                "tactic": row["settings"]["tactic"],
                "mode": row["direction"],
                "success": ver["status"] == "certified",
                "cost_s": float(ver["proof_s"]),
            })
    return list(by_sid.values())


def run_eval(out_dir: Path, seeds: int = 10) -> None:
    log_path = out_dir / "attempts_v2.jsonl"
    if not log_path.exists():
        log_path = out_dir / "attempts.jsonl"
    if not log_path.exists():
        raise FileNotFoundError(f"Missing {out_dir / 'attempts_v2.jsonl'}. Run `--phase llm` first.")

    records = _load_grouped_records(log_path)
    splits = build_splits(records, seed=42)
    methods = ["uniform", "tool_online_greedy", "zz_cost_elim", "ch15_gittins", "ch21_qmdp", "cost_forward_qmdp"]
    budgets = [("seconds", 30.0), ("seconds", 60.0), ("seconds", 120.0)]

    summary: Dict[str, Any] = {}
    for split_name, sp in splits.items():
        if not sp["test"]:
            print(f"[skip] split {split_name} has 0 test statements", flush=True)
            continue
        print(f"\n================ {split_name} (train={len(sp['train'])}, test={len(sp['test'])}) ================")
        summary[split_name] = {}

        for unit, budget in budgets:
            bkey = f"{unit}_{budget:g}"
            print(f"\n--- Budget: {unit} = {budget} ---")
            traces: Dict[str, List[EpisodeTrace]] = {m: [] for m in methods}
            oracle_curves: List[List[Tuple[float, float]]] = []

            for s in range(seeds):
                base_env = PooledBenchmarkEnv(sp["test"], seed=s)
                oracle_curves.append(build_oracle_curve(base_env, budget))
                for m in methods:
                    env = PooledBenchmarkEnv(sp["test"], seed=s)
                    pol = PooledAllocatorPolicy(m, sp["train"], seed=s)
                    traces[m].append(run_pooled_episode(env, pol, budget, unit))

            b_summary = {}
            print(
                f"{'Method':20s} | {'Cert%':>6s} | {'Prv%':>5s} | {'Dis%':>5s} | "
                f"{'OGC_F':>6s} | {'OGC_A':>6s} | {'Spd/U':>6s} | {'Plan%':>6s}"
            )
            for m in methods:
                mc = mean_certified(traces[m])
                ogc = oracle_gap_closed(traces[m], traces["uniform"], oracle_curves)
                ctm_u = compute_to_match(traces[m], traces["uniform"], axis="seconds")
                ctm_g = compute_to_match(traces[m], traces["tool_online_greedy"], axis="seconds")
                ovh = planning_overhead_pct(traces[m])
                b_summary[m] = {
                    "certified": mc,
                    "oracle_gap_closed": ogc,
                    "compute_to_match_uniform": ctm_u,
                    "compute_to_match_greedy": ctm_g,
                    "planning_overhead": ovh,
                }
                ogc_f = f"{ogc['oracle_gap_closed_final']*100:5.1f}%" if ogc["oracle_gap_closed_final"] is not None else "   n/a"
                ogc_a = f"{ogc['oracle_gap_closed_auc']*100:5.1f}%" if ogc["oracle_gap_closed_auc"] is not None else "   n/a"
                spd = f"{ctm_u['speedup_seconds']:5.2f}x" if ctm_u["speedup_seconds"] is not None else "   n/a"
                print(
                    f"{m:20s} | {mc['mean_certified']*100:5.1f}% | {mc['prove_rate']*100:4.1f}% | "
                    f"{mc['disprove_rate']*100:4.1f}% | {ogc_f} | {ogc_a} | {spd} | {ovh['planning_overhead_pct']:5.2f}%"
                )
            summary[split_name][bkey] = b_summary

    out_json = out_dir / "eval_summary_v2.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved full evaluation summary to {out_json}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=("audit", "llm", "eval"), required=True)
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--limit", type=int, default=1200)
    ap.add_argument("--seed", type=int, default=238)
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--model", default="deepseek-ai/DeepSeek-Prover-V1.5-RL")
    ap.add_argument("--samples", type=int, default=16)
    ap.add_argument("--n-train", type=int, default=40)
    ap.add_argument("--n-test", type=int, default=60)
    ap.add_argument("--temperature", type=float, default=0.8)
    ap.add_argument("--max-new-tokens", type=int, default=512)
    ap.add_argument("--force-4bit", action="store_true", default=None)
    ap.add_argument("--seeds", type=int, default=10)
    args = ap.parse_args()

    if args.phase == "audit":
        run_audit(args.limit, args.seed, args.timeout, args.out_dir)
    elif args.phase == "llm":
        run_llm_phase(
            model_id=args.model,
            samples=args.samples,
            n_train=args.n_train,
            n_test=args.n_test,
            temperature=args.temperature,
            max_new_tokens=args.max_new_tokens,
            force_4bit=args.force_4bit,
            seed=args.seed,
            timeout_s=args.timeout,
            out_dir=args.out_dir,
        )
    else:
        run_eval(args.out_dir, seeds=args.seeds)


if __name__ == "__main__":
    main()
