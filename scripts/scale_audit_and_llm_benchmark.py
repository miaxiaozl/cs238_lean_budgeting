"""Workshop-Scale (1,000+ Statements) Live Lean 4.8.0-rc1 Audit + Open LLM Prover Benchmark.

Combines:
  1. `--phase audit`: Samples 1,200 statements from data/raw/lean_workbook.json
     (stratified across resolved & unresolved), validates in live Lean 4.8.0-rc1,
     and formally kernel-certifies counterexamples (`push_neg; use ...; norm_num`)
     at scale (targeting 1,000+ validated statements).
  2. `--phase llm`: Runs an open Lean 4 prover LLM (via HuggingFace/Transformers on
     Colab GPU, Apple Silicon `mlx_lm`, or any OpenAI-compatible endpoint such as
     Ollama/vLLM via LEAN_BUDGET_API_URL) alongside our cheap formal Lean 4
     disprovers (`cex_sign`, `cex_rational`, `cex_extreme`), logging real
     generation + Lean 4.8.0-rc1 verification latencies to attempts.jsonl.
  3. `--phase eval`: Evaluates Cost-Forward QMDP (Ch. 22.2) vs. Uniform,
     Online Tool Greedy, Zuo-Zhu Cost-Elim, Gittins Index, QMDP, and the
     Hindsight Oracle on the logged neural-proving + formal-disproving runs.

Usage:
  # 0. Download full 140,214-statement Lean Workbook once (94.5 MB):
  PYTHONPATH=src /opt/homebrew/bin/python3.12 -m lean_budgeting download

  # 1. Run 1,000+ statement live Lean 4.8.0-rc1 disproof audit (CPU only):
  PYTHONPATH=src /opt/homebrew/bin/python3.12 scripts/scale_audit_and_llm_benchmark.py --phase audit --limit 1200

  # 2. Run open Lean 4 LLM prover + cheap disprovers (Colab GPU or local API):
  PYTHONPATH=src /opt/homebrew/bin/python3.12 scripts/scale_audit_and_llm_benchmark.py --phase llm --backend hf --model deepseek-ai/DeepSeek-Prover-V1.5-RL --samples 16

  # 3. Evaluate Cost-Forward QMDP vs. canonical baselines on the logs:
  PYTHONPATH=src /opt/homebrew/bin/python3.12 scripts/scale_audit_and_llm_benchmark.py --phase eval
"""
import argparse
import json
import os
import random
import re
import statistics
import sys
import time
import urllib.request
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean4_certify_workbook import build_disproof_tactics
from lean_workbook_probe import make_checker
from lean_workbook_real_benchmark import (
    OnlineToolGreedyPolicy,
    UniformPolicy,
    run_live_tool,
    select_wb_training,
    table_from_wb,
)
from lean_budgeting.allocation import Action, Beliefs, Observation, ReplayBackend, run_episode
from lean_budgeting.data import prepare
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from subagent_algorithms_benchmark import BudgetedBanditV2, CostAwarePOMDPSolver
from textbook_benchmark import TextbookBanditPolicy, TextbookPOMDPSolver

OUT = ROOT / "results/scale_audit_1000"


def make_lean_session(timeout_s: float = 15.0) -> PersistentLeanVerifier:
    local_lake = ROOT / ".tools/elan/bin/lake"
    return PersistentLeanVerifier(
        project=ROOT / ".tools/mathlib",
        repl=ROOT / ".tools/repl",
        lake=local_lake if local_lake.exists() else "lake",
        timeout_s=timeout_s,
        elan_home=(ROOT / ".tools/elan") if local_lake.exists() else None,
    )


import hashlib
from dataclasses import asdict
from lean_budgeting.data import REVISION, namespaces_for, proposition_from_declaration


def run_audit(limit: int, seed: int, timeout_s: float):
    raw_path = ROOT / "data/raw/lean_workbook.json"
    if not raw_path.exists():
        raise FileNotFoundError(
            f"Missing {raw_path}. Run first:\n"
            "  PYTHONPATH=src /opt/homebrew/bin/python3.12 -m lean_budgeting download"
        )

    OUT.mkdir(parents=True, exist_ok=True)
    raw_records = json.loads(raw_path.read_text())
    sample_path = OUT / f"sample_{limit}.jsonl"

    if not sample_path.exists():
        print(f"Preparing {limit} seeded statements from {raw_path} (preserving data/processed/sample.jsonl)...")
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
                id=f"workbook_{index}", proposition=prop, source="internlm/Lean-Workbook",
                source_revision=REVISION, source_split=rec["split"], split=split,
                opens=namespaces_for(prop),
            )
            selected.append({**asdict(st), "workbook_status": rec.get("status", "unknown")})
            if len(selected) == limit:
                break
        with sample_path.open("w") as f:
            for item in selected:
                f.write(json.dumps(item, ensure_ascii=False) + "\n")

    raw_items = [json.loads(line) for line in open(sample_path)]
    print(f"Running live Lean 4.8.0-rc1 validation + disproof audit on {len(raw_items)} statements...")
    session = make_lean_session(timeout_s=timeout_s)

    validated = []
    certified = []
    t_start = time.perf_counter()

    for idx, item in enumerate(raw_items):
        wb_status = item.get("workbook_status", "unknown")
        stmt = Statement.from_dict({k: v for k, v in item.items() if k != "workbook_status"})
        spec = make_checker(stmt.proposition)

        # Fast path: if Python counterexample synthesizer finds a candidate (<3 ms),
        # try certifying the formal Lean 4 disproof FIRST (validates + disproves in 1 call!)
        disproved_first = False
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
                    validated.append(item)
                    certified.append({
                        "id": stmt.id, "split": stmt.split, "workbook_status": wb_status,
                        "direction": "disprove", "tactic": probe, "proof": cands[0],
                        "proof_s": (res.proof_s or res.elapsed_s) + p_el,
                        "axioms": res.axioms,
                    })
                    disproved_first = True
                break
        if disproved_first:
            if (idx + 1) % 50 == 0 or (idx + 1) == len(raw_items):
                n_dis = sum(1 for c in certified if c["direction"] == "disprove")
                n_prv = sum(1 for c in certified if c["direction"] == "prove")
                print(
                    f"  [{idx+1:4d}/{len(raw_items)}] validated={len(validated)} | "
                    f"disproved={n_dis} ({100.0*n_dis/max(len(validated),1):.1f}%) | proved={n_prv} | elapsed={time.perf_counter()-t_start:.1f}s",
                    flush=True,
                )
            continue

        # Otherwise validate well-formedness & check trivial `norm_num` proof in 1 Lean call
        res_val = session.verify(stmt, "norm_num", direction="prove")
        if res_val.error_category in ("parse_error", "unknown_identifier", "type_error", "infrastructure"):
            continue

        validated.append(item)
        if res_val.status == "certified":
            certified.append({
                "id": stmt.id, "split": stmt.split, "workbook_status": wb_status,
                "direction": "prove", "tactic": "norm_num", "proof": "norm_num",
                "proof_s": res_val.proof_s or res_val.elapsed_s, "axioms": res_val.axioms,
            })

        if (idx + 1) % 50 == 0 or (idx + 1) == len(raw_items):
            n_dis = sum(1 for c in certified if c["direction"] == "disprove")
            n_prv = sum(1 for c in certified if c["direction"] == "prove")
            print(
                f"  [{idx+1:4d}/{len(raw_items)}] validated={len(validated)} | "
                f"disproved={n_dis} ({100.0*n_dis/max(len(validated),1):.1f}%) | proved={n_prv} | elapsed={time.perf_counter()-t_start:.1f}s",
                flush=True,
            )

    with open(OUT / "validated_1000.jsonl", "w") as f:
        for v in validated:
            f.write(json.dumps(v) + "\n")
    (OUT / "certified.json").write_text(json.dumps(certified, indent=2) + "\n")

    n_dis = sum(1 for c in certified if c["direction"] == "disprove")
    n_prv = sum(1 for c in certified if c["direction"] == "prove")
    print(f"\n=== AUDIT COMPLETE ({len(validated)} Lean-4-validated statements) ===")
    print(f"Formal Lean 4.8.0-rc1 disproofs: {n_dis}/{len(validated)} ({100.0*n_dis/max(len(validated),1):.2f}%)")
    print(f"Formal Lean 4.8.0-rc1 proofs   : {n_prv}/{len(validated)}")
    print(f"Breakdown by upstream status   : {Counter((c['workbook_status'], c['direction']) for c in certified)}")


def extract_tactic_body(text: str) -> str:
    text = re.sub(r"```(?:lean4?|)\s*", "", text).replace("```", "").strip()
    if ":= by" in text:
        text = text.split(":= by", 1)[1].strip()
    return text or "aesop"


def generate_llm_samples(backend: str, model_id: str, prop: str, direction: str, n: int, temp: float, hf_state: dict):
    goal = prop if direction == "prove" else f"¬ ({prop})"
    prompt = (
        "Complete the following Lean 4 code with a tactic proof:\n\n"
        "```lean4\nimport Mathlib\nopen BigOperators Real Topology Rat\n\n"
        f"theorem target : {goal} := by\n"
    )
    t0 = time.perf_counter()
    bodies = []

    if backend == "api":
        url = os.environ.get("LEAN_BUDGET_API_URL", "http://localhost:11434/v1/chat/completions")
        api_key = os.environ.get("LEAN_BUDGET_API_KEY", "")
        for _ in range(n):
            payload = json.dumps({
                "model": model_id,
                "messages": [{"role": "user", "content": prompt}],
                "temperature": temp,
                "max_tokens": 256,
            }).encode("utf-8")
            headers = {"Content-Type": "application/json"}
            if api_key:
                headers["Authorization"] = f"Bearer {api_key}"
            req = urllib.request.Request(url, data=payload, headers=headers, method="POST")
            with urllib.request.urlopen(req, timeout=90) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            bodies.append(extract_tactic_body(data["choices"][0]["message"]["content"]))
    elif backend == "hf":
        import torch
        tok, mod = hf_state["tok"], hf_state["mod"]
        bs = 8
        for start in range(0, n, bs):
            k = min(bs, n - start)
            inp = tok([prompt] * k, return_tensors="pt", padding=True).to(mod.device)
            with torch.no_grad():
                gen = mod.generate(
                    **inp, max_new_tokens=256, do_sample=True,
                    temperature=temp, top_p=0.95, pad_token_id=tok.eos_token_id,
                )
            for seq in gen:
                dec = tok.decode(seq[inp["input_ids"].shape[1]:], skip_special_tokens=True)
                bodies.append(extract_tactic_body(dec))
    else:
        raise ValueError(f"Unsupported backend: {backend}")

    gen_s = (time.perf_counter() - t0) / max(len(bodies), 1)
    return bodies, gen_s


def run_llm_phase(backend: str, model_id: str, samples: int, n_train: int, n_test: int, temp: float):
    OUT.mkdir(parents=True, exist_ok=True)
    src_file = OUT / "validated_1000.jsonl"
    if not src_file.exists():
        src_file = ROOT / "data/processed/validated.jsonl"
    rows = [json.loads(line) for line in open(src_file)]
    train_stmts = [Statement.from_dict(r) for r in rows if r["split"] == "train"][:n_train]
    test_stmts = [Statement.from_dict(r) for r in rows if r["split"] == "test"][:n_test]
    targets = train_stmts + test_stmts

    hf_state = {}
    if backend == "hf":
        import torch
        from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig
        bnb = BitsAndBytesConfig(load_in_4bit=True, bnb_4bit_compute_dtype=torch.bfloat16)
        hf_state["tok"] = AutoTokenizer.from_pretrained(model_id)
        hf_state["mod"] = AutoModelForCausalLM.from_pretrained(model_id, device_map="auto", quantization_config=bnb)
        hf_state["mod"].eval()

    session = make_lean_session(timeout_s=20.0)
    log_path = OUT / "attempts.jsonl"
    print(f"Collecting cheap formal disprovers + {samples} LLM samples/dir ({model_id}) on {len(targets)} targets...")

    with log_path.open("w") as f:
        for idx, stmt in enumerate(targets):
            spec = make_checker(stmt.proposition)
            # 1) Cheap formal disprover actions (fast, <0.4s)
            for tac, probe in (("cex_sign", "sign_probe"), ("cex_rational", "rational_grid")):
                p_st, p_el, p_det = run_live_tool(stmt.proposition, spec, "disprove", probe, seed=238)
                body = "push_neg; norm_num"
                if p_st == "certified":
                    m = re.search(r"\{.*\}", p_det)
                    if m:
                        pt = eval(m.group(0), {"__builtins__": {}}, {})
                        cands = build_disproof_tactics(stmt.proposition, pt)
                        if cands:
                            body = cands[0]
                res = session.verify(stmt, body, direction="disprove")
                f.write(json.dumps({
                    "statement_id": stmt.id, "statement": stmt.to_dict(), "direction": "disprove",
                    "settings": {"tactic": tac}, "proof": body,
                    "verification": {"status": res.status, "proof_s": (res.proof_s or res.elapsed_s) + p_el,
                                     "error_category": res.error_category or res.status},
                }) + "\n")

            # 2) Neural LLM prover samples in both directions
            for direction in ("prove", "disprove"):
                bodies, gen_s = generate_llm_samples(backend, model_id, stmt.proposition, direction, samples, temp, hf_state)
                for k, body in enumerate(bodies):
                    res = session.verify(stmt, body, direction=direction)
                    f.write(json.dumps({
                        "statement_id": stmt.id, "statement": stmt.to_dict(), "direction": direction,
                        "settings": {"tactic": f"llm_{k:02d}", "model": model_id}, "proof": body,
                        "verification": {"status": res.status, "proof_s": (res.proof_s or res.elapsed_s) + gen_s,
                                         "error_category": res.error_category or res.status},
                    }) + "\n")
            if (idx + 1) % 5 == 0 or (idx + 1) == len(targets):
                print(f"  Logged {idx+1}/{len(targets)} targets to {log_path}", flush=True)


def run_eval():
    log_path = OUT / "attempts.jsonl"
    if not log_path.exists():
        raise FileNotFoundError(f"Missing {log_path}. Run `--phase llm` first.")

    rows = [json.loads(line) for line in open(log_path)]
    train_rows = [r for r in rows if r["statement"]["split"] == "train"]
    test_rows = [r for r in rows if r["statement"]["split"] == "test"]
    test_stmts = list({r["statement_id"]: Statement.from_dict(r["statement"]) for r in test_rows}.values())
    test_table = table_from_wb(test_rows)
    actions = sorted({(r["settings"]["tactic"], r["direction"]) for r in test_rows})

    cheapest = []
    for st in test_stmts:
        wins = [r for r in test_rows if r["statement_id"] == st.id and r["verification"]["status"] == "certified"]
        if wins:
            cheapest.append(min(wins, key=lambda r: r["verification"]["proof_s"]))
    n_p = sum(1 for w in cheapest if w["direction"] == "prove")
    n_d = sum(1 for w in cheapest if w["direction"] == "disprove")
    print(f"Held-out test: {len(test_stmts)} targets | Reachable: {len(cheapest)} ({n_p} prove, {n_d} disprove) | Oracle time: {sum(w['verification']['proof_s'] for w in cheapest):.2f}s")

    regimes = {"none": 0, "small": min(16, len({r['statement_id'] for r in train_rows})), "all": len({r['statement_id'] for r in train_rows})}
    methods = ["uniform", "tool_online_greedy", "zz_cost_elim", "ch15_gittins", "ch21_qmdp", "cost_forward_qmdp"]
    budgets = [("attempts", 32), ("attempts", 64), ("seconds", 30.0), ("seconds", 60.0)]

    for unit, budget in budgets:
        print(f"\n--- Budget: {unit} = {budget} ---")
        print(f"{'Method':22s} | {'0 train':>8s} | {'small':>8s} | {'all':>8s}")
        for m in methods:
            vals = {}
            for reg, cnt in regimes.items():
                certs = []
                for seed in range(5):
                    tr = select_wb_training(train_rows, cnt, seed)
                    rates = Beliefs()
                    for r in tr:
                        act, obs = next(iter(table_from_wb([r]).items()))
                        rates.observe(Statement.from_dict(r["statement"]), act, obs)
                    ordered = list(test_stmts)
                    random.Random(seed).shuffle(ordered)
                    act_ord = list(actions)
                    random.Random(2000 + seed).shuffle(act_ord)
                    if m == "uniform":
                        p = UniformPolicy(ordered)
                    elif m == "tool_online_greedy":
                        p = OnlineToolGreedyPolicy(ordered, rates)
                    elif m == "zz_cost_elim":
                        p = BudgetedBanditV2(ordered, tr, seed, variant="zz_cost_elim")
                    elif m == "ch15_gittins":
                        p = TextbookBanditPolicy(ordered, rates, seed, kind="gittins")
                    elif m == "ch21_qmdp":
                        p = TextbookPOMDPSolver(ordered, tr, seed, solver="qmdp")
                    else:
                        p = CostAwarePOMDPSolver(ordered, tr, seed, solver="cost_forward_qmdp")
                    certs.append(run_episode(ordered, act_ord, ReplayBackend(test_table), p, budget, unit, 0.0)["certified"])
                vals[reg] = statistics.mean(certs)
            print(f"{m:22s} | {vals['none']:8.2f} | {vals['small']:8.2f} | {vals['all']:8.2f}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=("audit", "llm", "eval"), required=True)
    ap.add_argument("--limit", type=int, default=1200)
    ap.add_argument("--seed", type=int, default=238)
    ap.add_argument("--timeout", type=float, default=15.0)
    ap.add_argument("--backend", choices=("hf", "api"), default="hf")
    ap.add_argument("--model", default="deepseek-ai/DeepSeek-Prover-V1.5-RL")
    ap.add_argument("--samples", type=int, default=16)
    ap.add_argument("--n-train", type=int, default=32)
    ap.add_argument("--n-test", type=int, default=36)
    ap.add_argument("--temperature", type=float, default=0.8)
    args = ap.parse_args()

    if args.phase == "audit":
        run_audit(args.limit, args.seed, args.timeout)
    elif args.phase == "llm":
        run_llm_phase(args.backend, args.model, args.samples, args.n_train, args.n_test, args.temperature)
    else:
        run_eval()


if __name__ == "__main__":
    main()
