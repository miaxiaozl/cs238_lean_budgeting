"""Collect a fixed symbolic/LLM attempt table and separate reference checks."""

import argparse
import hashlib
import json
import platform
from collections import Counter
from contextlib import closing
from dataclasses import asdict
from importlib.metadata import version
from pathlib import Path
from textwrap import dedent
from time import perf_counter

from escalation_comparison import DIRECTIONS, TACTICS, read_rows, tactic_for
from lean_budgeting.cli import environment
from lean_budgeting.counterexample import ACTION as WITNESS_ACTION, CounterexampleWorker, applicable
from lean_budgeting.schema import Attempt, Generation, Statement
from lean_budgeting.session import PersistentLeanVerifier
from lean_budgeting.workers import LLMWorker, SymbolicWorker, append_attempt


ROOT = Path(__file__).resolve().parents[1]
MODEL = "project-numina/Kimina-Prover-Preview-Distill-1.5B"
MAX_TOKENS = 256
HEARTBEATS = 200_000
TIMEOUT_S = 5
BUDGETS_S = [5, 15, 30, 60, 120]
REPLAY_SEEDS = 3
SOURCE = "fresh_handwritten_escalation"


class LocalKimina:
    def __init__(self, snapshot, strip_line_comments=False):
        from mlx.core import default_device
        from mlx_lm import load, stream_generate
        from mlx_lm.sample_utils import make_sampler

        self.snapshot = snapshot
        self.strip_line_comments = strip_line_comments
        self.stream = stream_generate
        self.sampler = make_sampler(temp=0.0)
        started = perf_counter()
        self.model, self.tokenizer = load(str(snapshot))
        self.load_s = perf_counter() - started
        self.device = str(default_device())
        self.quantization = json.loads((snapshot / "config.json").read_text()).get("quantization")

    def generate(self, statement, direction):
        proposition = f"({statement.proposition})"
        if direction == "disprove":
            proposition = f"¬ {proposition}"
        header = "\n".join([*(f"import {name}" for name in statement.imports),
                            *(f"open {name}" for name in statement.opens),
                            f"theorem target : {proposition} := by"])
        messages = [
            {"role": "system", "content": "You are an expert in mathematics and Lean 4."},
            {"role": "user", "content": (
                "Complete the exact Lean 4 theorem. Return only a short Lean 4 tactic proof. "
                "Do not change the statement or use sorry, admit, new axioms, or metaprogramming.\n"
                f"```lean4\n{header}\n```")},
        ]
        prompt = self.tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
        prompt += "```lean4\n" + header + "\n  "
        completion = ""
        with closing(self.stream(self.model, self.tokenizer, prompt=prompt, max_tokens=MAX_TOKENS,
                                 sampler=self.sampler)) as responses:
            for response in responses:
                completion += response.text
                if "```" in completion:
                    break
        proof = dedent("  " + completion.partition("```")[0]).strip()
        if self.strip_line_comments:
            proof = remove_line_comments(align_completion(completion))
        return Generation(
            proof, MODEL,
            {"prompt_tokens": response.prompt_tokens, "completion_tokens": response.generation_tokens},
            {"completion": completion, "finish_reason": response.finish_reason},
            {"model_revision": self.snapshot.name, "quantization": self.quantization,
             "max_tokens": MAX_TOKENS, "temperature": 0, "strip_line_comments": self.strip_line_comments,
             "prompt_messages": messages, "assistant_prefix": "```lean4\n" + header + "\n  "},
        )


def write_json(path, contents):
    path.with_suffix(".part").write_text(json.dumps(contents, indent=2, ensure_ascii=False) + "\n")
    path.with_suffix(".part").replace(path)


def load_panel(path, unlabeled=False):
    rows = list(read_rows([path]))
    if not rows or len({row["id"] for row in rows}) != len(rows):
        raise ValueError("Provide a nonempty benchmark with unique statement IDs")
    if unlabeled:
        return [(Statement.from_dict(row), None) for row in rows]
    return [(Statement(row["id"], row["proposition"], source=SOURCE, source_revision="v1",
                       split=row["split"]), row) for row in rows]


def prepare_manifest(out, dataset, panel, unlabeled=False):
    configuration = {"dataset": str(dataset), "dataset_sha256": hashlib.sha256(dataset.read_bytes()).hexdigest(),
                     "model": MODEL, "max_tokens": MAX_TOKENS, "temperature": 0, "heartbeats": HEARTBEATS,
                     "timeout_s": TIMEOUT_S, "planned_replay_budgets_s": BUDGETS_S,
                     "planned_paired_seeds": REPLAY_SEEDS, "machine": platform.machine(),
                     "lean_environment": environment(ROOT), "split_counts": dict(Counter(s.split for s, _ in panel))}
    if unlabeled:
        configuration["reference_labels"] = "unavailable"
    path = out / "manifest.json"
    if path.exists():
        manifest = json.loads(path.read_text())
        if manifest["configuration"] != configuration:
            raise ValueError("Collection configuration differs from the saved manifest")
        return manifest
    for split in ("train", "test"):
        with (out / f"{split}_targets.jsonl").open("x") as stream:
            for statement, _ in panel:
                if statement.split == split:
                    stream.write(json.dumps(asdict(statement), ensure_ascii=False) + "\n")
    manifest = {"configuration": configuration}
    write_json(path, manifest)
    return manifest


def audit_references(panel, verifier, path):
    completed = {row["statement_id"] for row in read_rows([path])} if path.exists() else set()
    for statement, setup in panel:
        if statement.id in completed:
            continue
        direction = setup["reference_direction"]
        verification = verifier.verify(statement, setup["reference"], direction)
        if verification.status != "certified":
            raise RuntimeError(f"Reference for {statement.id}: {verification.stdout} {verification.stderr}")
        row = {"statement_id": statement.id, "family": setup["family"], "split": statement.split,
               "direction": direction, "verification": asdict(verification)}
        with path.open("a") as stream:
            stream.write(json.dumps(row, ensure_ascii=False) + "\n")


def collect(panel, worker, tactics, path, metadata, directions=DIRECTIONS):
    previous = list(read_rows([path])) if path.exists() else []
    done = {(row["statement_id"], tactic_for(row), row["direction"]) for row in previous}
    for statement, setup in panel:
        for tactic in tactics:
            for direction in directions:
                if (statement.id, tactic, direction) in done:
                    continue
                if tactic == "llm":
                    attempt = worker.attempt(statement, direction)
                else:
                    attempt = worker.attempt(statement, direction, tactic)
                status = attempt.verification.status
                if status in {"infrastructure_error", "generation_error"}:
                    error = attempt.error or attempt.verification.stderr
                    raise RuntimeError(f"{statement.id} {tactic} {direction}: {error}")
                if status == "certified" and setup is not None and direction != setup["reference_direction"]:
                    raise RuntimeError(f"Certificate contradicts the independently checked reference for {statement.id}")
                append_attempt(path, statement, attempt, metadata)
                if tactic in ("llm", WITNESS_ACTION[0]) or status == "certified":
                    duration = f", generation {attempt.generation_s:.3f}s" if tactic == "llm" else ""
                    if tactic == WITNESS_ACTION[0]:
                        cost = attempt.settings["search_setup_s"] + verification_time(attempt)
                        duration = f", warm search {cost:.3f}s"
                    print(f"{statement.id} {tactic} {direction}: {status}{duration}", flush=True)


def verification_time(attempt):
    result = attempt.verification
    return result.proof_s if result.proof_s is not None else result.elapsed_s


def align_completion(completion):
    body = completion.partition("```")[0]
    lines = body.splitlines()
    tail = [line for line in lines[1:] if line.strip()]
    indent = 3 if tail and min(len(line) - len(line.lstrip(" ")) for line in tail) == 3 else 2
    return dedent(" " * indent + body).strip()


def remove_line_comments(proof):
    lines = (line for line in proof.splitlines() if not line.lstrip().startswith("--"))
    return dedent("\n".join(lines)).strip()


def recheck_model_outputs(panel, verifier, out, strip_line_comments=False):
    references = {statement.id: setup["reference_direction"] for statement, setup in panel if setup is not None}
    source = out / "llm_attempts.jsonl"
    aligned = out / "normalized_llm_attempts.jsonl"
    if strip_line_comments and aligned.exists():
        source = aligned
    raw = list(read_rows([source]))
    if {(row["statement_id"], row["direction"]) for row in raw} != {
        (statement.id, direction) for statement, _ in panel for direction in DIRECTIONS
    } or len(raw) != 2 * len(panel):
        raise ValueError("Expected one measured LLM attempt for every statement and direction")
    log = out / "comment_cleaned_llm_attempts.jsonl" if strip_line_comments else aligned
    provenance_key = "comment_rechecked_from" if strip_line_comments else "layout_rechecked_from"
    done = {(row["statement_id"], row["direction"]) for row in read_rows([log])} if log.exists() else set()
    for row in raw:
        identifier, direction = row["statement_id"], row["direction"]
        if (identifier, direction) in done:
            continue
        proof = align_completion(row["raw_response"]["completion"])
        if strip_line_comments:
            proof = remove_line_comments(proof)
        if proof == row["proof"]:
            with log.open("a") as stream:
                stream.write(json.dumps(row, ensure_ascii=False) + "\n")
            continue
        statement = Statement.from_dict(row["statement"])
        verification = verifier.verify(statement, proof, direction)
        if verification.status == "infrastructure_error":
            raise RuntimeError(f"{identifier} {direction}: {verification.stderr}")
        if verification.status == "certified" and identifier in references and direction != references[identifier]:
            raise RuntimeError(f"Certificate contradicts the independently checked reference for {identifier}")
        attempt = Attempt(
            identifier, direction, "llm", proof, verification, row["generation_s"] + verification.elapsed_s,
            generation_s=row["generation_s"], model=row["model"], usage=row["usage"],
            raw_response=row["raw_response"], settings={**row["settings"], provenance_key: row["attempt_id"]},
        )
        append_attempt(log, statement, attempt, row["environment"])
        before = row["verification"]["status"]
        print(f"{identifier} {direction}: {before} → {verification.status}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("symbolic", "counterexample", "llm", "recheck"))
    parser.add_argument("--dataset", type=Path, default=ROOT / "data/escalation_fresh.jsonl")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--model-snapshot", type=Path)
    parser.add_argument("--unlabeled", action="store_true",
                        help="Read plain Statement records and score checked certificates without reference labels")
    parser.add_argument("--strip-line-comments", action="store_true",
                        help="Align tactic text and discard standalone Lean line comments before checks")
    args = parser.parse_args()
    if args.phase == "llm" and (args.model_snapshot is None or not args.model_snapshot.is_dir()):
        parser.error("The LLM phase needs a locally downloaded Kimina model snapshot")
    panel = load_panel(args.dataset, args.unlabeled)
    args.output.mkdir(parents=True, exist_ok=True)
    manifest = prepare_manifest(args.output, args.dataset, panel, args.unlabeled)
    stage = "recheck_comment_cleaned" if args.phase == "recheck" and args.strip_line_comments else args.phase
    env = manifest["configuration"]["lean_environment"]
    reference_path = args.output / "reference_checks.jsonl"
    verifier = PersistentLeanVerifier(
        ROOT / ".tools/mathlib", ROOT / ".tools/repl", ROOT / ".tools/elan/bin/lake",
        elan_home=ROOT / ".tools/elan", timeout_s=15 if args.phase == "counterexample" else TIMEOUT_S,
        heartbeats=HEARTBEATS,
        startup_timeout_s=300, max_requests=1000,
    )
    try:
        warm = verifier.verify(Statement("warm", "True"), "trivial")
        if warm.status != "certified":
            raise RuntimeError(f"Lean warmup failed: {warm.stdout} {warm.stderr}")
        manifest[f"{stage}_lean_warmup_s"] = warm.elapsed_s
        print(f"{stage} Lean warmup {warm.elapsed_s:.2f}s", flush=True)
        if args.phase == "symbolic":
            if not args.unlabeled:
                audit_references(panel, verifier, reference_path)
            collect(panel, SymbolicWorker(verifier), TACTICS[:-1], args.output / "symbolic_attempts.jsonl", env)
        elif args.phase == "counterexample":
            tactic, direction = WITNESS_ACTION
            manifest["counterexample_timeout_s"] = verifier.timeout_s
            collect([(statement, setup) for statement, setup in panel if applicable(statement)],
                    CounterexampleWorker(verifier), (tactic,), args.output / "counterexample_attempts.jsonl",
                    env, directions=(direction,))
        elif args.phase == "llm":
            if not manifest.get("symbolic_complete"):
                raise RuntimeError("Finish the symbolic phase and reference audit before model collection")
            generator = LocalKimina(args.model_snapshot, strip_line_comments=args.strip_line_comments)
            mlx_runtime = {"model_revision": args.model_snapshot.name, "device": generator.device,
                           "quantization": generator.quantization,
                           "mlx_version": version("mlx"), "mlx_lm_version": version("mlx-lm")}
            if manifest.get("mlx_runtime", mlx_runtime) != mlx_runtime:
                raise RuntimeError("An existing LLM run used a different model or runtime")
            if manifest.get("llm_strip_line_comments", False) != args.strip_line_comments and (
                args.output / "llm_attempts.jsonl"
            ).exists():
                raise RuntimeError("An existing LLM run used different proof extraction settings")
            manifest["mlx_runtime"] = mlx_runtime
            manifest["llm_strip_line_comments"] = args.strip_line_comments
            manifest["model_load_s"] = generator.load_s
            started = perf_counter()
            generator.generate(Statement("warm", "True"), "prove")
            manifest["model_warmup_generation_s"] = perf_counter() - started
            write_json(args.output / "manifest.json", manifest)
            collect(panel, LLMWorker(verifier, generator), ("llm",), args.output / "llm_attempts.jsonl", env)
        else:
            if not manifest.get("llm_complete"):
                raise RuntimeError("Finish the timed model collection before rechecking output alignment")
            recheck_model_outputs(panel, verifier, args.output, args.strip_line_comments)
    finally:
        verifier.close()
    manifest[f"{stage}_complete"] = True
    write_json(args.output / "manifest.json", manifest)


if __name__ == "__main__":
    main()
