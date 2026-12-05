import argparse
import json
import platform
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

from .data import download, prepare
from .schema import Statement
from .verifier import LeanVerifier
from .session import PersistentLeanVerifier
from .workers import ChatCompletionGenerator, LLMWorker, SymbolicWorker, TACTICS, append_attempt


def local_verifier(root: Path, timeout_s: float, backend="persistent", startup_timeout_s=120) -> LeanVerifier:
    local = root / ".tools/elan/bin/lake"
    kwargs = {"project": root / ".tools/mathlib", "lake": local if local.exists() else "lake",
              "timeout_s": timeout_s, "elan_home": root / ".tools/elan" if local.exists() else None}
    if backend == "persistent":
        return PersistentLeanVerifier(**kwargs, repl=root / ".tools/repl", startup_timeout_s=startup_timeout_s)
    return LeanVerifier(**kwargs)


def environment(root: Path) -> dict:
    project = root / ".tools/mathlib"
    metadata = {"lean_toolchain": None, "mathlib_revision": None,
                "python_executable": sys.executable, "python_version": platform.python_version(),
                "verification_mode": "whole proof; axiom audit (backend logged per attempt)",
                "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"]}
    if (project / "lean-toolchain").exists():
        metadata["lean_toolchain"] = (project / "lean-toolchain").read_text().strip()
    if (project / ".git").exists():
        metadata["mathlib_revision"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=project, text=True).strip()
    repl = root / ".tools/repl"
    if (repl / ".git").exists():
        metadata["repl_revision"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=repl, text=True).strip()
    return metadata


def main() -> None:
    parser = argparse.ArgumentParser(description="Python workers for Lean budget allocation")
    parser.add_argument("--root", type=Path, default=Path.cwd())
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("download")
    prep = sub.add_parser("prepare")
    prep.add_argument("--limit", type=int, default=200)
    prep.add_argument("--seed", type=int, default=238)
    sub.add_parser("doctor")
    smoke = sub.add_parser("smoke")
    smoke.add_argument("--timeout", type=float, default=60)
    smoke.add_argument("--backend", choices=("persistent", "fresh"), default="persistent")
    smoke.add_argument("--startup-timeout", type=float, default=120)
    validate = sub.add_parser("validate", help="Check target types without attempting proofs")
    validate.add_argument("--input", type=Path, default=Path("data/processed/sample.jsonl"))
    validate.add_argument("--output", type=Path, default=Path("results/validation.jsonl"))
    validate.add_argument("--valid-output", type=Path, default=Path("data/processed/validated.jsonl"))
    validate.add_argument("--limit", type=int, default=200)
    validate.add_argument("--timeout", type=float, default=30)
    validate.add_argument("--startup-timeout", type=float, default=120)
    run = sub.add_parser("run")
    run.add_argument("--input", type=Path, default=Path("data/processed/validated.jsonl"))
    run.add_argument("--output", type=Path, default=Path("results/attempts.jsonl"))
    run.add_argument("--worker", choices=("symbolic", "llm"), default="symbolic")
    run.add_argument("--direction", choices=("prove", "disprove", "both"), default="both")
    run.add_argument("--tactics", nargs="+", choices=TACTICS, default=list(TACTICS))
    run.add_argument("--limit", type=int, default=5)
    run.add_argument("--attempts", type=int, default=1, help="LLM samples per direction")
    run.add_argument("--timeout", type=float, default=30, help="Seconds per proof (includes startup with fresh backend)")
    run.add_argument("--backend", choices=("persistent", "fresh"), default="persistent")
    run.add_argument("--startup-timeout", type=float, default=120)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.command == "download":
        print(json.dumps(download(root), indent=2))
    elif args.command == "prepare":
        print(json.dumps(prepare(root, args.limit, args.seed), indent=2))
    elif args.command == "doctor":
        print(json.dumps({**environment(root), "local_lake": (root / ".tools/elan/bin/lake").exists(),
                          "system_lake": shutil.which("lake"),
                          "dataset_present": (root / "data/raw/lean_workbook.json").exists()}, indent=2))
    elif args.command == "smoke":
        verifier = local_verifier(root, args.timeout, args.backend, args.startup_timeout)
        def fixture(identifier, proposition):
            return Statement(identifier, proposition, imports=("Mathlib.Tactic",), opens=())
        cases = [
            (fixture("true", "∀ n : ℕ, n + 0 = n"), "simp", "prove", "certified"),
            (fixture("false", "(1 : ℕ) = 2"), "norm_num", "disprove", "certified"),
            (fixture("bad_proof", "(1 : ℕ) = 2"), "rfl", "prove", "failed"),
            (fixture("placeholder", "True"), "sorry", "prove", "rejected"),
            (fixture("quantified_false", "∀ n : ℕ, n + 1 = n"),
             "intro h\nhave bad := h 0\nnorm_num at bad", "disprove", "certified"),
        ]
        report = []
        for statement, proof, direction, expected in cases:
            result = verifier.verify(statement, proof, direction)
            report.append({"id": statement.id, "direction": direction, "expected": expected,
                           "actual": result.status, "elapsed_s": result.elapsed_s,
                           "passed": result.status == expected, "stdout": result.stdout,
                           "stderr": result.stderr, "axioms": result.axioms})
            print(f"{statement.id}: {result.status} ({result.elapsed_s:.3f}s)", flush=True)
        destination = root / "results/smoke.json"
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps({"environment": environment(root), "cases": report}, indent=2))
        print(json.dumps(report, indent=2))
        if not all(r["passed"] for r in report):
            raise SystemExit(1)
    elif args.command == "validate":
        from dataclasses import asdict
        if args.limit < 1:
            parser.error("limit must be positive")
        verifier = local_verifier(root, args.timeout, startup_timeout_s=args.startup_timeout)
        rows = [Statement.from_dict(json.loads(line)) for line in
                (root / args.input).read_text().splitlines() if line.strip()][:args.limit]
        output, valid_output = root / args.output, root / args.valid_output
        if len({output.resolve(), valid_output.resolve(), (root / args.input).resolve()}) != 3:
            parser.error("input, output, and valid-output must be different files")
        output.parent.mkdir(parents=True, exist_ok=True)
        valid_output.parent.mkdir(parents=True, exist_ok=True)
        staging = valid_output.with_name(valid_output.name + ".part")
        counts = Counter()
        metadata = environment(root)
        try:
            with output.open("w") as log, staging.open("w") as accepted:
                for statement in rows:
                    result = verifier.validate(statement)
                    counts[result.status] += 1
                    log.write(json.dumps({"statement": asdict(statement), "verification": asdict(result),
                                          "environment": metadata}, ensure_ascii=False) + "\n")
                    log.flush()
                    if result.status == "valid_statement":
                        accepted.write(json.dumps(asdict(statement), ensure_ascii=False) + "\n")
                    print(f"{statement.id} {result.status} startup={result.startup_s:.3f}s check={result.proof_s:.3f}s", flush=True)
                    if result.status == "infrastructure_error":
                        raise SystemExit("Validation infrastructure failed; see output")
        finally:
            verifier.close()
        staging.replace(valid_output)
        print(json.dumps(dict(counts), indent=2))
    elif args.command == "run":
        if args.limit < 1 or args.attempts < 1:
            parser.error("limit and attempts must be positive")
        verifier = local_verifier(root, args.timeout, args.backend, args.startup_timeout)
        worker = (SymbolicWorker(verifier) if args.worker == "symbolic" else
                  LLMWorker(verifier, ChatCompletionGenerator.from_env()))
        metadata = environment(root)
        statements = [Statement.from_dict(json.loads(line)) for line in
                      (root / args.input).read_text().splitlines() if line.strip()][:args.limit]
        counts = Counter()
        directions = ("prove", "disprove") if args.direction == "both" else (args.direction,)
        for statement in statements:
            resolved = False
            for direction in directions:
                actions = args.tactics if args.worker == "symbolic" else range(args.attempts)
                for action in actions:
                    result = (worker.attempt(statement, direction, action) if args.worker == "symbolic"
                              else worker.attempt(statement, direction))
                    append_attempt(root / args.output, statement, result, metadata)
                    counts[result.verification.status] += 1
                    timing = f"total={result.elapsed_s:.3f}s"
                    if result.verification.startup_s is not None:
                        timing += (f" loading={result.verification.startup_s:.3f}s"
                                   f" proof={result.verification.proof_s or 0:.3f}s")
                    print(f"{statement.id} {direction} {result.verification.status} {timing}", flush=True)
                    if result.verification.status in ("infrastructure_error", "generation_error"):
                        raise SystemExit("Worker infrastructure failed; see the logged attempt")
                    if result.verification.status == "certified":
                        resolved = True
                        break
                if resolved:
                    break
        print(json.dumps(dict(counts), indent=2))
