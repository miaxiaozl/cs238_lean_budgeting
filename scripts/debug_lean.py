"""Measure setup vs proof costs and validate sampled targets, without model calls."""
import argparse
import json
import statistics
from collections import Counter
from dataclasses import asdict
from pathlib import Path

from lean_budgeting.cli import environment
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from lean_budgeting.workers import SymbolicWorker


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=200)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    root = Path(__file__).resolve().parents[1]
    verifier = PersistentLeanVerifier(root / ".tools/mathlib", root / ".tools/repl",
                                    root / ".tools/elan/bin/lake", elan_home=root / ".tools/elan",
                                    timeout_s=30, startup_timeout_s=120, max_requests=args.limit + 100)
    report = {"environment": environment(root), "controls": [], "validation": [], "pilot": []}
    output = root / "results/debug_after.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    def save():
        output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    try:
        controls = [
            ("true_1", "True", "trivial", "prove", "certified"),
            ("true_2", "True", "trivial", "prove", "certified"),
            ("bad", "False", "trivial", "prove", "failed"),
            ("no_leak", "True", "exact budget_target", "prove", "failed"),
            ("true_after_failure", "True", "trivial", "prove", "certified"),
            ("false_negated", "(1 : ℕ) = 2", "norm_num", "disprove", "certified"),
        ]
        for identifier, target, proof, direction, expected in controls:
            result = verifier.verify(Statement(identifier, target), proof, direction)
            report["controls"].append({"id": identifier, "expected": expected, "result": asdict(result)})
            save()
            print(f"control {identifier}: {result.status}; startup={result.startup_s:.3f}s proof={result.proof_s:.4f}s", flush=True)
            if result.status != expected:
                raise RuntimeError(f"Control failed: {identifier}")
        sample = [Statement.from_dict(json.loads(line)) for line in
                  (root / "data/processed/sample.jsonl").read_text().splitlines()][:args.limit]
        accepted = []
        for index, statement in enumerate(sample, 1):
            result = verifier.validate(statement)
            report["validation"].append({"statement": asdict(statement), "result": asdict(result)})
            if result.status == "valid_statement":
                accepted.append(statement)
            if result.status in ("infrastructure_error", "timeout"):
                save()
                raise RuntimeError("Validation did not finish; see report")
            if index % 25 == 0 or index == len(sample):
                save()
                print(f"validated {index}/{len(sample)}; valid={len(accepted)}", flush=True)
        valid_output = root / "data/processed/validated.jsonl"
        valid_output.write_text("".join(json.dumps(asdict(s), ensure_ascii=False) + "\n" for s in accepted))
        worker = SymbolicWorker(verifier)
        for statement in accepted[:5]:
            for direction in ("prove", "disprove"):
                result = worker.attempt(statement, direction, "simp")
                report["pilot"].append(result.to_dict())
                save()
                print(f"pilot {statement.id} {direction}: {result.verification.status} ({result.elapsed_s:.4f}s)", flush=True)
                if result.verification.status == "certified":
                    break
        report["summary"] = {
            "controls_passed": len(controls),
            "validation_counts": dict(Counter(r["result"]["status"] for r in report["validation"])),
            "pilot_counts": dict(Counter(r["verification"]["status"] for r in report["pilot"])),
            "warm_control_median_s": statistics.median(r["result"]["proof_s"] for r in report["controls"][1:]),
        }
        save()
        print(json.dumps(report["summary"], indent=2))
    finally:
        verifier.close()


if __name__ == "__main__":
    main()
