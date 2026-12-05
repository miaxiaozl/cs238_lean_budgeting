"""Freeze a 60-statement timed evaluation from the original Workbook pool."""

import hashlib
import json
import random
from collections import Counter
from pathlib import Path

from lean_budgeting.counterexample import applicable
from lean_budgeting.schema import Statement


ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results/workbook60_counterexample"
SOURCE = ROOT / "data/processed/validated.jsonl"
PREVIOUS = ROOT / "results/workbook30_escalation"
SEED = 23860
SIZE = 60
FAMILY_EXCLUSIONS = {"workbook_62922": "Same quadratic-roots template as development workbook_128799"}


def json_lines(path):
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def main():
    candidates = [row for row in json_lines(SOURCE)
                  if row["split"] == "train" and row["id"] not in FAMILY_EXCLUSIONS]
    selection = random.Random(SEED).sample(candidates, SIZE)
    development = json_lines(PREVIOUS / "test_targets.jsonl") + json_lines(
        ROOT / "results/aesop_workbook_pilot/targets.jsonl"
    )
    used_ids = {row["id"] for row in development}
    used_text = {"".join(row["proposition"].split()) for row in development}
    if any(row["id"] in used_ids or "".join(row["proposition"].split()) in used_text for row in selection):
        raise ValueError("Timed test overlaps the previous Workbook development data")
    targets = "".join(json.dumps({**row, "split": "test"}, ensure_ascii=False) + "\n" for row in selection)
    prior = json.loads((PREVIOUS / "evaluation_plan.json").read_text())
    witness_count = sum(applicable(Statement.from_dict(row)) for row in selection)
    design = {
        "source": str(SOURCE.relative_to(ROOT)),
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "selection": "Uniform seeded draw from the original 146-row pool after the recorded family exclusion. "
                     "These candidates were screened in the separate Workbook audit. No audit outcomes used.",
        "candidate_pool_count": len(candidates),
        "family_exclusions": FAMILY_EXCLUSIONS,
        "draw_seed": SEED,
        "size": SIZE,
        "target_ids": [row["id"] for row in selection],
        "target_sha256": hashlib.sha256(targets.encode()).hexdigest(),
        "source_split_counts": dict(Counter(row["source_split"] for row in selection)),
        "witness_available": witness_count,
        "expected_attempts": {"symbolic": 8 * SIZE, "counterexample": witness_count, "llm": 2 * SIZE},
        "per_attempt_timeout_s": {"symbolic": 5, "llm_check": 5, "counterexample": 15},
        "budget_s": prior["budgets_s"],
        "order_seeds": prior["order_seeds"],
        "pomcp": prior["pomcp"],
        "model": prior["model"],
        "model_name": prior["model_name"],
        "max_tokens": prior["max_tokens"],
        "temperature": prior["temperature"],
        "strip_line_comments": prior["strip_line_comments"],
        "primary_comparison": "Certificates at 120 seconds on one 60-statement batch, paired over three orders.",
    }
    OUT.mkdir(parents=True, exist_ok=True)
    for name, text in (("targets.jsonl", targets), ("evaluation_plan.json", json.dumps(design, indent=2) + "\n")):
        path = OUT / name
        if path.exists():
            if path.read_text() != text:
                raise ValueError(f"Frozen selection differs from {path}")
        else:
            path.write_text(text)
    print(f"Frozen {SIZE} targets from {len(candidates)} eligible rows with {witness_count} witness actions.")


if __name__ == "__main__":
    main()
