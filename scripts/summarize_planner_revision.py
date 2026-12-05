"""Export compact, inspectable evidence for the deadline/applicability revision."""
import hashlib
import json
import math
from pathlib import Path
from statistics import mean

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/planner_revision"


def main():
    report = json.loads((OUT / "summary.json").read_text())
    episodes = json.loads((OUT / "episodes.json").read_text())
    rows = [json.loads(line) for line in (OUT / "attempts.jsonl").read_text().splitlines()]
    outcomes = {(r["statement_id"], r["settings"]["tactic"], r["direction"]):
                int(r["verification"]["status"] == "certified") for r in rows}
    predictions = [p for p in report["predictions"] if p["statement_id"].startswith("revision_validation_")]
    calibration = {}
    for model in ("old16", "coarse32", "feature32"):
        pairs = [(p[model], outcomes[p["statement_id"], p["tactic"], p["direction"]]) for p in predictions]
        calibration[model] = {
            "n_actions": len(pairs),
            "brier": mean((p - y) ** 2 for p, y in pairs),
            "log_loss": -mean(y * math.log(p) + (1 - y) * math.log1p(-p) for p, y in pairs),
        }
    diagnostics = []
    for s in report["summaries"]:
        matching = [e for e in episodes if all(e[k] == s[k] for k in ("cohort", "unit", "budget", "policy"))]
        decisions = sum(len(e["completed_simulations"]) for e in matching)
        diagnostics.append({**s, "search_decisions": decisions,
                            "greedy_fallback_fraction": sum(e["greedy_fallbacks"] for e in matching) / decisions if decisions else None,
                            "deadline_hit_fraction": sum(e["planning_deadline_hits"] for e in matching) / decisions if decisions else None,
                            "certified_by_seed": [e["certified"] for e in matching]})
    paths = [*sorted((ROOT / "src/lean_budgeting").glob("*.py")),
             ROOT / "scripts/planner_revision.py", ROOT / "scripts/summarize_planner_revision.py",
             OUT / "attempts.jsonl", OUT / "collection_manifest.json", OUT / "summary.json", OUT / "episodes.json",
             ROOT / "results/allocation_pilot/attempts.jsonl", ROOT / "results/pomdp_pilot/attempts.jsonl"]
    report.update(summaries=diagnostics, validation_action_prediction_scores=calibration,
                  scoring_note="Initial per-action predictions against 96 fixed validation outcomes; correlated targets, not population calibration.",
                  source_and_data_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
                  evaluation_note="320 serial episodes; five seeds, two cohorts, four budgets, eight methods. Wall deadlines make exact traces timing-sensitive.")
    destination = ROOT / "docs/planner_revision_results.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"calibration": calibration, "episodes": len(episodes),
                      "max_overrun_s": max(e["budget_overrun_s"] for e in episodes)}, indent=2))
    for s in diagnostics:
        if s["cohort"] == "validation" and s["unit"] == "attempts" and s["budget"] == 8:
            print(s["policy"], s["mean_certified"], s["greedy_fallback_fraction"])
    print("modular example", [p for p in report["predictions"] if p["statement_id"] == "pomdp_test_06" and p["direction"] == "prove"])


if __name__ == "__main__":
    main()
