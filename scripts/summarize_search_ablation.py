"""Diagnose action-selection mistakes without feeding them back into fitting."""
import argparse
import json
from statistics import mean

from planner_revision import ROOT, read_rows

OUT = ROOT / "results/search_ablation"


def main():
    global OUT
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=type(OUT), default=OUT)
    OUT = parser.parse_args().output_dir.resolve()
    report = json.loads((OUT / "summary.json").read_text())
    episodes = json.loads((OUT / "episodes.json").read_text())
    rows = read_rows(ROOT / "results/pomdp_pilot/attempts.jsonl") + read_rows(ROOT / "results/planner_revision/attempts.jsonl")
    truths = {}
    for r in rows:
        if r["verification"]["status"] == "certified":
            truth = r["direction"] == "prove"
            assert r["statement_id"] not in truths or truths[r["statement_id"]] == truth
            truths[r["statement_id"]] = truth
    for e in episodes:
        e["wrong_direction_calls"] = sum(
            t["action"].get("statement_id") in truths and
            (t["action"].get("direction") == "prove") != truths[t["action"]["statement_id"]]
            for t in e["trace"] if t["status"] in ("certified", "failed", "timeout", "rejected"))
        e["solvable_abandoned"] = len(set(e["abandoned_ids"]) & truths.keys())
    for s in report["summaries"]:
        batch = sorted([e for e in episodes if all(e[k] == s[k] for k in ("cohort", "unit", "budget", "policy"))], key=lambda e: e["seed"])
        current = sorted([e for e in episodes if all(e[k] == s[k] for k in ("cohort", "unit", "budget")) and e["policy"] == "current"], key=lambda e: e["seed"])
        deltas = [e["certified"] - c["certified"] for e, c in zip(batch, current)]
        s.update(mean_wrong_direction_calls=mean(e["wrong_direction_calls"] for e in batch),
                 mean_solvable_abandoned=mean(e["solvable_abandoned"] for e in batch),
                 delta_vs_current_by_seed=deltas,
                 wins_ties_losses_vs_current=[sum(d > 0 for d in deltas), sum(d == 0 for d in deltas), sum(d < 0 for d in deltas)])
    report["diagnostic_note"] = "Direction errors counted only for observed attempts on statements with a known certificate somewhere in the logged action table. Unresolved truth is excluded. Abandoned-solvable means a certificate exists in the fixed table. Diagnostic labels never enter policy."
    (ROOT / f"docs/{OUT.name}_results.json").write_text(json.dumps(report, indent=2) + "\n")
    for s in report["summaries"]:
        if s["cohort"] == "reused_validation":
            print(s["unit"], s["budget"], s["policy"], s["mean_certified"],
                  "time", round(s["mean_policy_s"], 4), "fallback", round(s["fallback_fraction"], 3),
                  "wrong", s["mean_wrong_direction_calls"], "abandon", s["mean_solvable_abandoned"],
                  "sims", round(s["mean_simulations"], 1), "admitted", round(s["mean_admitted_actions"], 1),
                  "paired", s["wins_ties_losses_vs_current"])
    print("episodes", len(episodes), "max_overrun_s", max(e["budget_overrun_s"] for e in episodes))


if __name__ == "__main__":
    main()
