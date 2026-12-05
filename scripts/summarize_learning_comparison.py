"""Generate readable full-result tables and audit the completed experiment."""
import hashlib
import json

from planner_revision import ROOT

OUT = ROOT / "results/learning_comparison"
LABELS = {"uniform": "Uniform", "tool_frozen": "Tool-rate frozen greedy",
          "tool_online_greedy": "Tool-rate online greedy", "tool_thompson": "Tool-rate Thompson",
          "statement_frozen": "Statement-model frozen", "statement_online": "Statement-model updating",
          "pomcp": "POMCP"}


def main():
    report = json.loads((OUT / "summary.json").read_text())
    episodes = [json.loads(l) for l in (OUT / "episodes.jsonl").read_text().splitlines()]
    assert len(episodes) == 840
    keys = [(e["cohort"], e["regime"], e["policy"], e["unit"], e["budget"], e["seed"]) for e in episodes]
    assert len(set(keys)) == 840
    for path, digest in report["manifest"]["source_and_data_sha256"].items():
        assert hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest, path
    starts = {(s["regime"], s["seed"]): s for s in report["manifest"]["starting_information"]}
    for e in episodes:
        assert e["initial_model_signature"] == starts[e["regime"], e["seed"]]["model_signature"]
        if e["regime"] == "none":
            assert starts[e["regime"], e["seed"]]["training_attempts"] == 0
        if e["policy"] in ("tool_online_greedy", "tool_thompson"):
            assert e["online_rate_updates"] == e["attempts_observed"]
    lines = ["# Full offline/online comparison tables", "", "Mean certificates across five paired seeds. Both cohorts are reused; ceilings are 7 and 11.", ""]
    for cohort in ("reused_validation", "development"):
        lines += [f"## {cohort}", ""]
        for unit, budget in report["manifest"]["budgets"]:
            lines += [f"### {budget} {unit}", "", "| Method | No offline data | 8 training statements | 32 training statements |", "|---|---:|---:|---:|"]
            for method, label in LABELS.items():
                rows = [next(s for s in report["summaries"] if (s["cohort"], s["unit"], s["budget"], s["policy"], s["regime"]) == (cohort, unit, budget, method, regime)) for regime in ("none", "small", "all")]
                lines.append(f"| {label} | " + " | ".join(f"{s['mean_certified']:.1f}" for s in rows) + " |")
            lines.append("")
    lines += ["## Matched effects on reused validation", "", "Positive differences favor the updating/planning policy. Wins/ties/losses are paired by seed, not significance tests.", "", "| Budget | Offline data | Policy vs control | Mean difference | Wins / ties / losses |", "|---|---|---|---:|---|"]
    for c in report["paired_comparisons"]:
        if c["cohort"] == "reused_validation":
            lines.append(f"| {c['budget']} {c['unit']} | {c['regime']} | {LABELS[c['policy']]} vs {LABELS[c['control']]} | {c['mean_delta']:+.1f} | " + " / ".join(map(str, c["wins_ties_losses"])) + " |")
    lines += ["", "## Five-second policy time on reused validation", "", "Mean seconds spent choosing actions and updating estimates; these seconds are included in the budget.", "", "| Method | None | Small | All |", "|---|---:|---:|---:|"]
    for method, label in LABELS.items():
        rows = [next(s for s in report["summaries"] if (s["cohort"], s["unit"], s["budget"], s["policy"], s["regime"]) == ("reused_validation", "seconds", 5, method, regime)) for regime in ("none", "small", "all")]
        lines.append(f"| {label} | " + " | ".join(f"{s['mean_policy_s']:.4f}" for s in rows) + " |")
    (ROOT / "docs/learning_comparison_tables.md").write_text("\n".join(lines) + "\n")
    audit = {"unique_episodes": len(keys), "timed_episodes": sum(e["unit"] == "seconds" for e in episodes),
             "max_overrun_s": max(e["budget_overrun_s"] for e in episodes),
             "same_initial_model_per_regime_seed": True, "all_online_updates_charged": True,
             "source_and_data_hashes_match": True}
    report["audit"] = audit
    (ROOT / "docs/learning_comparison_results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(audit))
    for s in report["summaries"]:
        if s["cohort"] == "reused_validation" and s["unit"] == "seconds":
            print(s["budget"], s["regime"], s["policy"], s["mean_certified"], round(s["mean_policy_s"], 4))


if __name__ == "__main__":
    main()
