"""Produce review artifacts from a completed fixed-model diagnostic sweep."""
import argparse
import json
import os
import shutil
from collections import Counter
from pathlib import Path

from lean_budgeting.allocation import Action
if __package__:
    from .pomcp_diagnostics import load_inputs
else:
    from pomcp_diagnostics import load_inputs

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input-dir", type=Path, default=ROOT / "results/pomcp_diagnostics")
    args = parser.parse_args()
    folder = args.input_dir.resolve()
    summary = json.loads((folder / "summary.json").read_text())
    jobs = [json.loads(p.read_text()) for p in (folder / "jobs").glob("*.json")]
    statements, table, _, model, _ = load_inputs()
    predictions = []
    for statement in statements:
        belief = model.prior(statement)
        for action, observed in table.items():
            if action.statement_id != statement.id:
                continue
            predictions.append({"statement_id": statement.id, "proposition": statement.proposition,
                                "tactic": action.tactic, "direction": action.direction,
                                "predicted_success": model.success_probability(statement, belief, action),
                                "predicted_cost_s": model.mean_cost(statement, action),
                                "actual_status": observed.status, "actual_cost_s": observed.cost_s})
    (folder / "prediction_audit.json").write_text(json.dumps(predictions, indent=2, ensure_ascii=False))
    audits = []
    for simulations in (256, 1024, 4096):
        rows = [j for j in jobs if j["simulations"] == simulations and j["unit"] == "attempts"]
        missed, gained, deficit, reasons = 0, 0, 0, Counter()
        skipped_greedy_wins = solvable_abandoned = 0
        paired = []
        for row in rows:
            comparison = row["baseline_comparisons"]["frozen_cost"]
            lost = comparison["missed_vs_baseline"]
            missed += len(lost)
            gained += len(comparison["gained_vs_baseline"])
            deficit += comparison["net_certification_deficit"]
            reasons.update(x["reason"] for x in lost)
            for d in row["decisions"]:
                selected = d["selected"]
                greedy = d["belief_greedy_same_history"]
                if selected.get("offline_actual_status") != "certified" and greedy.get("offline_actual_status") == "certified":
                    skipped_greedy_wins += 1
                if d.get("offline_remaining_certifying_actions"):
                    solvable_abandoned += 1
            paired.append({"seed": row["seed"], "certified": row["episode"]["certified"],
                           "net_deficit_vs_frozen": comparison["net_certification_deficit"],
                           "missed_targets": [{"id": m["statement_id"], "reason": m["reason"]} for m in lost],
                           "gained_targets": comparison["gained_vs_baseline"]})
        audits.append({"simulations": simulations, "missed_target_events_vs_frozen": missed,
                       "gained_target_events_vs_frozen": gained, "net_deficit_vs_frozen": deficit,
                       "miss_reasons": dict(reasons), "skipped_immediate_greedy_certificates": skipped_greedy_wins,
                       "abandonments_with_a_remaining_logged_certificate": solvable_abandoned,
                       "paired": sorted(paired, key=lambda r: r["seed"])})
    summary["losing_decision_audit"] = audits
    summary["modular_arithmetic_predictions"] = [p for p in predictions if p["statement_id"] == "pomdp_test_06" and p["direction"] == "prove"]
    (folder / "review_summary.json").write_text(json.dumps(summary, indent=2))
    shutil.copyfile(folder / "review_summary.json", ROOT / "docs/pomcp_diagnostics_results.json")

    cache = ROOT / ".tools/matplotlib"
    cache.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("MPLCONFIGDIR", str(cache))
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    values = sorted((s for s in summary["summary"] if s["unit"] == "attempts"), key=lambda r: r["simulations"])
    x = [r["simulations"] for r in values]
    fig, axes = plt.subplots(1, 2, figsize=(10, 4), constrained_layout=True)
    axes[0].errorbar(x, [r["mean_certified"] for r in values], yerr=[r["std_certified"] for r in values],
                     marker="o", capsize=4, label="POMCP")
    baseline8 = [r for r in summary["baselines"] if r["unit"] == "attempts" and r["budget"] == 8]
    for i, row in enumerate(baseline8):
        axes[0].axhline(row["mean_certified"], ls="--" if i == 0 else ":", color="#555555",
                        label="Frozen cost-aware" if row["policy"] == "frozen_cost" else "Belief greedy")
    axes[0].set(ylim=(0, 8), ylabel="Statements certified out of 8", title="Same budget: 8 tool calls")
    axes[0].legend(fontsize=8)
    axes[1].plot(x, [r["mean_planning_wall_s"] for r in values], marker="o", label="Planning wall time")
    axes[1].plot(x, [r["mean_planning_cpu_s"] for r in values], marker="s", ls="--", label="Planning CPU time")
    axes[1].set(ylabel="Seconds per episode", title="Time spent choosing those calls")
    axes[1].legend(fontsize=8)
    for ax in axes:
        ax.set_xscale("log", base=2)
        ax.set_xticks(x, [f"{n:,}" for n in x])
        ax.set_xlabel("Simulations per decision")
        ax.grid(alpha=.2)
    fig.suptitle("Fixed-model POMCP diagnostic: five paired seeds\nSame data, priors, horizon and rollout; no new Lean/API calls")
    fig.savefig(folder / "search_effort.png", dpi=180)
    plt.close(fig)
    fig, axes = plt.subplots(1, 2, figsize=(10, 4), constrained_layout=True, sharey=True)
    for ax, budget in zip(axes, (5, 15)):
        rows = sorted((r for r in summary["summary"] if r["unit"] == "seconds" and r["budget"] == budget), key=lambda r: r["simulations"])
        ax.bar(range(3), [r["mean_certified"] for r in rows], color=["#377eb8", "#4daf4a", "#e41a1c"])
        baseline = next(r for r in summary["baselines"] if r["unit"] == "seconds" and
                        r["budget"] == budget and r["policy"] == "frozen_cost")
        ax.axhline(baseline["mean_certified"], ls="--", color="#555555", label="Frozen cost-aware")
        ax.set_xticks(range(3), [f"{r['simulations']:,}" for r in rows])
        ax.set(xlabel="Simulations per decision", title=f"Nominal {budget}-second budget", ylim=(0, 8))
        ax.grid(axis="y", alpha=.2)
    axes[0].set_ylabel("Statements certified out of 8")
    axes[1].legend(fontsize=8)
    fig.suptitle("Checking + planning allowance\nFixed-size searches can overrun: actual overruns are reported separately")
    fig.savefig(folder / "nominal_time_budgets.png", dpi=180)
    plt.close(fig)
    print(json.dumps({"summary": summary["summary"], "losses": audits}, indent=2))


if __name__ == "__main__":
    main()
