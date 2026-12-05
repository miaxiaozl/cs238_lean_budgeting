"""Export paper-ready results from the verified summary."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent


def main():
    s = json.loads((HERE / "summary.json").read_text())
    methods = ["greedy_scored_option", "pomcp_scored_option"]
    g, p = [s["totals"][m] for m in methods]
    diffs = s["paired_differences"]
    fmt = lambda k: "{mean:+.2f} [{lower:+.2f}, {upper:+.2f}]".format(**diffs[k])
    table = [
        r"\begin{table}[t]", r"\centering", r"\small", r"\begin{tabular}{lrrl}", r"\hline",
        r"Outcome & Greedy & POMCP & Paired difference [95\% CI] \\", r"\hline",
        fr"Total return time (s) & {g['seconds']:.1f} & {p['seconds']:.1f} & \\",
        fr"Time per batch (s) & {g['seconds']/120:.2f} & {p['seconds']/120:.2f} & {fmt('seconds')} \\",
        fr"Verified targets (of 960) & {g['targets']} & {p['targets']} & \\",
        fr"Coverage (\%) & {g['targets']/9.6:.2f} & {p['targets']/9.6:.2f} & {fmt('coverage_percentage_points')} pp \\",
        r"\hline", r"\end{tabular}",
        r"\caption{Frozen policies on 40 uniformly sampled fresh ETP premises, eight targets per premise, and three paired seeds. Differences are POMCP minus greedy. Intervals resample whole premises. Verified targets count each seed separately.}",
        r"\label{tab:etp-final}", r"\end{table}"]
    (HERE / "results_table.tex").write_text("\n".join(table) + "\n")

    fig, axes = plt.subplots(2, 1, figsize=(7.4, 4.0), layout="constrained")
    for ax, key, scale, xlabel in zip(axes, ["seconds", "targets"], [1, 100/8],
                                      ["Return time difference (seconds per eight-target batch)",
                                       "Verified target coverage difference (percentage points)"]):
        x = np.array([row[key]*scale for row in s["by_premise"]])
        effect = diffs[key]
        point, lo, hi = [scale*effect[k] for k in ("mean","lower","upper")]
        # Distinct heights keep identical or near-identical observations visible.
        y = np.random.default_rng(21).permutation(np.linspace(.48,.92,len(x)))
        ax.axvline(0, color="#8c8c8c", linestyle="--", linewidth=.9)
        ax.scatter(x, y, s=17, color="#34718a", alpha=.75, linewidths=0)
        ax.plot([lo, hi], [.15, .15], color="#922c32", lw=2.4, solid_capstyle="round")
        ax.scatter([point], [.15], marker="D", s=36, color="#922c32", zorder=3)
        ax.set(xlabel=xlabel, yticks=[.15,.7], yticklabels=["Mean and 95% CI","40 premises"], ylim=(-.08,1.1))
        if np.all(x == 0):
            ax.set_xlim(-1, 1)
        ax.spines[["top","right","left"]].set_visible(False)
        ax.tick_params(axis="y", length=0, labelsize=9)
        ax.tick_params(axis="x", labelsize=9)
    fig.suptitle("POMCP minus greedy on the same ETP batches", fontsize=14)
    fig.savefig(HERE / "paired_outcomes.png", dpi=240)
    plt.close(fig)


if __name__ == "__main__":
    main()
