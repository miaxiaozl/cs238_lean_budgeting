"""Plot recorded online target completions and independent route costs."""
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

root = Path(__file__).resolve().parent
data = json.loads((root/"summary.json").read_text())
fig, (live, costs) = plt.subplots(1, 2, figsize=(10.4, 4.0), layout="constrained")
for method, label, color, style in (
    ("greedy", "Greedy", "#136b63", "-"),
    ("midpoint", "Midpoint POMCP", "#ab532d", "-"),
    ("graph_pomcp", "POMCP with reuse reward", "#61578d", "--"),
):
    rows = [r for r in data["live_episodes"] if r["method"]==method]
    ts = sorted(t for r in rows for t in r["times"].values())
    ys = [i/len(rows) for i in range(1,len(ts)+1)]
    live.step([0,*ts,15], [0,*ys,len(ts)/len(rows)], where="post", lw=2, color=color, ls=style, label=label)
live.set(title="Live performance", xlabel="Seconds, including Lean startup", ylabel="Mean targets certified per group", xlim=(0,15))
live.legend(frameon=False, fontsize=9)
cases = [c for c in data["route_costs"] if c["comparable_maximal"] and c["all_direct"]]
if cases:
    extent = max(max(c["direct_s"], c["via_s"]) for c in cases)*1.1
    costs.plot([0,extent],[0,extent], color="#7a7a7a", ls=":", label="Same time")
    for shared, marker, color, label in (
        (True,"D","#a5582c","Multiple targets"),
        (False,"o","#28676d","Single target"),
    ):
        points = [c for c in cases if (len(c["targets"])>1)==shared]
        if points:
            costs.scatter([c["direct_s"] for c in points], [c["via_s"] for c in points],
                          c=color, marker=marker, label=label, alpha=.8)
    costs.set(xlim=(0,extent), ylim=(0,extent), aspect="equal")
    costs.legend(frameon=False, fontsize=8)
else:
    costs.text(.5,.5,"No comparable routes", ha="center", va="center", transform=costs.transAxes)
costs.set(title="Cost once the lemma is known", xlabel="Direct proof time (seconds)", ylabel="Time through a lemma (seconds)")
for ax in (costs,live):
    ax.spines[["top","right"]].set_visible(False)
    ax.grid(axis="y",alpha=.15)
fig.savefig(root/"results.png", dpi=165)
