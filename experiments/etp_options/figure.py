"""Primary paired end-to-end times by premise and whether an early option paid out."""
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

root=Path(__file__).resolve().parent
data=json.loads((root/"summary.json").read_text())
labels={r["panel"]:r["source"] for r in data["by_panel"]}
fig,axes=plt.subplots(1,2,figsize=(10.8,4.8),sharey=True,sharex=True)
for ax,(base,title) in zip(axes,[("greedy_option","Compared with greedy with the same option"),
                                ("pomcp_atomic","Compared with individual-action POMCP")]):
    pairs=data["primary"]["comparisons"][base]["pairs"]
    for p in pairs:
        color="#11766b" if p["early_tree"] else "#69727e"
        marker="o" if p["ours"]==p["baseline"] else "^" if p["ours"]>p["baseline"] else "v"
        y=p["panel"]+(-.13 if p["rep"]==0 else .13)
        ax.scatter(p["return_diff"],y,s=48,marker=marker,facecolor=color if p["baseline"] else "white",edgecolor=color)
    ax.axvline(0,color="#222",lw=1)
    ax.set_title(title,fontsize=11)
    ax.grid(axis="y",alpha=.18)
    ax.spines[["top","right"]].set_visible(False)
axes[0].set(yticks=list(labels),yticklabels=list(labels.values()),ylabel="ETP premise")
axes[0].invert_yaxis()
fig.supxlabel("Option POMCP return time minus comparator (seconds)",y=.16,fontsize=11)
handles=[Line2D([],[],ls="",marker="o",color="#11766b",label="Early tree-selected option proved ≥2 targets"),
         Line2D([],[],ls="",marker="o",color="#69727e",label="Other run"),
         Line2D([],[],ls="",marker="o",markerfacecolor="white",color="#69727e",label="Comparator certified zero")]
if any(p["ours"]!=p["baseline"] for b in ("greedy_option","pomcp_atomic") for p in data["primary"]["comparisons"][b]["pairs"]):
    handles.extend([Line2D([],[],ls="",marker=m,color="#69727e",label=l) for m,l in [("^","Higher yield"),("v","Lower yield")]])
fig.legend(handles=handles,loc="lower center",ncol=3,frameon=False,fontsize=9)
fig.tight_layout(rect=(0,.19,1,1))
fig.savefig(root/"paired_times.png",dpi=170)
