"""Show total time across six seeds and the paired differences within each premise."""
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

root=Path(__file__).resolve().parent
s=json.loads((root/"summary.json").read_text())
fig,(times,delta)=plt.subplots(1,2,figsize=(11.2,4.5),layout="constrained",gridspec_kw={"width_ratios":[1,1.25]})
for i,b in enumerate(s["by_seed"]):
    g=b["methods"]["greedy_scored_option"]["seconds"]
    p=b["methods"]["pomcp_scored_option"]["seconds"]
    times.plot([g,p],[i,i],color="#bcc4c9",zorder=1)
    times.scatter(g,i,marker="o",color="#176e64",s=45,label="Greedy" if i==0 else None,zorder=2)
    times.scatter(p,i,marker="D",color="#925035",s=38,label="POMCP" if i==0 else None,zorder=2)
times.set(yticks=range(6),yticklabels=[str(b["seed"]) for b in s["by_seed"]],ylabel="Paired seed",
          xlabel="Total seconds for all ten premises",title="Same trained scorer, end-to-end time")
times.legend(frameon=False,fontsize=9);times.invert_yaxis()
premises=sorted(map(int,s["oracles"]))
offset=[-.25,-.15,-.05,.05,.15,.25]
for q in s["primary"]["pairs"]:
    n=q["panel"];color="#13756a" if q["early_saving"] else "#7c8390"
    marker="o" if q["identical"] else "^" if q["P"]>q["G"] else "v"
    delta.scatter(q["cold_diff"],premises.index(n)+offset[q["rep"]],s=22,marker=marker,
                  facecolor=color if q["G"] else "white",edgecolor=color,alpha=.9)
delta.axvline(0,lw=1,color="#333")
delta.set(yticks=range(len(premises)),yticklabels=[s["oracles"][str(n)]["source"] for n in premises],
          title="Six paired runs per premise",xlabel="POMCP minus greedy (seconds)",ylabel="ETP premise")
delta.invert_yaxis()
legend=[Line2D([],[],linestyle="",marker="o",color=c,markerfacecolor=face,label=label)
        for c,face,label in [("#13756a","#13756a","Early time-saving lemma"),
                             ("#7c8390","#7c8390","Other run"),("#7c8390","white","Greedy yielded zero")]]
if any(q["P"]<q["G"] for q in s["primary"]["pairs"]):
    legend.append(Line2D([],[],linestyle="",marker="v",color="#7c8390",label="POMCP yielded fewer"))
delta.legend(handles=legend,loc="upper center",bbox_to_anchor=(.5,-.17),ncol=2,fontsize=7,frameon=False)
for panel in (times,delta):
    panel.spines[["top","right"]].set_visible(False)
    panel.grid(axis="y",alpha=.10)
fig.savefig(root/"heldout_timing.png",dpi=170)
