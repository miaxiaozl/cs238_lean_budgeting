"""Plot live held-out yields alongside paired measured costs of using a lemma."""
import json
from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FormatStrFormatter, NullLocator

ROOT=Path(__file__).resolve().parent
summary=json.loads((ROOT/"summary.json").read_text())
fig,(ax,route)=plt.subplots(1,2,figsize=(10.7,4.4),gridspec_kw={"width_ratios":[1.3,1]})
for method,label,color,style in (("greedy","Greedy","#12655b","-"),("midpoint","Midpoint POMCP","#ac4f25","-"),
                                 ("graph_pomcp","POMCP with reuse reward","#5b5389","--")):
    times=[]
    runs=list((ROOT/"runs").glob(f"p*_r*_strong_{method}.json"))
    assert len(runs)==16
    for f in runs:
        for s in json.loads(f.read_text())["trace"]:
            if s.get("credit") and s["status"]=="certified":
                times.extend([s["elapsed_s"]]*(int(not s["auxiliary"])+len(s["derived"])))
    times.sort()
    ax.step([0,*times,8],[0,*[i/16 for i in range(1,len(times)+1)],len(times)/16],
            where="post",lw=2,color=color,ls=style,label=label)
ax.set(xlim=(0,8),ylim=(0,6.15),xlabel="Seconds after common Lean setup",ylabel="Mean verified targets per six-target panel",
       title="Stronger worker on fresh ETP laws")
ax.legend(frameon=False,fontsize=9,loc="lower right")
values=[]
for kind,marker,label,color in (("single","o","One target","#236b70"),("batch","D","Shared legs across targets","#ad5a23")):
    data=list(summary["routes"][kind]["cases"].values())
    if data:
        x=[p["direct"] for p in data]; y=[p["through"] for p in data]
        values+=x+y
        route.scatter(x,y,marker=marker,label=label,color=color,alpha=.75,s=28)
if values:
    lo=min(values)*.75;hi=max(values)*1.35
    route.plot([lo,hi],[lo,hi],ls=":",color="#666")
    route.set(xscale="log",yscale="log",xlim=(lo,hi),ylim=(lo,hi))
    for axis in (route.xaxis, route.yaxis):
        axis.set_major_locator(FixedLocator([0.03, 0.06, 0.10, 0.20, 0.40, 0.70]))
        axis.set_major_formatter(FormatStrFormatter("%.2f"))
        axis.set_minor_locator(NullLocator())
    route.legend(frameon=False,fontsize=8,loc="upper left")
route.set(xlabel="Direct proof time (seconds)",ylabel="Time through a lemma (seconds)",title="Initial route timings (three repeats)")
for a in (ax,route):
    a.spines[["top","right"]].set_visible(False)
    a.grid(axis="y",alpha=.15)
fig.tight_layout()
fig.savefig(ROOT/"heldout_results.png",dpi=180)
