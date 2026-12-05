"""Plot the empirical live certificate counts; no interpolation between finishes."""
from pathlib import Path
import json
import matplotlib.pyplot as plt

HERE=Path(__file__).resolve().parent
fig,ax=plt.subplots(figsize=(7.8,4.4))
labels={"greedy":("Greedy","#196359","-"),"midpoint":("Midpoint POMCP","#a24a21","-"),
        "graph_pomcp":("POMCP with target-only reward and reuse","#494880","--")}
for method,(label,color,style) in labels.items():
    rows=[json.loads(f.read_text()) for f in (HERE/'runs').glob(f'p*_r*_{method}.json')]
    assert len(rows)==16
    times=[]
    for r in rows:
        for s in r['trace']:
            if s.get('credit') and s['status']=='certified':
                times.extend([s['elapsed_s']]*(int(not s['auxiliary'])+len(s['derived'])))
    times.sort()
    ax.step([0,*times,8],[0,*[j/len(rows) for j in range(1,len(times)+1)],len(times)/len(rows)],
            where='post',color=color,ls=style,lw=2.2,label=label)
ax.set(xlim=(0,8),ylim=(0,6),xlabel="Elapsed time after shared Lean setup (seconds)",
       ylabel="Mean targets certified per panel",title="Held-out Equational Theories implications")
ax.spines[['top','right']].set_visible(False)
ax.grid(axis='y',alpha=.16)
ax.legend(frameon=False,loc='lower right')
fig.text(.12,.02,'Eight panels of six targets, each run twice per policy. Planning and verification are timed.',fontsize=9)
fig.tight_layout(rect=[0,.05,1,1])
fig.savefig(HERE/'certificates_vs_time.png',dpi=180)
