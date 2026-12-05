"""Timing-only follow-up on every eligible multi-target batch, in balanced order."""
import json
import random
from statistics import median

from design import HERE
from bench import CONFIG, WORKERS
from common import Panel, dump, session
from panel import catalogue
from posthoc import measure


def main():
    laws=catalogue()
    cases=[]
    for f in sorted((HERE/"audit").glob("p*_batch_*.json")):
        d=json.loads(f.read_text())
        pid=int(f.stem.split("_")[0][1:])
        targets=[tuple(map(int,t.split("_"))) for t in d["targets"]]
        hub=d["hub"]
        left=sorted({a for a,b in targets})
        right=sorted({b for a,b in targets})
        cases.append((f.stem,pid,dict(direct=[(t,"prove",[]) for t in targets],
            through=[((a,hub),"prove",[]) for a in left]+[((hub,b),"prove",[(t,hub) for t in targets if t[1]==b]) for b in right])))
    out=HERE/"batch_confirmation"
    out.mkdir(exist_ok=True)
    lean=session()
    try:
        base={}
        panels={}
        for _,i,_ in cases:
            if i not in base:
                panels[i]=Panel(CONFIG["panels"][i],laws)
                lean.begin(panels[i].prelude)
                base[i]=lean.env
        for rep in range(10):
            order=list(cases)
            random.Random(9217+rep).shuffle(order)
            for key,i,schedules in order:
                path=out/(key+".json")
                rows=json.loads(path.read_text()) if path.exists() else []
                if any(r["rep"]==rep for r in rows):
                    continue
                pair={}
                parity=(sum(map(ord,key))+rep)%2
                for method in (("direct","through") if parity==0 else ("through","direct")):
                    row=measure(lean,base[i],panels[i],laws,WORKERS["strong"],schedules[method])
                    assert all(a["ok"] for a in row["actions"])
                    pair[method]=row["total_s"]
                rows.append(dict(rep=rep,**pair))
                dump(path,rows)
    finally:
        lean.close()
    summary={}
    for key,_,_ in cases:
        rows=json.loads((out/(key+".json")).read_text())
        assert len(rows)==10 and {r["rep"] for r in rows}==set(range(10))
        summary[key]=dict(direct=median(r["direct"] for r in rows),through=median(r["through"] for r in rows),
                          wins=sum(r["through"]<r["direct"] for r in rows),
                          median_paired_saving=median(r["direct"]-r["through"] for r in rows))
    dump(HERE/"batch_confirmation.json",summary)
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    main()
