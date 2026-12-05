"""Independent post-run labels, worker coverage, and within-premise route timings."""
import argparse
import hashlib
import random
from statistics import median
from calibrate import CONFIG
from split import HERE, read
from common import Panel, session, dump, sid
from audit import read_labels, URL
from panel import catalogue
from worker import strong
from workers import name, prelude
from posthoc import measure

def audit(closure):
    selected=read(HERE/"confirm/selected.json")
    assert len(list((HERE/"runs").glob("p*.json")))==64
    assert len(list((HERE/"confirm").glob("p*.json")))==16*len(selected)
    out=HERE/"audit"
    out.mkdir(exist_ok=True)
    laws=catalogue()
    panels=[Panel(p,laws) for p in CONFIG["panels"][4:]]
    edges={e for p in panels for e in p.edges.values()}
    with open(closure,"rb") as f:
        digest=hashlib.file_digest(f,"sha256").hexdigest()
    path=out/"published.json"
    if not path.exists():
        yes,n=read_labels(closure,edges)
        dump(path,dict(url=URL,sha256=digest,rows=n,labels={sid(e):e in yes for e in sorted(edges)}))
    official=read(path)
    assert official["sha256"]==digest
    labels=official["labels"]
    witnesses=["import Lean","example : (false : Bool) ≠ true := by decide"]
    for p in CONFIG["panels"]:
        s,=p["sources"]
        witnesses.extend([f"namespace Witness{s}",prelude(laws,{s}),
            f"theorem witness : L{s} Bool m{p['witness_mask']} := by unfold L{s}; decide",
            "#print axioms witness",f"end Witness{s}"])
    (HERE/"witnesses.lean").write_text("\n".join(witnesses)+"\n")
    lean=session()
    try:
        for panel in panels:
            n=panel.p["panel"]
            path=out/f"p{n}.json"
            lean.begin(panel.prelude)
            base=lean.env
            if not path.exists():
                facts={}
                for a in panel.actions:
                    k=a.statement_id
                    edge=panel.edges[k]
                    lean.env=base
                    proof=strong(laws,edge,a.direction)
                    if proof:
                        assert labels[k]==(a.direction=="prove")
                        lean.check(proof,[name(edge,a.direction)])
                        facts[k]=a.direction
                routes={t:[h for l,r,h in paths if facts.get(l)==facts.get(r)=="prove"]
                        for t,paths in panel.legs.items()}
                valid={t:[h for l,r,h in paths if labels[l] and labels[r]] for t,paths in panel.legs.items()}
                dump(path,dict(facts=facts,routes=routes,valid=valid))
            record=read(path)
            # Time the exact multi-target sets delivered by an early online POMCP option.
            cases=set()
            for folder in ("runs","confirm"):
                for f in (HERE/folder).glob(f"p{n}_*_pomcp_option.json"):
                    for decision in read(f)["decisions"][:2]:
                        if decision["kind"]=="option" and decision["targets_before"]<=1 and len(decision["derived"])>=2:
                            cases.add((int(decision["action"].split("_")[1]),tuple(sorted(decision["derived"]))))
            source,=panel.p["sources"]
            for rep in range(6):
                order=sorted(cases)
                random.Random(82723+n*7+rep).shuffle(order)
                for hub,targets in order:
                    route=out/f'p{n}_h{hub}_{"-".join(k.split("_")[1] for k in targets)}.json'
                    data=read(route) if route.exists() else dict(panel=n,hub=hub,targets=targets,pairs=[])
                    if len(data["pairs"])>rep:
                        continue
                    assert all(hub in record["routes"][t] for t in targets)
                    direct=[(panel.edges[t],"prove",[]) for t in targets]
                    via=[((source,hub),"prove",[])]+[((hub,panel.edges[t][1]),"prove",[(panel.edges[t],hub)]) for t in targets]
                    pair={}
                    for arm in (("direct","via") if (n+hub+rep)%2 else ("via","direct")):
                        result=measure(lean,base,panel,laws,strong,direct if arm=="direct" else via)
                        assert all(a["ok"]==(record["facts"].get(a["edge"])=="prove") for a in result["actions"])
                        pair[arm]=result
                    data["pairs"].append(pair)
                    dump(route,data)
            print("Audited panel",n,"with",len(cases),"early routes",flush=True)
    finally:
        lean.close()

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("closure")
    audit(p.parse_args().closure)
