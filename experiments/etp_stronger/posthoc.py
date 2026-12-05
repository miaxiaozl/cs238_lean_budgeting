"""Published-answer audit and paired clean-environment timing of every viable route."""
import argparse
import hashlib
import json
import random
from time import perf_counter

from design import HERE
from bench import CONFIG, WORKERS
from common import Panel, dump, session, sid
from audit import read_labels, URL
from panel import catalogue
from workers import composition, name


def measure(lean,base,panel,laws,worker,requests):
    """Use exactly the same verifier request bundling as the live evaluator."""
    lean.env=base
    result=[]
    start=perf_counter()
    for edge,dir,consequences in requests:
        t0=perf_counter()
        proof=worker(laws,edge,dir)
        generated=perf_counter()
        if proof:
            names=[name(edge,dir)]
            parts=[proof]
            for target,hub in consequences:
                parts.append(composition(target,hub))
                names.append(name(target,"prove"))
            lean.check("\n".join(parts),names)
        elif consequences:
            raise ValueError("A formerly verified route did not reproduce.")
        finish=perf_counter()
        result.append(dict(edge=sid(edge),direction=dir,ok=bool(proof),search_s=generated-t0,
                           check_s=finish-generated,derived=[sid(t) for t,h in consequences]))
    return dict(total_s=perf_counter()-start,actions=result)


def timings(lean,base,panel,laws,targets,hub,key):
    direct=[(t,"prove",[]) for t in targets]
    left=sorted({a for a,b in targets})
    right=sorted({b for a,b in targets})
    through=[((a,hub),"prove",[]) for a in left]
    through.extend(((hub,b),"prove",[(t,hub) for t in targets if t[1]==b]) for b in right)
    rows=[]
    salt=sum((i+1)*ord(c) for i,c in enumerate(key))
    for rep in range(3):
        order=["direct","through"]
        if (rep+salt)%2:
            order.reverse()
        for method in order:
            row=measure(lean,base,panel,laws,WORKERS["strong"],direct if method=="direct" else through)
            if method=="through":
                assert all(r["ok"] for r in row["actions"])
            row.update(repeat=rep,method=method)
            rows.append(row)
    return dict(targets=[sid(t) for t in targets],hub=hub,rows=rows)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("closure")
    opts=cli.parse_args()
    assert len(list((HERE/"runs").glob("p*_r*_*.json")))==96
    out=HERE/"audit"
    out.mkdir(exist_ok=True)
    laws=catalogue()
    panels=[Panel(p,laws) for p in CONFIG["panels"] if p["split"]=="test"]
    edges={e for p in panels for e in p.edges.values()}
    yes,n=read_labels(opts.closure,edges)
    with open(opts.closure,"rb") as f:
        sha=hashlib.file_digest(f,"sha256").hexdigest()
    dump(out/"published.json",dict(source=URL,sha256=sha,n_entries=n,labels={sid(e):e in yes for e in sorted(edges)}))
    lean=session()
    try:
        for panel in panels:
            pid=panel.p["panel"]
            lean.begin(panel.prelude)
            base=lean.env
            refs={}
            for w,worker in WORKERS.items():
                dst=out/f"p{pid}_{w}.json"
                if dst.exists():
                    refs[w]=json.loads(dst.read_text())
                    continue
                actions=list(panel.actions)
                random.Random(711+pid).shuffle(actions)
                measured={}
                facts={}
                for a in actions:
                    edge=panel.edges[a.statement_id]
                    row=measure(lean,base,panel,laws,worker,[(edge,a.direction,[])])
                    measured[f"{a.statement_id}:{a.direction}"]=row
                    if row["actions"][0]["ok"]:
                        assert (edge in yes)==(a.direction=="prove")
                        facts[a.statement_id]=a.direction
                paths={t:[m for l,r,m in legs if facts.get(l)==facts.get(r)=="prove"] for t,legs in panel.legs.items()}
                refs[w]=dict(facts=facts,paths={t:h for t,h in paths.items() if h},measured=measured)
                dump(dst,refs[w])
            assert refs["original"]["facts"].items()<=refs["strong"]["facts"].items()
            routes=refs["strong"]["paths"]
            tasks=[]
            for t,hubs in routes.items():
                for hub in hubs:
                    tasks.append((f"p{pid}_single_{t}_{hub}",[panel.edges[t]],hub))
            for hub in panel.p["hubs"]:
                targets=[panel.edges[t] for t,h in routes.items() if hub in h and t in refs["strong"]["facts"]]
                if len(targets)>1:
                    tasks.append((f"p{pid}_batch_{hub}",targets,hub))
            random.Random(pid+744).shuffle(tasks)
            for key,targets,hub in tasks:
                dst=out/(key+".json")
                if not dst.exists():
                    dump(dst,timings(lean,base,panel,laws,targets,hub,key))
            print("audited",pid,len(routes),"targets via strong-worker routes",flush=True)
    finally:
        lean.close()


if __name__=="__main__":
    main()
