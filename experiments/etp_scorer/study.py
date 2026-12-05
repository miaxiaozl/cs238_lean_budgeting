"""Freeze disjoint ETP endpoints and measure the worker on development only."""
import argparse
import hashlib
import random
import sys
from dataclasses import asdict
from pathlib import Path
from time import perf_counter

HERE=Path(__file__).resolve().parent
OPTIONS=HERE.parent/"etp_options"
sys.path.insert(0,str(OPTIONS))
from split import OLD, SHARED, STRONG, Index, read
from common import Panel, ROOT, dump, hashes, session, sid
from worker import strong
from workers import name, composition
from audit import read_labels, URL

NDEV, NTEST, NREP=24,10,6
SEED=2381209
SCORED=("greedy_scored_option","pomcp_scored_option")
PLAIN=("greedy_plain_option","pomcp_plain_option")

def design():
    idx=Index()
    old={i for f in (OLD,STRONG,SHARED,OPTIONS) for p in read(f/"design.json")["panels"]
         for i in p["sources"]+p["destinations"]+p["hubs"]}
    pool=[i for i in sorted(idx.laws) if i not in old and idx.models[i] and idx.size[i]>=2]
    random.Random(SEED).shuffle(pool)
    used=set()
    panels=[]
    for n in range(NDEV+NTEST):
        for s in pool:
            if s in used or idx.size[s]<3:
                continue
            eligible=[t for t in pool if t!=s and t not in used and idx.compatible(s,t)]
            if len(eligible)>=8:
                break
        else:
            raise ValueError("Cannot draw more disjoint endpoints")
        close=sorted(eligible,key=lambda t:-len(idx.near[s]&idx.near[t]))[:4]
        ts=close+[t for t in eligible if t not in close][:4]
        used.update([s,*ts])
        panels.append(dict(panel=n,split="dev" if n<NDEV else "test",sources=[s],destinations=ts,
                       witness_mask=next(k for k in range(16) if idx.models[s] & (1<<k))))
    for p in panels:
        p["hubs"]=idx.propose(p,used)
        assert len(p["hubs"])==3
    assert len(used)==9*len(panels) and not used&old
    cfg=dict(seed=SEED,cold_budget_s=15,previous_excluded=sorted(old),panels=panels,
         primary="Six prespecified paired seeds on every test premise. Compare total cold time at matched or superior coverage, plus warm and individual seed totals.",
         control="Unscored greedy and POMCP with the identical option menu on the first two seeds of every test premise.",
         early="Decision 1 or 2 with at least seven unresolved targets and at least two targets certified by the option.",
         right="Among the three candidates, most target certificates from a full option sweep of all eight; ties broken by median actual elapsed time over three repetitions. At least two certificates required. A time-saving option covers the whole nonempty direct sweep output and has lower median total time.",
         seeds=[38901,39217,40609,42043,43691,45121],catalogue_revision=read(OLD/"design.json")["revision"])
    path=HERE/"design.json"
    if path.exists() and cfg!=read(path):
        raise ValueError("Frozen design changed")
    dump(path,cfg)

def lock(path,files):
    path.parent.mkdir(exist_ok=True)
    obj=hashes(files)
    if path.exists() and read(path)!=obj:
        raise ValueError(f"Inputs changed for {path}")
    dump(path,obj)

def labels_for(path,panels,closure):
    edges={e for p in panels for e in p.edges.values()}
    with open(closure,"rb") as f:
        checksum=hashlib.file_digest(f,"sha256").hexdigest()
    if path.exists():
        existing=read(path)
        assert existing["sha256"]==checksum and set(existing["labels"])=={sid(e) for e in edges}
        return existing["labels"]
    yes,n=read_labels(closure,edges)
    labels={sid(e):e in yes for e in sorted(edges)}
    dump(path,dict(url=URL,sha256=checksum,n_entries=n,labels=labels))
    return labels

def collect(closure):
    idx=Index()
    panels=[Panel(p,idx.laws) for p in read(HERE/"design.json")["panels"] if p["split"]=="dev"]
    out=HERE/"dev"
    lock(out/"manifest.json",[HERE/"design.json",HERE/"study.py",STRONG/"worker.py",STRONG/"completion.py",
         OLD/"workers.py",OLD/"equations.txt",OLD/"audit.py",OLD/"common.py",SHARED/"shared_set.py"])
    labels=labels_for(out/"published.json",panels,closure)
    lean=session()
    try:
        for panel in panels:
            n=panel.p["panel"]
            dest=out/f"p{n}.json"
            if dest.exists():
                continue
            lean.begin(panel.prelude)
            base=lean.env
            table={s.id:asdict(s) for s in panel.statements}
            acts=panel.actions.copy()
            random.Random(6431+n).shuffle(acts)
            rows,successful=[],{}
            for a in acts:
                k=a.statement_id
                e=panel.edges[k]
                lean.env=base
                start=perf_counter()
                code=strong(idx.laws,e,a.direction)
                if code:
                    lean.check(code,[name(e,a.direction)])
                elapsed=perf_counter()-start
                if code:
                    assert labels[k]==(a.direction=="prove")
                    successful[k]=code
                rows.append(dict(statement_id=k,statement=table[k],direction=a.direction,settings={"tactic":a.tactic},
                    verification=dict(status="certified" if code else "failed",proof_s=elapsed,error_category=None if code else "exhausted")))
            # Isolate incremental bundled-composition time against the same known
            # downstream proof from the identical verified gate environment.
            deltas=[]
            for h in panel.p["hubs"]:
                s,=panel.p["sources"]
                gate=sid((s,h))
                if gate not in successful:
                    continue
                lean.env=base
                lean.check(successful[gate],[name((s,h),"prove")])
                gate_env=lean.env
                for j,t in enumerate(panel.p["destinations"]):
                    k=sid((h,t))
                    if k not in successful:
                        continue
                    times={}
                    for bundled in ((True,False) if (n+j)%2 else (False,True)):
                        lean.env=gate_env
                        code=successful[k]
                        names=[name((h,t),"prove")]
                        if bundled:
                            code+="\n"+composition((s,t),h)
                            names.append(name((s,t),"prove"))
                        start=perf_counter()
                        lean.check(code,names)
                        times[bundled]=perf_counter()-start
                    deltas.append(times[True]-times[False])
            dump(dest,dict(rows=rows,composition_deltas=deltas))
            print("Development premise",n,flush=True)
    finally:
        lean.close()

if __name__=="__main__":
    cmd=argparse.ArgumentParser()
    cmd.add_argument("phase",choices=["design","dev"])
    cmd.add_argument("closure",nargs="?")
    a=cmd.parse_args()
    if a.phase=="design":
        design()
    else:
        collect(a.closure)
