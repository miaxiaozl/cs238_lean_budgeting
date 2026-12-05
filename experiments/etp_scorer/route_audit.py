"""Measure every frozen option and the direct sweep, only after the live experiment."""
import argparse
import random
from time import perf_counter
from study import HERE,NDEV,NTEST,NREP,SCORED,PLAIN,Index,labels_for,read
from common import Panel,dump,sid,session
from worker import strong
from workers import prelude,name,composition

def sweep(lean,base,panel,laws,h,labels):
    lean.env=base
    source,=panel.p["sources"]
    earned=[]
    steps=[]
    start=perf_counter()
    def call(edge,derived=None):
        k=sid(edge)
        t0=perf_counter()
        proof=strong(laws,edge,"prove")
        if proof:
            names=[name(edge,"prove")]
            if derived:
                proof+="\n"+composition(derived,h)
                names.append(name(derived,"prove"))
            lean.check(proof,names)
            if derived or h is None:
                earned.append(sid(derived or edge))
        steps.append(dict(edge=k,ok=bool(proof),elapsed_s=perf_counter()-t0))
        return bool(proof)
    if h is None or call((source,h)):
        for target in panel.p["destinations"]:
            goal=(source,target)
            if h is None:
                call(goal)
            else:
                call((h,target),goal)
    total=perf_counter()-start
    assert all(labels[x["edge"]] for x in steps if x["ok"]) and all(labels[t] for t in earned)
    # Supplementary equal-work comparison for routes which leave some targets
    # incomplete. The first sweep's clock and ordering above are unchanged.
    completed=list(earned)
    rest_start=perf_counter()
    if h is not None:
        for target in panel.p["destinations"]:
            goal=(source,target)
            if sid(goal) not in earned:
                proof=strong(laws,goal,"prove")
                if proof:
                    lean.check(proof,[name(goal,"prove")])
                    assert labels[sid(goal)]
                    completed.append(sid(goal))
    completion_s=total+(perf_counter()-rest_start if h is not None else 0.)
    return dict(total_s=total,certs=earned,steps=steps,completion_s=completion_s,completed_targets=completed)

def main(closure):
    config=read(HERE/"design.json")
    out=HERE/"audit"; out.mkdir(exist_ok=True)
    idx=Index()
    panels=[Panel(p,idx.laws) for p in config["panels"][NDEV:]]
    for panel in panels:
        for rep in range(NREP):
            for method in (SCORED+PLAIN if rep<2 else SCORED):
                assert (HERE/"runs"/f"p{panel.p['panel']}_r{rep}_{method}.json").is_file()
    labels=labels_for(out/"published.json",panels,closure)
    witnesses=["import Lean","example : (false : Bool) ≠ true := by decide"]
    for p in config["panels"]:
        s,=p["sources"]
        witnesses.extend([f"namespace Witness{s}",prelude(idx.laws,{s}),
            f"theorem witness : L{s} Bool m{p['witness_mask']} := by unfold L{s}; decide",
            "#print axioms witness",f"end Witness{s}"])
    (HERE/"witnesses.lean").write_text("\n".join(witnesses)+"\n")
    lean=session()
    try:
        for panel in panels:
            p=panel.p; n=p["panel"]
            path=out/f"p{n}.json"
            data=read(path) if path.exists() else []
            lean.begin(panel.prelude); base=lean.env
            routes=[None,*p["hubs"]]
            random.Random(62912+n).shuffle(routes)
            for rep in range(3):
                order=routes[rep:]+routes[:rep]
                for h in order:
                    if any(r["rep"]==rep and r["hub"]==h for r in data):
                        continue
                    row=sweep(lean,base,panel,idx.laws,h,labels)
                    data.append(dict(rep=rep,hub=h,**row))
                    dump(path,data)
            assert len(data)==12
            print("Audited premise",n,flush=True)
    finally:
        lean.close()

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("closure")
    main(p.parse_args().closure)
