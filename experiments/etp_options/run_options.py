"""Serial, cold-start, paired evaluation with real Lean certificates."""
import argparse
import random
from dataclasses import replace
from time import perf_counter

from calibrate import BASE_FILES, CONFIG, fit, lock
from split import HERE, METHODS, Index, read
from common import Panel, dump, session
from lean_budgeting.allocation import ControlAction, Observation
from options import Batch, make
from worker import strong
from workers import name, composition

ENDPOINTS={i for p in CONFIG["panels"] for i in p["sources"]+p["destinations"]}
FILES=[*BASE_FILES,HERE/"options.py",HERE/"run_options.py",*sorted((HERE/"dev").glob("p*.json"))]

def execute(index,p,method,calibration,seed,rep):
    start=perf_counter()
    hubs=index.propose(p,ENDPOINTS)
    assert hubs==p["hubs"]
    panel=Panel(dict(p,hubs=hubs),index.laws)
    source=["import Lean","set_option maxHeartbeats 2000000",panel.prelude]
    lean=session()
    decisions,attempts=[],[]
    proofs,achieved={},{}
    budget=CONFIG["cold_budget_s"]
    try:
        lean.begin(panel.prelude)
        setup=perf_counter()-start
        policy=make(method,panel,calibration,seed)
        atoms=list(panel.actions)
        random.Random(seed).shuffle(atoms)
        while atoms and len(achieved)<len(panel.targets):
            decision_start=perf_counter()
            remaining=budget-(decision_start-start)
            if remaining<=0:
                break
            policy.set_budget(remaining,"seconds")
            menu=policy.menu(atoms,policy.beliefs)
            choice=policy.choose(menu,[])
            choice_s=perf_counter()-decision_start
            batch=isinstance(choice,Batch)
            decision=dict(kind="option" if batch else "stop" if isinstance(choice,ControlAction) else "atomic",
                          action=choice.statement_id,targets_before=len(achieved),choice_s=choice_s,
                          at_s=perf_counter()-start,derived=[])
            if policy.search_trace:
                trace=policy.search_trace[-1]
                decision.update(sims=trace["simulations"],fallback=trace["fallback_reason"])
            decisions.append(decision)
            if isinstance(choice,ControlAction):
                break
            assert choice in menu
            for i,a in enumerate(choice.steps if batch else (choice,)):
                if perf_counter()-start>=budget:
                    break
                if a not in atoms:
                    continue
                k=a.statement_id
                edge=panel.edges[k]
                t0=perf_counter()
                cert=strong(index.laws,edge,a.direction)
                inferred={}
                if cert:
                    if a.direction=="prove":
                        for target in policy.newly_derived(a,policy.beliefs):
                            h=next(h for left,right,h in panel.legs[target]
                                   if k in (left,right) and all(v==k or proofs.get(v)=="prove" for v in (left,right)))
                            inferred[target]=h
                    code=[cert,*[composition(panel.edges[t],h) for t,h in inferred.items()]]
                    lean.check("\n".join(code),[name(edge,a.direction),*[name(panel.edges[t],"prove") for t in inferred]])
                    source.extend(code)
                cost=perf_counter()-t0
                policy.observe(a,Observation("certified" if cert else "failed",cost,None if cert else "exhausted"))
                if cert:
                    proofs[k]=a.direction
                    for t in inferred:
                        proofs[t]="prove"
                        policy.beliefs[t]=replace(policy.beliefs[t],truth=1.,resolved=True)
                atoms=[v for v in atoms if v!=a and v.statement_id not in proofs]
                elapsed=perf_counter()-start
                credit=elapsed<=budget
                attempts.append(dict(decision=len(decisions)-1,k=k,dir=a.direction,cert=bool(cert),derived=inferred,
                                     tool_s=cost,at_s=elapsed,credit=credit))
                if cert and credit:
                    for t in ([k] if k in panel.legs else [])+list(inferred):
                        assert t not in achieved
                        achieved[t]=elapsed
                    decision["derived"].extend(inferred)
                if batch and choice.needs_gate and i==0 and not cert:
                    break
        returned=perf_counter()-start
    finally:
        lean.close()
    row=dict(method=method,panel=p["panel"],rep=rep,seed=seed,setup_s=setup,return_s=returned,
             through_shutdown_s=perf_counter()-start,achieved=achieved,decisions=decisions,attempts=attempts)
    return row,"\n\n".join(source)+"\n"

def win(a,g):
    keys=g["achieved"].keys()
    if not keys or not keys<=a["achieved"].keys():
        return False
    at=max(a["achieved"][t] for t in keys)
    gt=max(g["achieved"].values())
    return all(x<y and x-a["setup_s"]<y-g["setup_s"] for x,y in
               ((a["return_s"],g["return_s"]),(at,gt)))

def early(row):
    return [d for d in row["decisions"][:2] if d["kind"]=="option" and d["targets_before"]<=1 and len(d["derived"])>=2]

def select(runs):
    selected=set()
    for p in CONFIG["panels"][4:]:
        for r in range(2):
            def get(m):
                return read(runs/f"p{p['panel']}_r{r}_{m}.json")
            a=get("pomcp_option")
            if any(not d.get("fallback") for d in early(a)) and all(win(a,get(m)) for m in METHODS[:2]):
                selected.add(p["panel"])
    return selected

def run(phase):
    out=HERE/phase
    lock(out,FILES)
    calibration=fit()
    index=Index()
    panels=CONFIG["panels"][:1] if phase=="smoke" else CONFIG["panels"][4:]
    reps=range(1) if phase=="smoke" else range(2)
    if phase=="confirm":
        panels=[p for p in panels if p["panel"] in select(HERE/"runs")]
        dump(out/"selected.json",[p["panel"] for p in panels])
        reps=range(2,6)
    for p in panels:
        order=METHODS.copy()
        random.Random(83020+p["panel"]).shuffle(order)
        for r in reps:
            ordering=order[r//2:]+order[:r//2]
            for method in ordering if r%2==0 else ordering[::-1]:
                stem=f"p{p['panel']}_r{r}_{method}"
                dest=out/(stem+".json")
                if dest.exists():
                    assert (out/(stem+".lean")).is_file()
                    continue
                row,src=execute(index,p,method,calibration,82000+10*p["panel"]+r,r)
                (out/(stem+".lean")).write_text(src)
                dump(dest,row)
                print(stem,len(row["achieved"]),round(row["return_s"],2),flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("phase",choices=["smoke","runs","confirm"])
    run(parser.parse_args().phase)
