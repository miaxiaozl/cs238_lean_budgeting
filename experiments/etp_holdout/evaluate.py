"""Serial live matched-budget evaluation. Snapshot progress at completed episode boundaries."""
import argparse
from dataclasses import asdict, replace
import itertools
import json
import random
import statistics
from time import perf_counter

from common import DESIGN, HERE, ROOT, Panel, dump, hashes, session
from panel import catalogue
from policies import ReuseGreedy, ReusePOMCP, graph_model
from lean_budgeting.allocation import ControlAction, Observation
from lean_budgeting.pomcp import POMCPPolicy
from lean_budgeting.pomdp_model import fit_model
from workers import certify, composition, name


def train():
    rows=[r for p in sorted((HERE/'dev').glob('panel*.json')) for r in json.loads(p.read_text())]
    assert len(rows)==88
    return fit_model(rows),statistics.median(r['verification']['proof_s'] for r in rows
                if r['direction']=="prove" and r['verification']['status']=="certified")


def build(method,panel,model,compose,seed):
    args=panel.statements,(),model
    if method=="midpoint":
        return POMCPPolicy(*args,seed=seed)
    cls=ReuseGreedy if method=="greedy" else ReusePOMCP
    return cls(panel.statements,(),graph_model(model,panel),seed=seed).attach(panel,compose)


def run(method,panel,laws,lean,base_env,model,compose,seed,budget):
    lean.env=base_env
    start=perf_counter()
    policy=build(method,panel,model,compose,seed)
    actions=list(panel.actions)
    random.Random(seed).shuffle(actions)
    truths={}
    trace=[]
    source=['import Lean','set_option maxHeartbeats 2000000',panel.prelude]
    while actions and sum(t in truths for t in panel.legs)<len(panel.legs):
        left=budget-(perf_counter()-start)
        if left<=0:
            break
        policy.set_budget(left,"seconds")
        choice_time=perf_counter()
        a=policy.choose(actions,[])
        decide_s=perf_counter()-choice_time
        row=dict(choice=asdict(a),choose_s=decide_s)
        if policy.search_trace:
            s=policy.search_trace[-1]
            row.update(sims=s['simulations'],fallback=s['fallback_reason'])
        if perf_counter()-start>=budget or isinstance(a,ControlAction):
            row.update(kind="control",elapsed_s=perf_counter()-start)
            trace.append(row)
            if perf_counter()-start>=budget or a.kind=="stop":
                break
            actions=[x for x in actions if x.statement_id!=a.statement_id]
            continue
        t0=perf_counter()
        k=a.statement_id
        edge=panel.edges[k]
        cert=certify(laws,edge,a.direction)
        derived={}
        if cert:
            pos={i for i,sgn in truths.items() if sgn=="prove"}
            if a.direction=="prove":
                pos.add(k)
            for t,paths in panel.legs.items():
                for l,r,m in paths:
                    if t not in truths and t!=k and l in pos and r in pos:
                        derived[t]=m
                        break
            decls=[cert]+[composition(panel.edges[t],m) for t,m in derived.items()]
            names=[name(edge,a.direction)]+[name(panel.edges[t],"prove") for t in derived]
            lean.check("\n".join(decls),names)
            source.extend(decls)
        tool_s=perf_counter()-t0
        policy.observe(a,Observation("certified" if cert else "failed",tool_s,None if cert else "exhausted"))
        if cert:
            truths[k]=a.direction
            for t in derived:
                policy.beliefs[t]=replace(policy.beliefs[t],truth=1.,resolved=True)
                truths[t]="prove"
        actions=[x for x in actions if x!=a and x.statement_id not in truths]
        elapsed=perf_counter()-start
        row.update(kind="search",status="certified" if cert else "failed",derived=derived,tool_s=tool_s,
                   auxiliary=k not in panel.legs,elapsed_s=elapsed,credit=elapsed<=budget)
        trace.append(row)
    return dict(method=method,panel=panel.p['panel'],seed=seed,budget=budget,wall_s=perf_counter()-start,trace=trace), "\n\n".join(source)+"\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke",action="store_true")
    a=parser.parse_args()
    model,compose=train()
    laws=catalogue()
    out=HERE/("smoke" if a.smoke else "runs")
    out.mkdir(exist_ok=True)
    files=[HERE/p for p in ("panel.py","workers.py","common.py","policies.py","evaluate.py","design.json","equations.txt","train.py")]
    files+=sorted((HERE/'dev').glob('panel*.json'))
    files += [ROOT/'src/lean_budgeting'/p for p in ('pomcp.py','pomdp_model.py','allocation.py','session.py')]+[HERE.parent/'lemma_reuse/run.py']
    config=dict(hashes=hashes(files),model=model.fit_metadata,compose_s=compose,primary="certificates completed by eight warm seconds",
                useful="verified auxiliary implication used in a composed target certificate before deadline")
    lock=out/'manifest.json'
    if lock.exists() and json.loads(lock.read_text())!=config:
        raise ValueError("Source or data changed. Use a separate run directory.")
    dump(lock,config)
    lean=session()
    try:
        for p in DESIGN['panels']:
            if a.smoke and p["panel"]!=0 or not a.smoke and p["split"]!="test":
                continue
            panel=Panel(p,laws)
            if all((out/f"p{p['panel']}_r{r}_{m}.json").exists() for r in range(1 if a.smoke else 2) for m in DESIGN['methods']):
                continue
            lean.begin(panel.prelude)
            base=lean.env
            order=list(DESIGN['methods'])
            random.Random(936+p['panel']).shuffle(order)
            for rep in range(1 if a.smoke else DESIGN['repeats']):
                for method in (order if rep==0 else order[::-1]):
                    stem=f"p{p['panel']}_r{rep}_{method}"
                    path=out/(stem+".json")
                    if path.exists():
                        continue
                    row,src=run(method,panel,laws,lean,base,model,compose,3100+p['panel']*10+rep,3 if a.smoke else DESIGN['primary_s'])
                    (out/(stem+".lean")).write_text(src)
                    dump(path,row)
                    got=sum((int(not t['auxiliary'])+len(t['derived'])) for t in row['trace'] if t.get("credit") and t["status"]=="certified")
                    print(stem,got,round(row['wall_s'],2),flush=True)
    finally:
        lean.close()


if __name__=="__main__":
    main()
