"""Install identical learned priors and costs in both controllers and the simulator."""
import argparse
import random
from dataclasses import fields, replace
from statistics import median
from time import perf_counter
from unittest.mock import patch
import numpy as np
from study import HERE, OPTIONS, NDEV, NREP, SCORED, PLAIN, Index, read, lock
from learn import features,predict
from common import Panel, dump
from calibrate import BASE_FILES
from evaluate import fit_model
from policies import ConsistentModel
import options
import run_options

CFG=read(HERE/"design.json")
ENDPOINTS={i for p in CFG["panels"] for i in p["sources"]+p["destinations"]}
FILES=[*BASE_FILES,OPTIONS/"run_options.py",OPTIONS/"options.py",HERE/"study.py",HERE/"scoring.py",HERE/"run_scored.py",
       HERE/"learn.py",HERE/"design.json",HERE/"model/scorer.json",HERE/"model/manifest.json",
       *(HERE/"dev"/f"p{n}.json" for n in range(NDEV))]

class ScoredModel(ConsistentModel):
    def prior(self,s):
        b=super().prior(s)
        return replace(b,truth=self.predictions[s.id]["truth"])

    def cost_values(self,s,a):
        if a.direction=="prove":
            return self.durations[s.id]
        return super().cost_values(s,a)

    def offset(self,s,a):
        if a.direction=="prove":
            return self.shift[s.id]
        return super().offset(s,a)

def scored_model(base,panel,idx,weights):
    model=ScoredModel(**{f.name:getattr(base,f.name) for f in fields(base) if f.init})
    model.legs=panel.legs
    pred=predict(weights,features(idx,panel.p))
    model.predictions=pred
    factors=np.array(weights["scales"])
    factors/=np.mean(factors)
    model.durations={k:tuple(v["seconds"]*factors) for k,v in pred.items()}
    # Choose an offset whose expected conditional hit rate under the original
    # midpoint difficulty prior equals the fitted rate. The same shift is used
    # by real-action scoring, belief updates, and POMCP's sampled outcomes.
    ids=list(pred)
    truths=np.array([pred[k]["cond"] for k in ids])
    # Every ETP statement has the same midpoint difficulty group.
    prior=base.prior(panel.statements[0])
    grid=np.array(base.grid)
    logits=np.log(grid/(1-grid))
    mass=np.array(prior.prove)
    lo=np.full(len(ids),-20.)
    hi=np.full(len(ids),20.)
    for _ in range(22):
        middle=(hi+lo)/2
        expectation=(1/(1+np.exp(-logits[None,:]-middle[:,None])))@mass
        lower=expectation<truths
        lo=np.where(lower,middle,lo)
        hi=np.where(lower,hi,middle)
    model.shift=dict(zip(ids,map(float,(hi+lo)/2)))
    return model

def calibration():
    rows=[r for n in range(NDEV) for r in read(HERE/"dev"/f"p{n}.json")["rows"]]
    return fit_model(rows),read(HERE/"model/scorer.json")

def execute(idx,p,m,base,weights,rep):
    extra={}
    def factory(method,panel,fit,seed):
        if method in SCORED:
            t0=perf_counter()
            learned=scored_model(base,panel,idx,weights)
            extra["inference_s"]=perf_counter()-t0
            with patch.object(options,"graph_model",return_value=learned):
                policy=options.make(method,panel,fit,seed)
        else:
            policy=options.make(method,panel,fit,seed)
            extra["inference_s"]=0.
        menu=policy.menu(panel.actions,policy.beliefs)
        extra["initial_scores"]={a.statement_id:policy.score(a,policy.beliefs,"seconds")
                                for a in menu if isinstance(a,options.Batch)}
        extra["direct_scores"]={a.statement_id:policy.score(a,policy.beliefs,"seconds") for a in panel.actions
                                if a.statement_id in panel.legs and a.direction=="prove"}
        return policy
    with patch.object(run_options,"make",factory),patch.object(run_options,"ENDPOINTS",ENDPOINTS),patch.object(run_options,"CONFIG",CFG):
        row,code=run_options.execute(idx,p,m,(base,weights["composition_s"]),CFG["seeds"][rep],rep)
    row.update(extra)
    return row,code

def run(phase):
    out=HERE/phase
    lock(out/"manifest.json",FILES)
    idx=Index()
    base,weights=calibration()
    panels=CFG["panels"][:1] if phase=="smoke" else CFG["panels"][NDEV:]
    for rep in range(1 if phase=="smoke" else NREP):
        schedule=panels.copy()
        random.Random(7523+rep).shuffle(schedule)
        for p in schedule:
            n=p["panel"]
            methods=list(SCORED+PLAIN if rep<2 else SCORED)
            random.Random(3311+n+100*int(rep>=2)).shuffle(methods)
            if rep%2:
                methods.reverse()
            for m in methods:
                stem=f"p{n}_r{rep}_{m}"
                path=out/(stem+".json")
                if path.exists():
                    assert (out/(stem+".lean")).exists()
                    continue
                row,src=execute(idx,p,m,base,weights,rep)
                (out/(stem+".lean")).write_text(src)
                dump(path,row)
                print(stem,len(row["achieved"]),round(row["return_s"],3),flush=True)

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("phase",choices=["smoke","runs"])
    run(cli.parse_args().phase)
