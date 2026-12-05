"""Grouped development-only selection of a cheap, portable scorer."""
from itertools import product
from statistics import median
import numpy as np
from sklearn.ensemble import ExtraTreesRegressor
from sklearn.linear_model import LogisticRegression
from study import HERE,NDEV,Index,read,lock
from common import dump
import scoring
from panel import leaves

def three_tables():
    affine=[[(a*x+b*y+c)%3 for x,y in product(range(3),repeat=2)]
            for a,b,c in product(range(3),repeat=3)]
    random=np.random.default_rng(38017).integers(3,size=(32,9))
    return np.unique(np.vstack([affine,random]),axis=0)

TABLES=three_tables()
TABLE_ROWS=np.arange(len(TABLES))[:,None]
ASSIGN={n:np.array(list(product(range(3),repeat=n))).T for n in range(1,7)}

def signature(eq):
    vs=sorted(set(leaves(eq)))
    values=dict(zip(vs,ASSIGN[len(vs)]))
    def eval_term(t):
        if isinstance(t,str):
            return values[t][None,:]
        return TABLES[TABLE_ROWS,3*eval_term(t[0])+eval_term(t[1])]
    return np.all(eval_term(eq[0])==eval_term(eq[1]),axis=1)

def features(idx,p):
    f=scoring.inputs(idx,p)
    models={i:signature(idx.laws[i]) for i in p["sources"]+p["destinations"]+p["hubs"]}
    for k,row in f.items():
        a,b=map(int,k.split("_"))
        x,y=models[a],models[b]
        row.extend(map(float,(x.sum(),y.sum(),(x & ~y).sum(),(y & ~x).sum(),np.all(x==y))))
    return f

def forest(x,y):
    rf=ExtraTreesRegressor(n_estimators=28,max_depth=5,min_samples_leaf=8,max_features=.8,random_state=6381,n_jobs=1)
    rf.fit(x,y)
    return [dict(f=t.tree_.feature.tolist(),t=t.tree_.threshold.tolist(),left=t.tree_.children_left.tolist(),
                 right=t.tree_.children_right.tolist(),v=t.tree_.value[:,0,0].tolist()) for t in rf.estimators_]

def leaf_scores(trees,x):
    out=np.zeros(len(x))
    for tree in trees:
        for j,row in enumerate(x):
            i=0
            while tree["f"][i]>=0:
                i=(tree["left"] if row[tree["f"][i]]<=tree["t"][i] else tree["right"])[i]
            out[j]+=tree["v"][i]
    return out/len(trees)

def fit_one(rows,kind):
    model=scoring.train(rows)
    x=(np.array([r["f"] for r in rows])-model["mu"])/model["sd"]
    y=np.array([r["truth"] for r in rows])
    h=np.array([r["hit"] for r in rows])
    model["kind"]=kind
    if kind=="trees":
        model.update(truth_trees=forest(x,y),hit_trees=forest(x[y],h[y]))
    elif kind!="logit_0.35":
        for name,xx,yy in [("truth",x,y),("hit",x[y],h[y])]:
            lr=LogisticRegression(C=float(kind.split("_")[1]),max_iter=500).fit(xx,yy)
            model[name]=dict(w=lr.coef_[0].tolist(),b=float(lr.intercept_[0]))
    return model

def predict(model,raw):
    if model["kind"]!="trees":
        answer=scoring.predict(model,raw)
    else:
        x=(np.array(list(raw.values()))-model["mu"])/model["sd"]
        truth=np.clip(leaf_scores(model["truth_trees"],x),.005,.995)
        hit=np.clip(leaf_scores(model["hit_trees"],x),.005,.995)
        p=truth*hit
        c0=np.exp(np.clip(scoring.linear(np.column_stack([x,np.zeros(len(x))]),model["cost"]),-9,1))
        c1=np.exp(np.clip(scoring.linear(np.column_stack([x,np.ones(len(x))]),model["cost"]),-9,1))
        time=((1-p)*c0+p*c1)*np.mean(model["scales"])
        answer={k:dict(truth=float(y),cond=float(h),prob=float(y*h),seconds=float(c))
                for k,y,h,c in zip(raw,truth,hit,time)}
    # An observed finite countermodel is exact negative evidence about implication.
    # Keep a tiny numerical floor for the midpoint Bayes update.
    for k,row in raw.items():
        if row[-3]>0 or row[26]>0:  # order-three or order-two countermodel count
            answer[k]["truth"]=.00001
            answer[k]["prob"]=.00001*answer[k]["cond"]
            xrow=(np.asarray(row)-model["mu"])/model["sd"]
            c0=np.exp(np.clip(scoring.linear(np.append(xrow,0.),model["cost"]),-9,1))
            answer[k]["seconds"]=float(c0*np.mean(model["scales"]))
    return answer

def main():
    idx=Index()
    cfg=read(HERE/"design.json"); dev=HERE/"dev"
    labels=read(dev/"published.json")["labels"]
    groups={}; rows=[];deltas=[]
    for p in cfg["panels"][:NDEV]:
        n=p["panel"]; groups[n]=features(idx,p)
        record=read(dev/f"p{n}.json")
        deltas.extend(record["composition_deltas"])
        for r in record["rows"]:
            if r["direction"]=="prove":
                k=r["statement_id"]
                a,b=map(int,k.split("_"))
                rows.append(dict(panel=n,k=k,f=groups[n][k],hit=r["verification"]["status"]=="certified",
                                truth=labels[k],role="gate" if b in p["hubs"] else "leg" if a in p["hubs"] else "direct",
                                time=r["verification"]["proof_s"]))
    assert all(not r["hit"] or (r["f"][-3]==0 and r["f"][26]==0) for r in rows)
    compose=max(.0001,median(deltas))
    summaries={}
    variants=["logit_0.003","logit_0.03","logit_0.35","trees"]
    for kind in variants:
        err={r:[] for r in ("gate","leg","direct")}; null={r:[] for r in err}; top=[]; rank_one=[]; uniform=[]
        for fold in range(4):
            tr=[r for r in rows if r["panel"]%4!=fold]
            model=fit_one(tr,kind)
            rates={role:np.mean([r["hit"] for r in tr if r["role"]==role]) for role in err}
            for p in cfg["panels"][:NDEV]:
                n=p["panel"]
                if n%4!=fold:
                    continue
                pred=predict(model,groups[n])
                panel={r["k"]:r for r in rows if r["panel"]==n}
                for k,r in panel.items():
                    err[r["role"]].append((pred[k]["prob"]-r["hit"])**2)
                    null[r["role"]].append((rates[r["role"]]-r["hit"])**2)
                s,=p["sources"]
                ranks=[];gains=[]
                for h in p["hubs"]:
                    gate=f"{s}_{h}"; legs=[f"{h}_{t}" for t in p["destinations"]]
                    num=pred[gate]["prob"]*sum(pred[k]["prob"] for k in legs)
                    cost=pred[gate]["seconds"]+pred[gate]["prob"]*sum(pred[k]["seconds"] for k in legs)+num*compose
                    ranks.append(num/cost)
                    hits=panel[gate]["hit"]*sum(panel[k]["hit"] for k in legs)
                    spent=panel[gate]["time"]+panel[gate]["hit"]*sum(panel[k]["time"] for k in legs)+hits*compose
                    gains.append(hits/spent)
                if max(gains)>0:
                    top.append(gains[int(np.argmax(ranks))]/max(gains))
                    rank_one.append(gains[0]/max(gains));uniform.append(float(np.mean(gains))/max(gains))
        avg={r:float(np.mean(v)) for r,v in err.items()}
        summaries[kind]=dict(role_brier=avg,balanced_brier=float(np.mean(list(avg.values()))),
            constant_balanced_brier=float(np.mean([np.mean(v) for v in null.values()])),
            mean_fraction_best_rate=float(np.mean(top)),rank_one_fraction=float(np.mean(rank_one)),
            uniform_fraction=float(np.mean(uniform)),nonzero_panels=len(top))
    # Rank route utility first; break ties using calibrated component predictions.
    best=min(variants,key=lambda k:(-summaries[k]["mean_fraction_best_rate"],summaries[k]["balanced_brier"]))
    model=fit_one(rows,best)
    model.update(composition_s=compose,development_panels=NDEV,training_edges=len(rows))
    out=HERE/"model"
    lock(out/"manifest.json",[HERE/"study.py",HERE/"scoring.py",HERE/"learn.py",HERE/"design.json",dev/"published.json",
                             *(dev/f"p{n}.json" for n in range(NDEV))])
    dump(out/"validation.json",dict(selected=best,variants=summaries))
    dump(out/"scorer.json",model)
    print("Development selection",best,summaries[best],flush=True)

if __name__=="__main__":
    main()
