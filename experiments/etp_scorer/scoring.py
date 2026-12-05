"""Small fitted models of implication truth, worker success and wall time."""
from statistics import median
from time import perf_counter
import numpy as np
from sklearn.linear_model import LogisticRegression, Ridge
from study import HERE, NDEV, Index, read, lock
from common import dump, sid
from panel import leaves

def law_features(law):
    left,right=law
    a,b=leaves(left),leaves(right)
    return [len(a),len(b),len(set(a)),len(set(b)),len(set(a)&set(b)),len(set(a)^set(b)),
            int(a[0]==b[0]),int(a[-1]==b[-1])]

def inputs(idx,p):
    s,=p["sources"]
    pairs=[(s,t,"direct") for t in p["destinations"]]
    pairs.extend((s,h,"gate") for h in p["hubs"])
    pairs.extend((h,t,"leg") for h in p["hubs"] for t in p["destinations"])
    out={}
    for a,b,role in pairs:
        left,right=idx.models[a],idx.models[b]
        common=idx.near[a]&idx.near[b]
        f=[float(role==r) for r in ("direct","gate","leg")]
        f.extend(law_features(idx.laws[a])+law_features(idx.laws[b]))
        f.extend([len(common),len(common)/max(1,len(idx.near[a]|idx.near[b])),
                  int(a in idx.near[b]),int(b in idx.near[a]),int(left==right),
                  left.bit_count(),right.bit_count(),(left & ~right).bit_count(),(right & ~left).bit_count()])
        f.extend(float(bool(mask & 1<<k)) for mask in (left,right) for k in range(16))
        # Candidate support across the whole request is observable before the first action.
        hub=b if role=="gate" else a if role=="leg" else None
        f.extend([sum(hub in idx.near[t] for t in p["destinations"]) if hub is not None else 0,
                  sum(idx.compatible(hub,t) for t in p["destinations"]) if hub is not None else 0])
        out[sid((a,b))]=f
    return out

def sigmoid(a):
    return 1/(1+np.exp(-np.clip(a,-35.,35.)))

def classifier(x,y):
    if len(set(y))==1:
        p=(np.sum(y)+.5)/(len(y)+1)
        return dict(w=[0.]*x.shape[1],b=float(np.log(p/(1-p))))
    lr=LogisticRegression(C=.35,solver="lbfgs",max_iter=500).fit(x,y)
    return dict(w=lr.coef_[0].tolist(),b=float(lr.intercept_[0]))

def linear(x,w):
    return x@np.array(w["w"])+w["b"]

def train(rows):
    x=np.array([r["f"] for r in rows])
    mu=x.mean(axis=0)
    sd=x.std(axis=0)
    sd[sd<.05]=1
    x=(x-mu)/sd
    yes=np.array([r["truth"] for r in rows],int)
    hit=np.array([r["hit"] for r in rows],int)
    truth=classifier(x,yes)
    success=classifier(x[yes==1],hit[yes==1])
    times=np.log(np.maximum([r["time"] for r in rows],.0001))
    xc=np.column_stack([x,hit])
    reg=Ridge(alpha=12.).fit(xc,times)
    residual=np.exp(np.clip(times-reg.predict(xc),-2,2))
    # Smearing adjustment maps log-time predictions back to an expected duration.
    scales=np.quantile(residual,[.1,.3,.5,.7,.9])
    scales*=residual.mean()/scales.mean()
    return dict(mu=mu.tolist(),sd=sd.tolist(),truth=truth,hit=success,
                cost=dict(w=reg.coef_.tolist(),b=float(reg.intercept_)),scales=scales.tolist())

def predict(model,features):
    x=(np.array(list(features.values()))-model["mu"])/model["sd"]
    truth=np.clip(sigmoid(linear(x,model["truth"])),.005,.995)
    cond=np.clip(sigmoid(linear(x,model["hit"])),.005,.995)
    p=truth*cond
    c0=np.exp(np.clip(linear(np.column_stack([x,np.zeros(len(x))]),model["cost"]),-9,1))
    c1=np.exp(np.clip(linear(np.column_stack([x,np.ones(len(x))]),model["cost"]),-9,1))
    cost=(p*c1+(1-p)*c0)*np.mean(model["scales"])
    return {k:dict(truth=float(t),cond=float(h),prob=float(t*h),seconds=float(c))
            for k,t,h,c in zip(features,truth,cond,cost)}

def train_and_validate():
    dev=HERE/"dev"
    files=[dev/f"p{n}.json" for n in range(NDEV)]
    cfg=read(HERE/"design.json")
    labels=read(dev/"published.json")["labels"]
    idx=Index()
    rows,deltas=[],[]
    for p,f in zip(cfg["panels"][:NDEV],files):
        observed=read(f)
        features=inputs(idx,p)
        deltas.extend(observed["composition_deltas"])
        for r in observed["rows"]:
            if r["direction"]!="prove":
                continue
            k=r["statement_id"]
            rows.append(dict(k=k,panel=p["panel"],f=features[k],truth=labels[k],
                       hit=r["verification"]["status"]=="certified",time=r["verification"]["proof_s"]))
    assert len(rows)==NDEV*35
    cv=[]
    for fold in range(4):
        training=[r for r in rows if r["panel"]%4!=fold]
        model=train(training)
        uniform=np.mean([r["hit"] for r in training])
        for p in cfg["panels"][:NDEV]:
            if p["panel"]%4!=fold:
                continue
            predictions=predict(model,inputs(idx,p))
            for r in rows:
                if r["panel"]==p["panel"]:
                    v=predictions[r["k"]]
                    cv.append(dict(panel=p["panel"],edge=r["k"],prediction=v["prob"],outcome=r["hit"],
                              brier=(v["prob"]-r["hit"])**2,baseline=(uniform-r["hit"])**2,
                              time_error=abs(np.log(v["seconds"]/r["time"]))))
    start=perf_counter()
    model=train(rows)
    model.update(composition_s=max(.0001,median(deltas)),fit_seconds=perf_counter()-start,
                 development_panels=NDEV,unique_training_rows=len(rows))
    out=HERE/"fit"
    lock(out/"manifest.json",[*(dev/f"p{n}.json" for n in range(NDEV)),dev/"published.json",
                             HERE/"scoring.py",HERE/"study.py",HERE/"design.json"])
    # Preserve the original fit duration on resume, checking numerical parameters.
    path=out/"scorer.json"
    if path.exists():
        prev=read(path)
        assert {k:v for k,v in prev.items() if k!="fit_seconds"}=={k:v for k,v in model.items() if k!="fit_seconds"}
    else:
        dump(path,model)
    dump(out/"validation.json",dict(mean_brier=float(np.mean([r["brier"] for r in cv])),
        uniform_brier=float(np.mean([r["baseline"] for r in cv])),median_absolute_log_time_error=median(r["time_error"] for r in cv),
        rows=cv))
    print("Fit",len(rows),"implications;",len(deltas),"paired composition measurements",flush=True)

if __name__=="__main__":
    train_and_validate()
