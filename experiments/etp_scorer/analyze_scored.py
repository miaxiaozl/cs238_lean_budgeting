"""Score timing parity, early decisions and independent option quality by premise and seed."""
from statistics import median
from study import HERE,NDEV,NTEST,NREP,SCORED,PLAIN,read
from common import dump,sid
from run_options import early,win

def live(f,labels):
    r=read(f)
    p=read(HERE/"design.json")["panels"][r["panel"]]
    source,=p["sources"]
    targets={sid((source,t)) for t in p["destinations"]}
    attempted=set(); truths={}; times={}
    for a in r["attempts"]:
        k,d=a["k"],a["dir"]
        assert (k,d) not in attempted and k not in truths
        attempted.add((k,d))
        assert a["credit"]==(a["at_s"]<=15)
        if not a["cert"]:
            assert not a["derived"]
            continue
        assert labels[k]==(d=="prove")
        truths[k]=d
        new=[k] if k in targets else []
        for t,h in a["derived"].items():
            assert t in targets and t not in truths and labels[t]
            assert truths[sid((source,h))]==truths[sid((h,int(t.split("_")[1])))]=="prove"
            truths[t]="prove"
            new.append(t)
        if a["credit"]:
            assert not any(k in times for k in new)
            times.update({k:a["at_s"] for k in new})
    assert times==r["achieved"]
    for i,d in enumerate(r["decisions"]):
        steps=[s for s in r["attempts"] if s["decision"]==i]
        assert d["derived"]==[t for s in steps if s["credit"] for t in s["derived"]]
        if d["kind"]=="option" and steps and steps[0]["k"]==d["action"] and not steps[0]["cert"]:
            assert len(steps)==1
    return r

def route_table(p,scored_example):
    rows=read(HERE/"audit"/f"p{p['panel']}.json")
    assert len(rows)==12
    options={}
    for h in [None,*p["hubs"]]:
        samples=sorted((r for r in rows if r["hub"]==h),key=lambda r:r["rep"])
        assert len(samples)==3 and all(r["certs"]==samples[0]["certs"] for r in samples)
        options[h]=dict(targets=samples[0]["certs"],seconds=median(r["total_s"] for r in samples),
                        times=[r["total_s"] for r in samples],completed_targets=samples[0]["completed_targets"],
                        completion_seconds=median(r["completion_s"] for r in samples))
        assert all(r["completed_targets"]==samples[0]["completed_targets"] for r in samples)
    direct=options.pop(None)
    for h,r in options.items():
        r["time_saving"]=len(r["targets"])>=2 and set(direct["targets"])<=set(r["targets"]) and r["seconds"]<direct["seconds"]
        r["rate"]=len(r["targets"])/r["seconds"]
        r["wins_out_of_three"]=sum(a<b for a,b in zip(r["times"],direct["times"]))
        r["saves_with_direct_followup"]=(len(r["targets"])>=2 and set(direct["targets"])<=set(r["completed_targets"])
                                        and r["completion_seconds"]<direct["seconds"])
    best=max(options,key=lambda h:(len(options[h]["targets"]),-options[h]["seconds"]))
    scored=max(options,key=lambda h:scored_example["initial_scores"][sid((p["sources"][0],h))])
    return dict(source=p["sources"][0],direct=direct,options=options,best=best if len(options[best]["targets"])>=2 else None,
                top_scored=scored,proposal_first=p["hubs"][0])

def compare(p,g,oracle):
    kt,kg=set(p["achieved"]),set(g["achieved"])
    picked=early(p)
    early_hubs=[int(d["action"].split("_")[1]) for d in picked if not d.get("fallback")]
    return dict(panel=p["panel"],rep=p["rep"],identical=kt==kg, P=len(kt),G=len(kg),
        positive_superset=bool(kg) and kg<=kt, cold_diff=p["return_s"]-g["return_s"],
        warm_diff=p["return_s"]-p["setup_s"]-g["return_s"]+g["setup_s"],strict=win(p,g),
        early_right=oracle["best"] in early_hubs,early_saving=any(oracle["options"][h]["time_saving"] for h in early_hubs))

def comparative(pairs):
    return dict(n=len(pairs),equal=sum(v["identical"] for v in pairs),fewer=sum(v["P"]<v["G"] for v in pairs),
      more=sum(v["P"]>v["G"] for v in pairs),positive=sum(v["G"]>0 for v in pairs),
      positive_superset=sum(v["positive_superset"] for v in pairs),
      cold_faster_at_positive_superset=sum(v["positive_superset"] and v["cold_diff"]<0 for v in pairs),
      strict=sum(v["strict"] for v in pairs),right_early_and_strict=sum(v["strict"] and v["early_right"] for v in pairs),
      saving_early_and_strict=sum(v["strict"] and v["early_saving"] for v in pairs),pairs=pairs)

def policies(rows,oracle):
    out={}
    for m in sorted({r["method"] for r in rows}):
        runs=[r for r in rows if r["method"]==m]
        early_rows=[]
        for r in runs:
            choice=[(i,d) for i,d in enumerate(r["decisions"][:2]) if d["kind"]=="option" and d["targets_before"]<=1]
            rec=oracle[r["panel"]]
            opts=[dict(hub=int(d["action"].split("_")[1]),decision=i+1,targets=len(d["derived"]),
                       fallback=d.get("fallback"),before=d["targets_before"]) for i,d in choice]
            early_rows.append(dict(panel=r["panel"],rep=r["rep"],options=opts))
        def event(condition):
            return sum(any(condition(a,oracle[e["panel"]]) for a in e["options"]) for e in early_rows)
        total=sum(r["return_s"] for r in runs)
        out[m]=dict(n=len(runs),certs=sum(len(r["achieved"]) for r in runs),
            distinct=len(set().union(*(set(r["achieved"]) for r in runs))),
            full=sum(len(r["achieved"])==8 for r in runs),seconds=total,median_return=median(r["return_s"] for r in runs),
            setup=sum(r["setup_s"] for r in runs),warm=sum(r["return_s"]-r["setup_s"] for r in runs),
            planning=sum(d["choice_s"] for r in runs for d in r["decisions"]),
            tool=sum(a["tool_s"] for r in runs for a in r["attempts"]),
            inference_ms=median(1000*r["inference_s"] for r in runs),cutoff_calls=sum(not a["credit"] for r in runs for a in r["attempts"]),
            first_call_disprove=sum(bool(r["attempts"]) and r["attempts"][0]["dir"]=="disprove" for r in runs),
            disproof_calls=sum(a["dir"]=="disprove" for r in runs for a in r["attempts"]),
            before_any_target_multi=sum(any(d["kind"]=="option" and d["targets_before"]==0 and len(d["derived"])>=2
                                             for d in r["decisions"]) for r in runs),
            early_attempts=event(lambda a,q:True),early_multi=event(lambda a,q:a["targets"]>=2),
            early_multi_without_fallback=event(lambda a,q:a["targets"]>=2 and not a["fallback"]),
            right_early=event(lambda a,q:a["targets"]>=2 and a["hub"]==q["best"]),
            right_early_without_fallback=event(lambda a,q:a["targets"]>=2 and a["hub"]==q["best"] and not a["fallback"]),
            saving_early=event(lambda a,q:a["targets"]>=2 and q["options"][a["hub"]]["time_saving"]),
            early_selections=early_rows)
    return out

def main():
    cfg=read(HERE/"design.json"); labels=read(HERE/"audit/published.json")["labels"]
    rows=[live(f,labels) for f in sorted((HERE/"runs").glob("p*.json"))]
    lookup={(r["panel"],r["rep"],r["method"]):r for r in rows}
    assert len(lookup)==len(rows)==NTEST*(NREP*2+4)
    oracles={};pairs=[];control=[]
    for p in cfg["panels"][NDEV:]:
        n=p["panel"]
        oracles[n]=route_table(p,lookup[n,0,SCORED[0]])
        for rep in range(NREP):
            for methods in ([SCORED,PLAIN] if rep<2 else [SCORED]):
                g,pm=[lookup[n,rep,m] for m in methods]
                assert g["seed"]==pm["seed"]==cfg["seeds"][rep]
                assert g["initial_scores"]==pm["initial_scores"] and g["direct_scores"]==pm["direct_scores"]
                assert g["initial_scores"]==lookup[n,0,methods[0]]["initial_scores"]
                (pairs if methods==SCORED else control).append(compare(pm,g,oracles[n]))
    scored=[r for r in rows if r["method"] in SCORED]
    by_seed=[]
    for rep,seed in enumerate(cfg["seeds"]):
        rset=[r for r in scored if r["rep"]==rep]
        by_seed.append(dict(seed=seed,rep=rep,methods={m:dict(seconds=sum(r["return_s"] for r in rset if r["method"]==m),
            without_setup_s=sum(r["return_s"]-r["setup_s"] for r in rset if r["method"]==m),
            certs=sum(len(r["achieved"]) for r in rset if r["method"]==m)) for m in SCORED},
            equal_sets=sum(q["identical"] for q in pairs if q["rep"]==rep)))
    split=cfg["panels"][NDEV:]
    count_true=sum(labels[sid((p["sources"][0],t))] for p in split for t in p["destinations"])
    matched=[r for r in rows if r["rep"]<2]
    info=[o for o in oracles.values() if o["best"] is not None]
    diagnostics=dict(eligible=len(info),best_scored=sum(o["top_scored"]==o["best"] for o in info),
        best_default=sum(o["proposal_first"]==o["best"] for o in info),
        any_saving=sum(any(q["time_saving"] for q in o["options"].values()) for o in oracles.values()),
        top_scored_saving=sum(o["options"][o["top_scored"]]["time_saving"] for o in oracles.values()))
    groups=[n for n,o in oracles.items() if any(v["time_saving"] for v in o["options"].values())]
    useful_rows=[r for r in scored if r["panel"] in groups]
    subset=dict(panels=groups,methods=policies(useful_rows,oracles) if useful_rows else {},
                comparison=comparative([v for v in pairs if v["panel"] in groups]))
    # Sensitivity to close timing ranks among routes attaining the same coverage.
    diagnostics["scored_within_ten_percent"]=sum(
        len(o["options"][o["top_scored"]]["targets"])==len(o["options"][o["best"]]["targets"]) and
        o["options"][o["top_scored"]]["seconds"]<=1.10*o["options"][o["best"]]["seconds"] for o in info)
    dump(HERE/"summary.json",dict(true_targets=count_true,scored=policies(scored,oracles),primary=comparative(pairs),
         matched_first_two=policies(matched,oracles),plain_comparison=comparative(control),by_seed=by_seed,
         diagnostics=diagnostics,time_saving_subset=subset,oracles=oracles))
    print("Verified",len(rows),"episodes,",len(pairs),"primary pairs",flush=True)

if __name__=="__main__":
    main()
