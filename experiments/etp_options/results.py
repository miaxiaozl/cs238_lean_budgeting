"""Score paired cold returns, timing after startup, early commitments and opportunity."""
from statistics import median
from calibrate import CONFIG, fit
from split import HERE, METHODS, read
from common import Panel, dump, sid
from options import Batch, make
from panel import catalogue
from run_options import early,win

def episodes(folder,labels):
    rows=[]
    for f in sorted((HERE/folder).glob("p*.json")):
        r=read(f)
        p=CONFIG["panels"][r["panel"]]
        premise,=p["sources"]
        targets={sid((premise,t)) for t in p["destinations"]}
        ref=read(HERE/"audit"/f"p{p['panel']}.json")
        facts,earned,attempted={},{},set()
        for action in r["attempts"]:
            k,d=action["k"],action["dir"]
            assert (k,d) not in attempted and k not in facts
            attempted.add((k,d))
            assert action["cert"]==(ref["facts"].get(k)==d)
            if not action["cert"]:
                assert not action["derived"]
                continue
            assert labels[k]==(d=="prove")
            facts[k]=d
            new=[k] if k in targets else []
            for t,h in action["derived"].items():
                s,b=map(int,t.split("_"))
                assert labels[t] and t not in facts and h in ref["routes"][t]
                assert facts[sid((s,h))]==facts[sid((h,b))]=="prove"
                facts[t]="prove"
                new.append(t)
            assert action["credit"]==(action["at_s"]<=CONFIG["cold_budget_s"])
            if action["credit"]:
                earn={t:action["at_s"] for t in new}
                assert not earned.keys() & earn.keys()
                earned.update(earn)
        assert earned==r["achieved"]
        for j,decision in enumerate(r["decisions"]):
            group=[a for a in r["attempts"] if a["decision"]==j]
            via=[t for a in group if a["credit"] for t in a["derived"]]
            assert decision["derived"]==via
            if decision["kind"]=="option" and group and group[0]["k"]==decision["action"] and not group[0]["cert"]:
                assert len(group)==1
        rows.append(r)
    return rows

def performance(rows):
    out={}
    for m in METHODS:
        group=[r for r in rows if r["method"]==m]
        if not group:
            continue
        decisions=[d for r in group for d in r["decisions"]]
        options=[d for d in decisions if d["kind"]=="option"]
        firsts=[d for r in group for d in early(r)]
        out[m]=dict(episodes=len(group),certs=sum(len(r["achieved"]) for r in group),
             distinct=len(set().union(*(r["achieved"].keys() for r in group))),
             full=sum(len(r["achieved"])==8 for r in group),
             seconds_total=sum(r["return_s"] for r in group),median_return=median(r["return_s"] for r in group),
             median_warm=median(r["return_s"]-r["setup_s"] for r in group),
             median_plan=median(sum(d["choice_s"] for d in r["decisions"]) for r in group),
             mean_plan=sum(d["choice_s"] for d in decisions)/len(group),
             decisions=len(decisions),fallbacks=sum(bool(d.get("fallback")) for d in decisions),
             option_calls=len(options),first_choice_option=sum(r["decisions"][0]["kind"]=="option" for r in group if r["decisions"]),
             options_with_any=sum(bool(d["derived"]) for d in options),
             early_attempt_episodes=sum(any(d["kind"]=="option" and d["targets_before"]<=1 for d in r["decisions"][:2]) for r in group),
             early_multi_episodes=sum(bool(early(r)) for r in group),
             early_multi_tree_episodes=sum(any(not d.get("fallback") for d in early(r)) for r in group) if m.startswith("pomcp") else None,
             distinct_option_targets=len({t for d in options for t in d["derived"]}),
             early_sets=[dict(panel=r["panel"],rep=r["rep"],gate=d["action"],targets=d["derived"],fallback=d.get("fallback"))
                         for r in group for d in early(r)])
    return out

def compare(rows,baseline,model="pomcp_option"):
    by_key={(r["panel"],r["rep"],r["method"]):r for r in rows}
    pairs=[]
    for (n,rep,m),a in by_key.items():
        if m!=model:
            continue
        g=by_key[n,rep,baseline]
        targets=g["achieved"].keys()
        enough=targets<=a["achieved"].keys()
        last=max((a["achieved"][t] for t in targets),default=None) if enough else None
        gt=max(g["achieved"].values(),default=None)
        delta=a["return_s"]-g["return_s"]
        warm_delta=delta-a["setup_s"]+g["setup_s"]
        pairs.append(dict(panel=n,rep=rep,ours=len(a["achieved"]),baseline=len(targets),
             same_set=a["achieved"].keys()==targets,positive_superset=bool(targets) and enough,
             last_diff=last-gt if last is not None else None,return_diff=delta,warm_diff=warm_delta,
             strict=win(a,g),early_tree=model.startswith("pomcp") and any(not d.get("fallback") for d in early(a))))
    return dict(pairs=pairs,n=len(pairs),same=sum(p["same_set"] for p in pairs),
        lower=sum(p["ours"]<p["baseline"] for p in pairs),higher=sum(p["ours"]>p["baseline"] for p in pairs),
        nonempty=sum(p["baseline"]>0 for p in pairs),positive_superset=sum(p["positive_superset"] for p in pairs),
        faster_positive_return=sum(p["positive_superset"] and p["return_diff"]<0 for p in pairs),
        strict=sum(p["strict"] for p in pairs),strict_early=sum(p["strict"] and p["early_tree"] for p in pairs))

def main():
    audit=HERE/"audit"
    labels=read(audit/"published.json")["labels"]
    rows=episodes("runs",labels)
    conf=episodes("confirm",labels)
    selected=read(HERE/"confirm/selected.json")
    assert len(rows)==64 and len(conf)==16*len(selected)
    def stats(records):
        pairs={m:compare(records,m) for m in METHODS if m!="pomcp_option"}
        pairs["option_vs_atomic_greedy"]=compare(records,"greedy_atomic","greedy_option")
        return dict(policies=performance(records),comparisons=pairs)
    by_panel=[]
    laws=catalogue()
    calibration=fit()
    for p in CONFIG["panels"][4:]:
        ref=read(audit/f"p{p['panel']}.json")
        via=ref["routes"]
        panel=Panel(p,laws)
        policy=make("greedy_option",panel,calibration,0)
        menu=policy.menu(panel.actions,policy.beliefs)
        incoming=[r["decisions"][0] for r in rows+conf if r["panel"]==p["panel"] and r["method"]=="pomcp_option"]
        by_panel.append(dict(panel=p["panel"],source=p["sources"][0],true=sum(labels[t] for t in via),
            valid=sum(bool(h) for h in ref["valid"].values()), via=sum(bool(h) for h in via.values()),
            direct=sum(ref["facts"].get(t)=="prove" for t in via),
            initial_option_scores={a.statement_id:policy.score(a,policy.beliefs,"seconds") for a in menu if isinstance(a,Batch)},
            initial_direct_score=policy.score(menu[0],policy.beliefs,"seconds"),
            first_decision_simulations=[d["sims"] for d in incoming],
            exclusively_via=sum(bool(h) and t not in ref["facts"] for t,h in via.items())))
    route_costs=[]
    for f in sorted(audit.glob("p*_h*.json")):
        data=read(f)
        assert len(data["pairs"])==6
        complete=all(a["ok"] for pair in data["pairs"] for a in pair["direct"]["actions"])
        direct=[pair["direct"]["total_s"] for pair in data["pairs"]]
        via=[pair["via"]["total_s"] for pair in data["pairs"]]
        route_costs.append(dict(case=f.stem,targets=data["targets"],direct_complete=complete,
                 direct_s=median(direct),via_s=median(via),wins=sum(v<d for v,d in zip(via,direct)) if complete else None))
    dump(HERE/"summary.json",dict(primary=stats(rows),selected=selected,confirmation=stats(conf) if conf else None,
                                  by_panel=by_panel,route_costs=route_costs))

if __name__=="__main__":
    main()
