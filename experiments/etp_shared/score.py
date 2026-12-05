"""Verify certificate traces against the release and summarize paired observations."""
from collections import Counter
from statistics import median

from trial import CONFIG, HERE, read
from common import dump, sid


def extract(path, labels):
    row = read(path)
    panel = CONFIG["panels"][row["panel"]]
    premise, = panel["sources"]
    targets = {sid((premise,b)) for b in panel["destinations"]}
    checker = read(HERE / "audit" / f"p{row['panel']}.json")
    times, proofs, facts = {}, {}, {}
    for step in row["trace"]:
        if step.get("status") != "certified":
            continue
        k, direction = (step["choice"][s] for s in ("statement_id","direction"))
        assert checker["facts"][k] == direction and labels[k] == (direction == "prove")
        if not step["credit"]:
            continue
        elapsed = row["setup_s"] + step["elapsed_s"]
        assert elapsed <= CONFIG["cold_budget_s"] + 1e-7
        facts[k] = direction
        if k in targets:
            assert k not in times
            times[k] = elapsed
        for t,hub in step["derived"].items():
            assert t in targets and labels[t] and t not in times and hub in checker["proven_routes"][t]
            assert facts[sid((premise,hub))] == facts[sid((hub,int(t.split("_")[1])))] == "prove"
            times[t], proofs[t] = elapsed, hub
    return dict(panel=row["panel"], rep=row["repeat"], method=row["method"], return_s=row["returned_s"],
                times=times, via=proofs, planning_s=sum(s["choose_s"] for s in row["trace"]),
                setup_s=row["setup_s"], worker_s=sum(s.get("tool_s",0) for s in row["trace"]),
                fallbacks=sum(bool(s.get("fallback")) for s in row["trace"]))


def compare(rows, method):
    index = {(r["panel"],r["rep"],r["method"]):r for r in rows}
    pairs = []
    for p,r,m in sorted(index):
        if m != method:
            continue
        g, a = index[p,r,"greedy"], index[p,r,m]
        count = len(g["times"])
        match = sorted(a["times"].values())[count-1] if 0<count<=len(a["times"]) else None
        done_same = max((a["times"][k] for k in g["times"]), default=None) if g["times"].keys() <= a["times"].keys() else None
        pairs.append(dict(panel=p, rep=r, greedy=count, policy=len(a["times"]), same_set=set(g["times"])==set(a["times"]),
                          greedy_final_s=max(g["times"].values(), default=None), match_s=match,
                          same_greedy_targets_s=done_same,
                          greedy_setup_s=g["setup_s"], policy_setup_s=a["setup_s"],
                          greedy_return_s=g["return_s"], policy_return_s=a["return_s"], via=a["via"]))
    matched = [p for p in pairs if p["match_s"] is not None]
    identical_work=[p for p in pairs if p["same_greedy_targets_s"] is not None]
    return dict(pairs=pairs, matched=len(matched), reached_same_targets=len(identical_work),
                earlier_same_targets=sum(p["same_greedy_targets_s"]<p["greedy_final_s"] for p in identical_work),
                earlier_same_targets_without_setup=sum(
                    p["same_greedy_targets_s"]-p["policy_setup_s"] < p["greedy_final_s"]-p["greedy_setup_s"]
                    for p in identical_work),
                earlier_to_match=sum(p["match_s"]<p["greedy_final_s"] for p in matched),
                same_set=sum(p["same_set"] for p in pairs),
                more=sum(p["policy"]>p["greedy"] for p in pairs), fewer=sum(p["policy"]<p["greedy"] for p in pairs),
                earlier_return_at_equal_or_better_count=sum(p["policy"]>=p["greedy"] and p["policy_return_s"]<p["greedy_return_s"] for p in pairs),
                full_earlier=sum(p["policy"]==p["greedy"]==8 and p["match_s"]<p["greedy_final_s"] for p in pairs),
                both_full=sum(p["policy"]==p["greedy"]==8 for p in pairs),
                median_match_s=median(p["match_s"] for p in matched) if matched else None,
                median_greedy_final_s=median(p["greedy_final_s"] for p in matched) if matched else None)


def main():
    audit = HERE / "audit"
    labels = read(audit / "published.json")["labels"]
    runs = [extract(f,labels) for f in sorted((HERE/"runs").glob("p*.json"))]
    assert len(runs)==48
    report = {}
    panel_stats={}
    for p in CONFIG["panels"][4:]:
        n = p["panel"]
        result = read(audit / f"p{n}.json")
        candidates = result["valid_routes"]
        viable = result["proven_routes"]
        panel_stats[n]=dict(true=sum(labels[t] for t in candidates), targets=len(candidates),
                            valid=sum(bool(h) for h in candidates.values()),
                            reachable_via=sum(bool(h) for h in viable.values()),
                            routes=sum(len(h) for h in viable.values()),
                            direct_proofs=sum(result["facts"].get(t)=="prove" for t in candidates),
                            direct_disproofs=sum(result["facts"].get(t)=="disprove" for t in candidates),
                            via_only=sum(bool(h) and t not in result["facts"] for t,h in viable.items()))
    report["by_panel"]=panel_stats
    report["opportunities"]=dict(sum((Counter(v) for v in panel_stats.values()),Counter()))
    report["policies"]={}
    for m in CONFIG["methods"]:
        rows = [r for r in runs if r["method"]==m]
        report["policies"][m]=dict(episodes=len(rows), certificates=sum(len(r["times"]) for r in rows),
            distinct=len(set().union(*(set(r["times"]) for r in rows))),
            via=sum(len(r["via"]) for r in rows), distinct_via=len(set().union(*(set(r["via"]) for r in rows))),
            via_in_episodes=sum(bool(r["via"]) for r in rows),
            full=sum(len(r["times"])==8 for r in rows),sum_return_s=sum(r["return_s"] for r in rows),
            median_return_s=median(r["return_s"] for r in rows),
            median_setup_s=median(r["setup_s"] for r in rows),median_worker_s=median(r["worker_s"] for r in rows),
            median_planning_s=median(r["planning_s"] for r in rows),fallbacks=sum(r["fallbacks"] for r in rows))
    report["paired"]={m:compare(runs,m) for m in CONFIG["methods"] if m!="greedy"}
    confirmation=[extract(f,labels) for f in sorted((HERE/"confirm").glob("p*.json"))]
    report["confirmed_panels"]=read(HERE/"confirm/selected.json")
    assert len(confirmation)==12*len(report["confirmed_panels"])
    report["confirmation"]={m:compare(confirmation,m) for m in ("midpoint","midpoint_direct")} if confirmation else {}
    costs = []
    for f in sorted(audit.glob("p*_hub*.json")):
        d=read(f)
        pairs=d["pairs"]
        assert len(pairs)==6 and {r["repeat"] for r in pairs}==set(range(6))
        direct_ok=all(a["ok"] for r in pairs for a in r["direct"]["actions"])
        assert all(a["ok"] for r in pairs for a in r["through"]["actions"])
        dt=[r["direct"]["total_s"] for r in pairs]
        vt=[r["through"]["total_s"] for r in pairs]
        savings=[a-b for a,b in zip(dt,vt)]
        costs.append(dict(case=f.stem,targets=d["targets"],hub=d["hub"], used=d["used_in_run"],
                          maximal=d["all_viable"], comparable_maximal=d["all_direct_comparable"],
                          all_direct=direct_ok, direct_s=median(dt), via_s=median(vt),
                          wins=sum(s>0 for s in savings) if direct_ok else None,
                          median_paired_saving_s=median(savings) if direct_ok else None))
    report["route_costs"]=costs
    report["live_episodes"]=runs
    dump(HERE/"summary.json",report)


if __name__=="__main__":
    main()
