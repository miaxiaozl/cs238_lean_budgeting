"""Cross-check every credited verdict and summarize matched policy and route timings."""
import json
import re
from collections import Counter
from statistics import median, mean
from design import HERE
from bench import CONFIG
from common import dump,sid


def read(p):
    return json.loads(p.read_text())


def main():
    audit=HERE/"audit"
    labels=read(audit/"published.json")["labels"]
    worker_stats={}
    metrics={}
    routes={}
    episodes={}
    old_ids=set(CONFIG["endpoints_excluded"])
    seen=set()
    for p in CONFIG["panels"]:
        endpoints=set(p["sources"]+p["destinations"])
        assert not endpoints & (old_ids|seen)
        seen.update(endpoints)
    for w in CONFIG["workers"]:
        totals=Counter()
        for p in CONFIG["panels"]:
            if p["split"]!="test":
                continue
            n=p["panel"]
            targets={sid((a,b)) for a in p["sources"] for b in p["destinations"]}
            true_routes={t for t in targets if any(labels[sid((int(t.split('_')[0]),m))] and
                        labels[sid((m,int(t.split('_')[1])))] for m in p["hubs"])}
            ref=read(audit/f"p{n}_{w}.json")
            direct=targets & ref["facts"].keys()
            via=set(ref["paths"])
            assert via<=true_routes
            totals.update(dict(total=len(targets),truth=sum(labels[k] for k in targets),direct=len(direct),
                               direct_positive=sum(labels[k] for k in direct),published_routes=len(true_routes),
                               via_targets=len(via),via_options=sum(map(len,ref["paths"].values())),
                               exclusively_via=len(via-direct),reachable=len(direct|via)))
            for r in range(2):
                for m in CONFIG["methods"]:
                    stem=f"p{n}_r{r}_{w}_{m}"
                    row=read(HERE/"runs"/(stem+".json"))
                    assert row["worker"]==w and row["repeat"]==r
                    achieved={}
                    adjusted={}
                    cumulative_choice=0.0
                    via_used=[]
                    facts=set()
                    for s in row["trace"]:
                        cumulative_choice += s["choose_s"]
                        if s.get("status")!="certified":
                            continue
                        k=s["choice"]["statement_id"]
                        direction=s["choice"]["direction"]
                        assert ref["facts"][k]==direction and labels[k]==(direction=="prove")
                        if not s["credit"]:
                            continue
                        facts.add(k)
                        if k in targets:
                            assert k not in achieved
                            achieved[k]=s["elapsed_s"]
                            adjusted[k]=s["elapsed_s"]-cumulative_choice
                        for t,h in s["derived"].items():
                            a,b=map(int,t.split("_"))
                            assert sid((a,h)) in facts and sid((h,b)) in facts and t not in achieved
                            assert labels[t] and h in ref["paths"][t]
                            achieved[t]=s["elapsed_s"]
                            adjusted[t]=s["elapsed_s"]-cumulative_choice
                            via_used.append(dict(target=t,hub=h,seconds=s["elapsed_s"]))
                    ordered=sorted(achieved.values())
                    episodes[w,m,n,r]=dict(count=len(ordered),ordered=ordered,adjusted=sorted(adjusted.values()),certs=achieved,uses=via_used,
                       planning=sum(s["choose_s"] for s in row["trace"]),tools=sum(s.get("tool_s",0) for s in row["trace"]),
                       overruns=sum(s.get("kind")=="search" and not s["credit"] for s in row["trace"]),
                       failed=sum(s.get("status")=="failed" for s in row["trace"]),
                       aux=sum(s.get("auxiliary",False) for s in row["trace"]),
                       fallback=sum(bool(s.get("fallback")) for s in row["trace"]))
        worker_stats[w]=totals
        for m in CONFIG["methods"]:
            rows=[];times=[];adjusted_pairs=[];compare=Counter();used={};earlier=[]
            for n in range(4,12):
                for r in range(2):
                    row=episodes[w,m,n,r];g=episodes[w,"greedy",n,r]
                    rows.append(row)
                    if row["uses"]:
                        used[f"p{n}_r{r}"]=row["uses"]
                    if row["count"]>g["count"]:
                        compare["more"]+=1
                    elif row["count"]==g["count"]:
                        compare["tie"]+=1
                    else:
                        compare["fewer"]+=1
                    if not g["count"]:
                        compare["zero_greedy"]+=1
                    elif row["count"]<g["count"]:
                        compare["did_not_match"]+=1
                    else:
                        t=row["ordered"][g["count"]-1];t0=g["ordered"][-1]
                        times.append((t,t0))
                        adjusted_pairs.append((row["adjusted"][g["count"]-1],g["adjusted"][-1]))
                        if t<t0:
                            earlier.append(f"p{n}_r{r}")
                        compare["earlier" if t<t0 else "later" if t>t0 else "equal_time"]+=1
            metrics[f"{w}_{m}"]=dict(by_budget={b:sum(sum(t<=b for t in x['ordered']) for x in rows) for b in (1,3,8)},
                 distinct=len({k for x in rows for k in x["certs"]}),uses=used,uses_n=sum(len(x["uses"]) for x in rows),
                 distinct_uses=len({v["target"] for x in rows for v in x["uses"]}),compare=compare,
                 earlier_episodes=earlier,
                 fixed_sequence_without_choice=dict(earlier=sum(x<y for x,y in adjusted_pairs),matches=len(adjusted_pairs),
                           median_self=median(x for x,y in adjusted_pairs),median_greedy=median(y for x,y in adjusted_pairs)),
                 median_match_s=median(x[0] for x in times) if times else None,
                 median_greedy_match_s=median(x[1] for x in times) if times else None,
                 mean_planning_s=mean(x["planning"] for x in rows),mean_tool_s=mean(x["tools"] for x in rows),
                 mean_auc=mean(sum(8-t for t in x["ordered"])/8 for x in rows),
                 overrun_calls=sum(x["overruns"] for x in rows),failed=sum(x["failed"] for x in rows),
                 aux=sum(x["aux"] for x in rows),fallback=sum(x["fallback"] for x in rows))
    for key in ("single","batch"):
        matched={};only=[]
        for f in sorted(audit.glob(f"p*_{key}_*.json")):
            d=read(f);times={m:sorted((r for r in d["rows"] if r["method"]==m),key=lambda r:r["repeat"]) for m in ("direct","through")}
            assert all(len(rr)==3 and [r["repeat"] for r in rr]==[0,1,2] for rr in times.values())
            assert all(all(a["ok"] for a in r["actions"]) for r in times["through"])
            if not all(all(a["ok"] for a in r["actions"]) for r in times["direct"]):
                only.append(f.stem)
                continue
            dt=[r["total_s"] for r in times["direct"]];vt=[r["total_s"] for r in times["through"]]
            matched[f.stem]=dict(direct=median(dt),through=median(vt),faster_pairs=sum(v<d for v,d in zip(vt,dt)),
                                 targets=d["targets"],hub=d["hub"])
        routes[key]=dict(matched=len(matched),via_only=only,
            cheaper_median=sum(r["through"]<r["direct"] for r in matched.values()),
            all_three=sum(r["faster_pairs"]==3 for r in matched.values()),cases=matched)
    # The direct greedy proofs are already checked and saved. Read their bodies to
    # identify when the prover derived universal equality inside a direct action.
    collapse = set()
    for source in (HERE / "runs").glob("*_strong_greedy.lean"):
        for target, body in re.findall(r"^theorem c(\d+_\d+)_prove\b(.*?)^#print axioms",
                                      source.read_text(), re.MULTILINE | re.DOTALL):
            if "have collapse : ∀ p q : A, p = q" in body:
                collapse.add(target)
    viable = {target for case in routes["single"]["cases"].values() for target in case["targets"]}
    shares = {"direct": [], "through": []}
    for path in audit.glob("p*_single_*.json"):
        for row in read(path)["rows"]:
            checked = sum(action["check_s"] for action in row["actions"])
            shares[row["method"]].append(checked / row["total_s"])
    mechanism = dict(viable_with_direct_universal_equality=sorted(viable & collapse),
                     median_lean_check_share={k: median(v) for k, v in shares.items()})
    dump(HERE/"summary.json",dict(worker_stats=worker_stats,metrics=metrics,routes=routes,mechanism=mechanism))


if __name__=="__main__":
    main()
