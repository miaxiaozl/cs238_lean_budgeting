"""Repeat the largest observed batch saving for a lemma used in a live run."""
import random
from statistics import median

from trial import CONFIG, HERE, Panel, read, session, strong
from common import dump
from panel import catalogue
from posthoc import measure


def main():
    tables = read(HERE/"summary.json")["route_costs"]
    used = {(c["case"].split("_")[0],c["hub"]) for c in tables if c["used"]}
    eligible = [c for c in tables if (c["case"].split("_")[0],c["hub"]) in used and
                c["comparable_maximal"] and len(c["targets"])>1 and c["all_direct"]]
    chosen = max(eligible,key=lambda c:c["median_paired_saving_s"])
    pid = int(chosen["case"].split("_")[0][1:])
    hub = chosen["hub"]
    live = [c for c in tables if c["used"] and c["case"].startswith(f"p{pid}_") and c["hub"]==hub]
    cases = {c["case"]:c for c in [chosen,*live]}
    out = HERE/"route_confirmation"
    out.mkdir(exist_ok=True)
    laws = catalogue()
    panel = Panel(CONFIG["panels"][pid],laws)
    source, = panel.p["sources"]
    lean = session()
    try:
        lean.begin(panel.prelude)
        base = lean.env
        for rep in range(10):
            order = list(cases)
            random.Random(7309+rep).shuffle(order)
            for key in order:
                path = out/(key+".json")
                rows = read(path) if path.exists() else []
                if any(r["repeat"]==rep for r in rows):
                    continue
                targets = [panel.edges[t] for t in cases[key]["targets"]]
                direct = [(t,"prove",[]) for t in targets]
                through = [((source,hub),"prove",[])] + [((hub,t[1]),"prove",[(t,hub)]) for t in targets]
                row = dict(repeat=rep)
                arms = ("direct","through") if (rep+len(targets))%2==0 else ("through","direct")
                for arm in arms:
                    results=measure(lean,base,panel,laws,strong,direct if arm=="direct" else through)
                    assert all(a["ok"] for a in results["actions"])
                    row[arm]=results["total_s"]
                rows.append(row)
                dump(path,rows)
    finally:
        lean.close()
    report={}
    for key,case in cases.items():
        rows=read(out/(key+".json"))
        assert sorted(r["repeat"] for r in rows)==list(range(10))
        savings=[r["direct"]-r["through"] for r in rows]
        report[key]=dict(targets=case["targets"],hub=hub,wins=sum(s>0 for s in savings),
                         median_paired_saving_s=median(savings),direct_s=median(r["direct"] for r in rows),
                         through_s=median(r["through"] for r in rows))
    dump(HERE/"route_confirmation.json",report)
    print(report)


if __name__=="__main__":
    main()
