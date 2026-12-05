"""Reuse the prior live evaluator with an explicitly bound proof worker."""
import argparse
import json
import random
import statistics
from dataclasses import asdict
from time import perf_counter
from unittest.mock import patch

from design import HERE, PREVIOUS
from common import Panel, ROOT, dump, hashes, session
from panel import catalogue
import evaluate as previous
from workers import certify as original, name
from worker import strong

CONFIG = json.loads((HERE/"design.json").read_text())
WORKERS = {"strong": strong, "original": original}


def develop(laws):
    out = HERE/"dev"
    out.mkdir(exist_ok=True)
    lean = session()
    try:
        for p in CONFIG["panels"][:4]:
            panel = Panel(p,laws)
            table = {s.id:s for s in panel.statements}
            for mode,worker in WORKERS.items():
                path = out/f"p{p['panel']}_{mode}.json"
                if path.exists():
                    continue
                lean.begin(panel.prelude)
                rows = []
                for a in panel.actions:
                    edge = panel.edges[a.statement_id]
                    start = perf_counter()
                    proof = worker(laws,edge,a.direction)
                    if proof:
                        lean.check(proof,[name(edge,a.direction)])
                    rows.append(dict(statement_id=a.statement_id,statement=asdict(table[a.statement_id]),direction=a.direction,
                                     settings={"tactic":a.tactic},verification=dict(status="certified" if proof else "failed",
                                     proof_s=perf_counter()-start,error_category=None if proof else "exhausted")))
                dump(path,rows)
                print(path.name,sum(r["verification"]["status"]=="certified" for r in rows),flush=True)
    finally:
        lean.close()


def models(mode):
    rows=[r for p in sorted((HERE/"dev").glob(f"p*_{mode}.json")) for r in json.loads(p.read_text())]
    assert len(rows)==88
    return previous.fit_model(rows), statistics.median(r["verification"]["proof_s"] for r in rows
                                                if r["direction"]=="prove" and r["verification"]["status"]=="certified")


def run(laws, smoke):
    out=HERE/("smoke" if smoke else "runs")
    out.mkdir(exist_ok=True)
    files=[HERE/p for p in ("design.py","design.json","worker.py","completion.py","bench.py")]
    files+=sorted((HERE/"dev").glob("*.json"))
    files += [PREVIOUS/p for p in ("design.json","panel.py","common.py","workers.py","policies.py","evaluate.py","equations.txt")]
    files += [ROOT/"src/lean_budgeting"/p for p in ("pomcp.py","pomdp_model.py","allocation.py","session.py")]
    files += [HERE.parent/"lemma_reuse/run.py"]
    lock=out/"manifest.json"
    manifest=dict(hashes=hashes(files), primary_s=CONFIG["primary_s"],repeats=CONFIG["repeats"])
    if lock.exists() and json.loads(lock.read_text())!=manifest:
        raise ValueError("Manifest differs; use a new run directory.")
    dump(lock,manifest)
    fits={m:models(m) for m in WORKERS}
    lean=session()
    try:
        for p in CONFIG["panels"]:
            if (p["panel"]!=0 if smoke else p["split"]!="test"):
                continue
            panel=Panel(p,laws)
            order=[(w,m) for w in WORKERS for m in CONFIG["methods"]]
            random.Random(700+p["panel"]).shuffle(order)
            reps=1 if smoke else CONFIG["repeats"]
            if all((out/f"p{p['panel']}_r{r}_{w}_{m}.json").exists() for w,m in order for r in range(reps)):
                continue
            lean.begin(panel.prelude)
            base=lean.env
            for r in range(reps):
                for w,m in (order if r==0 else order[::-1]):
                    stem=f"p{p['panel']}_r{r}_{w}_{m}"
                    path=out/(stem+".json")
                    if path.exists():
                        continue
                    # Isolate the only worker hook in the frozen prior benchmark. The
                    # context is serial; the original binding is restored after each call.
                    with patch.object(previous,"certify",WORKERS[w]):
                        row,src=previous.run(m,panel,laws,lean,base,*fits[w],32700+p["panel"]*10+r,
                                            3 if smoke else CONFIG["primary_s"])
                    row.update(worker=w,repeat=r)
                    (out/(stem+".lean")).write_text(src)
                    dump(path,row)
                    print(stem,round(row["wall_s"],2),flush=True)
    finally:
        lean.close()


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("phase",choices=["dev","smoke","test"])
    task=cli.parse_args().phase
    laws=catalogue()
    if task=="dev":
        develop(laws)
    else:
        run(laws,task=="smoke")
