"""Measure the original worker on disjoint development panels, then fit the midpoint model."""
from dataclasses import asdict
from statistics import median
from time import perf_counter
from split import HERE, OLD, STRONG, SHARED, read
from common import Panel, ROOT, dump, hashes, session
from evaluate import fit_model
from panel import catalogue
from worker import strong
from workers import name

CONFIG=read(HERE/"design.json")
BASE_FILES = [HERE/f for f in ("split.py","design.json","calibrate.py")]
BASE_FILES += [SHARED/"shared_set.py", SHARED/"design.json", STRONG/"design.json", STRONG/"design.py",
               STRONG/"worker.py", STRONG/"completion.py", HERE.parent/"lemma_reuse/run.py"]
BASE_FILES += [OLD/f for f in ("panel.py","common.py","workers.py","policies.py","evaluate.py","equations.txt","design.json")]
BASE_FILES += [ROOT/"src/lean_budgeting"/f for f in ("allocation.py","pomcp.py","pomdp_model.py","session.py","verifier.py","schema.py")]

def lock(directory, files):
    directory.mkdir(exist_ok=True)
    path=directory/"manifest.json"
    current=hashes(files)
    if path.exists() and read(path)!=current:
        raise ValueError(f"Inputs changed for {directory}")
    dump(path,current)

def train():
    out=HERE/"dev"
    lock(out,BASE_FILES)
    laws=catalogue()
    lean=session()
    try:
        for p in CONFIG["panels"][:4]:
            path=out/f"p{p['panel']}.json"
            if path.exists():
                continue
            panel=Panel(p,laws)
            table={s.id:asdict(s) for s in panel.statements}
            lean.begin(panel.prelude)
            base=lean.env
            rows=[]
            for a in panel.actions:
                lean.env=base
                k=a.statement_id
                start=perf_counter()
                proof=strong(laws,panel.edges[k],a.direction)
                if proof:
                    lean.check(proof,[name(panel.edges[k],a.direction)])
                rows.append(dict(statement_id=k,statement=table[k],direction=a.direction,settings={"tactic":a.tactic},
                            verification=dict(status="certified" if proof else "failed",proof_s=perf_counter()-start,
                                              error_category=None if proof else "exhausted")))
            dump(path,rows)
    finally:
        lean.close()

def fit():
    tables=sorted((HERE/"dev").glob("p*.json"))
    assert len(tables)==4
    rows=[r for f in tables for r in read(f)]
    assert len(rows)==172
    return fit_model(rows), median(r["verification"]["proof_s"] for r in rows
                              if r["direction"]=="prove" and r["verification"]["status"]=="certified")

if __name__=="__main__":
    train()
