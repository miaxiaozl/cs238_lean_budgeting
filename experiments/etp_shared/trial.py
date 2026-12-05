"""Run the frozen worker and policies on the nontrivial shared-premise split."""
import argparse
import json
import random
from dataclasses import asdict
from statistics import median
from time import perf_counter
from unittest.mock import patch

from shared_set import HERE, OLD, STRONG, Index
from common import Panel, ROOT, dump, hashes, session
from evaluate import fit_model
import evaluate
from worker import strong
from workers import name

CONFIG = json.loads((HERE / "design.json").read_text())
ENDPOINTS = {i for p in CONFIG["panels"] for i in p["sources"] + p["destinations"]}


def read(path):
    return json.loads(path.read_text())


def manifest(folder, with_fit):
    folder.mkdir(exist_ok=True)
    paths = [HERE / f for f in ("shared_set.py", "design.json", "trial.py")]
    paths.extend(STRONG / f for f in ("design.py", "worker.py", "completion.py", "design.json"))
    paths.extend(OLD / f for f in ("common.py", "evaluate.py", "panel.py", "policies.py", "workers.py", "equations.txt", "design.json"))
    paths.extend(ROOT / "src/lean_budgeting" / f for f in ("allocation.py", "pomdp_model.py", "pomcp.py", "session.py", "verifier.py", "schema.py"))
    paths.append(HERE.parent / "lemma_reuse/run.py")
    if with_fit:
        paths.extend(sorted((HERE / "dev").glob("p*.json")))
    current = hashes(paths)
    lock = folder / "manifest.json"
    if lock.exists() and read(lock) != current:
        raise ValueError("Frozen inputs changed")
    dump(lock, current)


def train(index):
    out = HERE / "dev"
    manifest(out, False)
    lean = session()
    try:
        for p in CONFIG["panels"]:
            if p["split"] != "dev":
                continue
            path = out / f"p{p['panel']}.json"
            if path.exists():
                continue
            panel = Panel(p, index.laws)
            lean.begin(panel.prelude)
            statements = {s.id: asdict(s) for s in panel.statements}
            rows = []
            for a in panel.actions:
                start = perf_counter()
                edge = panel.edges[a.statement_id]
                proof = strong(index.laws, edge, a.direction)
                if proof:
                    lean.check(proof, [name(edge, a.direction)])
                rows.append(dict(statement_id=a.statement_id, statement=statements[a.statement_id],
                                 direction=a.direction, settings={"tactic": a.tactic},
                                 verification=dict(status="certified" if proof else "failed",
                                                   error_category=None if proof else "exhausted",
                                                   proof_s=perf_counter()-start)))
            dump(path, rows)
    finally:
        lean.close()


def fit():
    files = sorted((HERE / "dev").glob("p*.json"))
    assert len(files) == 4
    rows = [r for f in files for r in read(f)]
    return fit_model(rows), median(r["verification"]["proof_s"] for r in rows
                                  if r["direction"] == "prove" and r["verification"]["status"] == "certified")


def run_one(index, p, method, calibration, seed, rep, out):
    stem = f"p{p['panel']}_r{rep}_{method}"
    dest = out / (stem + ".json")
    source = out / (stem + ".lean")
    if dest.exists():
        assert source.is_file()
        return
    start = perf_counter()
    hubs = index.propose(p, ENDPOINTS)
    assert hubs == p["hubs"]
    panel = Panel(dict(p, hubs=hubs), index.laws)
    if method == "midpoint_direct":
        panel.actions = [a for a in panel.actions if a.statement_id in panel.legs]
    lean = session()
    try:
        lean.begin(panel.prelude)
        ready = perf_counter() - start
        with patch.object(evaluate, "certify", strong):
            row, src = evaluate.run("midpoint" if method == "midpoint_direct" else method, panel,
                                    index.laws, lean, lean.env, *calibration, seed,
                                    max(0, CONFIG["cold_budget_s"]-ready))
        returned = perf_counter() - start
    finally:
        lean.close()
    row.update(method=method, repeat=rep, setup_s=ready, returned_s=returned,
               closed_s=perf_counter()-start, cold_budget_s=CONFIG["cold_budget_s"])
    source.write_text(src)
    dump(dest, row)
    print(stem, round(returned, 2), flush=True)


def selected_for_confirmation(out):
    def info(row):
        got, via, completion = set(), set(), 0.
        for a in row["trace"]:
            if a.get("credit") and a["status"] == "certified":
                new = set(a["derived"])
                via |= new
                if not a["auxiliary"]:
                    new.add(a["choice"]["statement_id"])
                if new:
                    completion = row["setup_s"] + a["elapsed_s"]
                    got |= new
        return got, via, completion
    panels = set()
    for p in CONFIG["panels"][4:]:
        for rep in range(CONFIG["repeats"]):
            prefix = out / f"p{p['panel']}_r{rep}"
            g = read(prefix.with_name(prefix.name + "_greedy.json"))
            m = read(prefix.with_name(prefix.name + "_midpoint.json"))
            gc, _, gt = info(g)
            mc, via, mt = info(m)
            if via and len(mc) >= len(gc) and (m["returned_s"] < g["returned_s"] or mt < gt):
                panels.add(p["panel"])
    return panels


def run(index, phase):
    calibration = fit()
    out = HERE / phase
    manifest(out, True)
    panels = CONFIG["panels"][:1] if phase == "smoke" else CONFIG["panels"][4:]
    repeats = range(1) if phase == "smoke" else range(2)
    methods = CONFIG["methods"]
    if phase == "confirm":
        chosen = selected_for_confirmation(HERE / "runs")
        panels = [p for p in panels if p["panel"] in chosen]
        methods = ["greedy", "midpoint", "midpoint_direct"]
        repeats = range(2, 6)
        dump(out / "selected.json", sorted(chosen))
    for p in panels:
        order = list(methods)
        random.Random(7137+p["panel"]).shuffle(order)
        for r in repeats:
            for method in order if r % 2 == 0 else reversed(order):
                run_one(index, p, method, calibration, 65420+p["panel"]*10+r, r, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("phase", choices=["dev", "smoke", "runs", "confirm"])
    args = parser.parse_args()
    t0 = perf_counter()
    index = Index()
    print("Static catalogue index (seconds)", round(perf_counter()-t0, 3), flush=True)
    if args.phase == "dev":
        train(index)
    else:
        run(index, args.phase)
