"""Uniform endpoint draw and serial, resumable execution of the two frozen policies."""
import argparse
import fcntl
import hashlib
import json
import os
import random
import sys
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SCORER = HERE.parent / "etp_scorer"
sys.path.insert(0, str(SCORER))
import run_scored
from common import ROOT, dump, hashes
from study import Index, SCORED, read

DRAW_SEED = 2381210
SEEDS = [38901, 39217, 40609]
PREVIOUS = ["etp_holdout", "etp_stronger", "etp_shared", "etp_options", "etp_scorer"]
LEAN = ROOT / ".tools/elan/toolchains/leanprover--lean4---v4.8.0-rc1/bin/lean"
RUNS = HERE / "runs"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def freeze(path, data):
    if path.exists():
        if read(path) != data:
            raise ValueError(f"Frozen input differs: {path}")
    else:
        dump(path, data)


def draw(index):
    previous = set()
    for experiment in PREVIOUS:
        for group in read(HERE.parent / experiment / "design.json")["panels"]:
            previous.update(group["sources"] + group["destinations"] + group["hubs"])
    pool = sorted(set(index.laws) - previous)
    # The first 40 positions are premises. The remaining 320 form disjoint target groups.
    sample = random.Random(DRAW_SEED).sample(pool, 360)
    endpoints = set(sample)
    panels = []
    for n, premise in enumerate(sample[:40]):
        start = 40 + 8 * n
        panel = dict(panel=n, split="test", sources=[premise], destinations=sample[start:start+8])
        panel["hubs"] = index.propose(panel, endpoints)
        panels.append(panel)
    schedule = []
    for rep in range(len(SEEDS)):
        order = list(range(40))
        random.Random(DRAW_SEED + 100 + rep).shuffle(order)
        for n in order:
            methods = list(SCORED) if (n + rep) % 2 == 0 else list(reversed(SCORED))
            schedule.extend(dict(panel=n, rep=rep, method=m) for m in methods)
    return dict(catalogue_revision=run_scored.CFG["catalogue_revision"],
                catalogue_size=len(index.laws), eligible_size=len(pool),
                previous_excluded=sorted(previous), draw_seed=DRAW_SEED, seeds=SEEDS,
                sampling="One uniform ordered sample without replacement from all unused ETP laws. No difficulty, syntax, model, answer or candidate-count filters.",
                cold_budget_s=run_scored.CFG["cold_budget_s"], panels=panels, schedule=schedule,
                primary="Sum each policy's cold return seconds and number of Lean-verified requested targets by the 15 s deadline across all 120 episodes. Include all timeouts, zero-yield episodes, proofs and disproofs.",
                uncertainty="Average paired POMCP minus greedy differences over the three seeds within each premise. Resample 40 whole premises with replacement 100000 times (NumPy default_rng seed 2381211). Report percentile 95% intervals for seconds per eight-target episode and percentage points of target coverage, conditional on these three seeds.",
                secondary="Per-seed totals, distinct target coverage and paired time excluding setup. Count option-derived target certificates and decision time to describe the mechanism. No primary reruns or optional stopping.")


def check_frozen():
    source_hashes = hashes(run_scored.FILES)
    if source_hashes != read(SCORER / "runs/manifest.json"):
        raise ValueError("A policy, worker, calibration input or scorer changed since the pilot")
    return source_hashes


def design():
    frozen = check_frozen()
    cfg = draw(Index())
    freeze(HERE / "design.json", cfg)
    frozen.update(hashes([HERE / "evaluation.py", HERE / "design.json", LEAN,
                          ROOT / ".tools/repl/.lake/build/lib/REPL/Main.olean"]))
    freeze(HERE / "manifest.json", frozen)
    return cfg


def completed(folder, spec, seed):
    stem = f"p{spec['panel']:02}_r{spec['rep']}_{spec['method']}"
    path = folder / (stem + ".json")
    lean = path.with_suffix(".lean")
    if not path.exists():
        return False
    row = read(path)
    if (any(row[k] != value for k, value in spec.items()) or row["seed"] != seed
            or row["lean_sha256"] != sha(lean)):
        raise ValueError(f"Inconsistent checkpoint: {path}")
    return True


def execute_one(folder, spec, cfg, index, base, weights):
    n, rep, method = spec["panel"], spec["rep"], spec["method"]
    if completed(folder, spec, cfg["seeds"][rep]):
        return
    row, code = run_scored.execute(index, cfg["panels"][n], method, base, weights, rep)
    path = folder / f"p{n:02}_r{rep}_{method}.json"
    proof = path.with_suffix(".lean")
    temp = proof.with_suffix(".lean.part")
    temp.write_text(code)
    temp.replace(proof)
    row["lean_sha256"] = sha(proof)
    dump(path, row)
    print(path.stem, len(row["achieved"]), round(row["return_s"], 3), flush=True)


def run(smoke=False):
    cfg = design()
    index = Index()
    base, weights = run_scored.calibration()
    if smoke:
        # Exercise the same checkpoint path twice on a development problem.
        old = run_scored.CFG
        plan = [dict(panel=0, rep=0, method=m) for m in SCORED]
        folder = HERE / "smoke"
        folder.mkdir(exist_ok=True)
        for spec in plan + plan:
            execute_one(folder, spec, old, index, base, weights)
        return
    endpoints = {i for p in cfg["panels"] for i in p["sources"] + p["destinations"]}
    RUNS.mkdir(exist_ok=True)
    with (RUNS / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with patch.object(run_scored, "CFG", cfg), patch.object(run_scored, "ENDPOINTS", endpoints):
            for spec in cfg["schedule"]:
                execute_one(RUNS, spec, cfg, index, base, weights)
    print("All 240 scheduled episodes complete.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["design", "smoke", "run"])
    phase = parser.parse_args().phase
    if os.environ.get("PYTHONHASHSEED") != "238":
        parser.error("Run with PYTHONHASHSEED=238 to reproduce worker iteration order")
    if phase == "design":
        cfg = design()
        print(len(cfg["panels"]), "premises from", cfg["eligible_size"], "eligible laws")
    else:
        run(smoke=phase == "smoke")
