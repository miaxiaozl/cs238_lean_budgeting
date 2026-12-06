"""Run the remaining disjoint ETP groups with the original frozen implementation."""

import argparse
import fcntl
import json
import os
import random
import subprocess
import sys
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

import numpy as np


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
RUNTIME = REPO / ".tools/etp-expanded-runtime"
ORIGINAL = RUNTIME / "experiments/etp_final"
CLOSURE = REPO / ".tools/etp-expanded-closure.json.gz"
RUNS = HERE / "runs"
DRAW_SEED = 2381212
BOOTSTRAP_SEED = 2381213
GROUPS = 391
TARGETS_PER_GROUP = 8
ASSUMED_CLOSURE_SHA = "9024d100d20f50de76e27461f91f16de24903bc747f2a14542e7ade05d2d4bb5"

sys.path.insert(0, str(ORIGINAL))
from analysis import analyze_scored, catalogue, dump, read_labels, replay, sid, summarize
from common import Panel
from evaluation import Index, SCORED, completed, execute_one, freeze, read, run_scored, sha


def preflight():
    original = read(ORIGINAL / "manifest.json")
    mismatches = [p for p, h in original.items() if not (RUNTIME / p).is_file() or sha(RUNTIME / p) != h]
    if mismatches:
        raise ValueError(f"Original frozen runtime differs: {mismatches}")
    if sha(CLOSURE) != ASSUMED_CLOSURE_SHA:
        raise ValueError("The archived public ETP labels differ from the original evaluation")
    return dict(source_commit=(RUNTIME / "source_commit").read_text().strip(),
                original_sha256=original, runner_sha256=sha(Path(__file__)),
                closure_sha256=ASSUMED_CLOSURE_SHA)


def draw(index):
    earlier = read(ORIGINAL / "design.json")
    used = set(earlier["previous_excluded"])
    for panel in earlier["panels"]:
        used.update(panel["sources"] + panel["destinations"] + panel["hubs"])
    pool = sorted(set(index.laws) - used)
    assert len(pool) == 3521 and len(pool) // (1 + TARGETS_PER_GROUP) == GROUPS
    sample = random.Random(DRAW_SEED).sample(pool, GROUPS * (1 + TARGETS_PER_GROUP))
    endpoints = set(sample)
    panels = []
    for n, premise in enumerate(sample[:GROUPS]):
        start = GROUPS + TARGETS_PER_GROUP * n
        panel = dict(panel=n, split="test", sources=[premise],
                     destinations=sample[start:start + TARGETS_PER_GROUP])
        panel["hubs"] = index.propose(panel, endpoints)
        panels.append(panel)
    schedule = []
    for rep, _ in enumerate(earlier["seeds"]):
        order = list(range(GROUPS))
        random.Random(DRAW_SEED + 100 + rep).shuffle(order)
        for n in order:
            methods = SCORED if (n + rep) % 2 == 0 else reversed(SCORED)
            schedule.extend(dict(panel=n, rep=rep, method=method) for method in methods)
    return dict(catalogue_size=len(index.laws), eligible_size=len(pool), previous_excluded=sorted(used),
                catalogue_revision=earlier["catalogue_revision"], draw_seed=DRAW_SEED,
                seeds=earlier["seeds"], cold_budget_s=earlier["cold_budget_s"], panels=panels,
                schedule=schedule, candidate_counts={str(k): v for k, v in
                                                      sorted(Counter(len(p["hubs"]) for p in panels).items())},
                primary="Cold return time and verified targets within the budget on 391 new groups. Report separately from the original 40 groups.",
                uncertainty="Average seed-paired differences within each group. Resample whole groups 100,000 times for percentile 95% intervals.")


def prepare():
    manifest = preflight()
    index = Index()
    cfg = draw(index)
    freeze(HERE / "design.json", cfg)
    freeze(HERE / "manifest.json", {**manifest, "design_sha256": sha(HERE / "design.json")})
    return index, cfg


def update_status(phase, total, done, **extra):
    dump(HERE / "status.json", dict(phase=phase, pid=os.getpid(), completed_episodes=done,
                                    planned_episodes=total, updated_utc=datetime.now(timezone.utc).isoformat(), **extra))


def intervals(by_premise):
    keys = ("seconds", "coverage_percentage_points", "after_setup_s")
    values = np.asarray([[row[key] for key in keys] for row in by_premise])
    rng = np.random.default_rng(BOOTSTRAP_SEED)
    resamples = np.empty((100_000, len(keys)))
    for start in range(0, len(resamples), 1000):
        indices = rng.integers(len(values), size=(1000, len(values)))
        resamples[start:start + 1000] = values[indices].mean(axis=1)
    lo, hi = np.percentile(resamples, [2.5, 97.5], axis=0)
    return {key: dict(mean=float(mid), lower=float(lower), upper=float(upper))
            for key, mid, lower, upper in zip(keys, values.mean(axis=0), lo, hi)}


def analyze(cfg):
    manifest = {**preflight(), "design_sha256": sha(HERE / "design.json")}
    assert manifest == read(HERE / "manifest.json")
    paths = sorted(RUNS.glob("p*.json"))
    assert len(paths) == len(cfg["schedule"]) == GROUPS * len(cfg["seeds"]) * len(SCORED)
    assert all(completed(RUNS, spec, cfg["seeds"][spec["rep"]]) for spec in cfg["schedule"])
    laws = catalogue()
    panels = [Panel(p, laws) for p in cfg["panels"]]
    edges = {e for panel in panels for e in panel.edges.values()}
    positive, entries = read_labels(CLOSURE, edges)
    labels = {sid(e): e in positive for e in edges}
    with patch.object(analyze_scored, "HERE", HERE):
        rows = [analyze_scored.live(path, labels) for path in paths]
    lookup = {(r["panel"], r["rep"], r["method"]): r for r in rows}
    assert len(lookup) == len(paths)
    by_premise = []
    for panel in panels:
        n = panel.p["panel"]
        pairs = []
        for rep, seed in enumerate(cfg["seeds"]):
            greedy, tree = (lookup[n, rep, method] for method in SCORED)
            assert greedy["seed"] == tree["seed"] == seed
            for key in ("initial_scores", "direct_scores"):
                assert greedy[key] == tree[key] == lookup[n, 0, SCORED[0]][key]
            seconds = tree["return_s"] - greedy["return_s"]
            pairs.append(dict(seed=seed, seconds=seconds, after_setup_s=seconds - tree["setup_s"] + greedy["setup_s"],
                              coverage_percentage_points=100 * (len(tree["achieved"]) - len(greedy["achieved"])) / TARGETS_PER_GROUP,
                              same_targets=tree["achieved"].keys() == greedy["achieved"].keys()))
        means = {key: sum(p[key] for p in pairs) / len(pairs)
                 for key in ("seconds", "after_setup_s", "coverage_percentage_points")}
        by_premise.append(dict(premise=panel.p["sources"][0], pairs=pairs, **means))

    def totals(subset):
        return {method: summarize([r for r in subset if r["method"] == method], labels) for method in SCORED}

    targets = {sid(e) for panel in panels for e in panel.targets}
    assert len(targets) == GROUPS * TARGETS_PER_GROUP
    shared = set.intersection(*[{t for r in rows if r["method"] == m for t in r["achieved"]} for m in SCORED])
    report = dict(premises=GROUPS, distinct_requested=len(targets), true_targets=sum(labels[t] for t in targets),
                  scored_requests_per_policy=len(targets) * len(cfg["seeds"]), closure_sha256=ASSUMED_CLOSURE_SHA,
                  closure_entries=entries, shared_distinct_targets=len(shared),
                  identical_target_pairs=sum(pair["same_targets"] for r in by_premise for pair in r["pairs"]),
                  totals=totals(rows), by_seed={str(seed): totals([r for r in rows if r["seed"] == seed])
                                               for seed in cfg["seeds"]},
                  paired_differences=intervals(by_premise), by_premise=by_premise)
    print(f"Replaying {len(paths)} episode sources in Lean", flush=True)
    audit = replay([path.with_suffix(".lean") for path in paths])
    dump(HERE / "verification.json", audit)
    dump(HERE / "summary.json", report)
    print(f"Verified {audit['axiom_checks']} declarations. Paired effects: {report['paired_differences']}", flush=True)


def campaign():
    if os.environ.get("PYTHONHASHSEED") != "238":
        raise ValueError("Run with PYTHONHASHSEED=238, as in the original evaluation")
    with (HERE / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if (HERE / "summary.json").exists() and (HERE / "verification.json").exists():
            print("Campaign already complete.", flush=True)
            return
        total = GROUPS * len(SCORED) * 3
        done = 0
        update_status("preparing", total, len(list(RUNS.glob("p*.json"))))
        try:
            index, cfg = prepare()
            assert len(cfg["schedule"]) == total
            base, weights = run_scored.calibration()
            endpoints = {law for p in cfg["panels"] for law in p["sources"] + p["destinations"]}
            RUNS.mkdir(exist_ok=True)
            update_status("running", total, len(list(RUNS.glob("p*.json"))))
            with patch.object(run_scored, "CFG", cfg), patch.object(run_scored, "ENDPOINTS", endpoints):
                for spec in cfg["schedule"]:
                    execute_one(RUNS, spec, cfg, index, base, weights)
                    done += 1
                    if done % 2 == 0:
                        update_status("running", total, done)
            update_status("auditing", total, done)
            analyze(cfg)
            update_status("complete", total, done)
        except BaseException as exc:
            update_status("failed", total, len(list(RUNS.glob("p*.json"))), error=f"{type(exc).__name__}: {exc}")
            raise


def launch():
    with (HERE / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        if (HERE / "summary.json").exists() and (HERE / "verification.json").exists():
            print("Campaign already complete.")
            return
    with (HERE / "campaign.log").open("ab") as log:
        job = subprocess.Popen(["/usr/bin/caffeinate", "-i", sys.executable, "-u", str(Path(__file__).resolve()), "run"],
                               cwd=RUNTIME, stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT,
                               start_new_session=True, env={**os.environ, "PYTHONHASHSEED": "238", "PYTHONDONTWRITEBYTECODE": "1"})
    print(f"Launched detached job {job.pid}. Log: {HERE / 'campaign.log'}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "launch", "run", "status"))
    args = parser.parse_args()
    if args.phase == "prepare":
        _, config = prepare()
        print(f"Frozen {len(config['panels'])} groups and {len(config['schedule'])} episodes. Candidate counts: {config['candidate_counts']}")
    elif args.phase == "launch":
        launch()
    elif args.phase == "run":
        campaign()
    else:
        print(json.dumps(read(HERE / "status.json"), indent=2))
