"""Real Lean data collection, blind replay comparisons, and a live allocation demo."""
import argparse
import hashlib
import json
import random
import statistics
from collections import Counter
from dataclasses import asdict
from pathlib import Path

from lean_budgeting.allocation import (Action, Beliefs, FrozenGreedy, LiveBackend, Observation, ReplayBackend,
                                      RoundRobin, ThompsonAllocator, TrainedRoundRobin, run_episode)
from lean_budgeting.cli import environment
from lean_budgeting.data import namespaces_for
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from lean_budgeting.workers import SymbolicWorker, append_attempt

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/allocation_pilot"
TACTICS = ("norm_num", "omega", "linarith", "nlinarith")
ACTIONS = [(t, d) for t in TACTICS for d in ("prove", "disprove")]
POLICIES = (RoundRobin, TrainedRoundRobin, FrozenGreedy, ThompsonAllocator)


def examples():
    # Disjoint target strings, intentionally small related arithmetic families.
    # Intended labels are audit checks only; policies never receive these tuples.
    train = [
        ("(7 : ℕ) + 5 = 12", True), ("(9 : ℕ) * 4 = 35", False),
        ("(17 : ℕ) % 5 = 2", True), ("(7 : ℕ) + 6 = 12", False),
        ("∀ n : ℕ, n ≤ n + 4", True),
        ("∀ n m : ℕ, n ≤ m → n ≤ m + 3", True),
        ("∀ n : ℕ, n + 1 < n", False), ("∀ n : ℕ, n + 3 = n", False),
        ("∀ x y : ℝ, x ≤ y → x ≤ y + 2", True),
        ("∀ x : ℝ, 0 ≤ x → -1 ≤ x", True),
        ("(3 : ℝ) / 2 < 1", False), ("(4 : ℝ) / 2 = 2", True),
        ("∀ x : ℝ, 0 ≤ x ^ 2", True), ("∀ x : ℝ, 0 ≤ (x + 1) ^ 2", True),
        ("(5 : ℝ) ^ 2 = 26", False), ("(3 : ℝ) ^ 2 = 9", True),
    ]
    test = [
        ("(11 : ℕ) % 3 = 2", True), ("(5 : ℕ) * 7 = 34", False),
        ("(2 : ℕ) ^ 6 = 64", True), ("(100 : ℕ) / 4 = 24", False),
        ("∀ n : ℕ, (3 * n + 2) % 3 = 2", True),
        ("∀ n m : ℕ, n ≤ m → n + 7 ≤ m + 7", True),
        ("∀ n : ℕ, n + 2 ≤ n", False), ("∀ n : ℕ, n < n + 1", True),
        ("∀ x y : ℝ, x ≤ y → x + 3 ≤ y + 4", True),
        ("∀ x y : ℝ, 0 ≤ (x - y) ^ 2", True),
        ("∀ x : ℝ, 1 ≤ x * x + 2", True),
        ("∀ x : ℝ, 0 ≤ x ^ 2 + 2 * x + 1", True),
        ("∀ x y : ℝ, x + y = y + x", True),
        ("∀ x : ℝ, (x - 1) * (x + 1) = x ^ 2 - 1", True),
        ("(7 : ℝ) / 3 > 2", True), ("(4 : ℝ) ^ 2 = 15", False),
    ]
    records = []
    intended = {}
    for split, rows in (("train", train), ("test", test)):
        for index, (target, truth) in enumerate(rows):
            statement = Statement(f"controlled_{split}_{index:02d}", target,
                                  source="handwritten_pilot", source_revision="v1", split=split,
                                  opens=namespaces_for(target))
            records.append(statement)
            intended[statement.id] = truth
    workbook = [Statement.from_dict(json.loads(line)) for line in
                (ROOT / "data/processed/validated.jsonl").read_text().splitlines()]
    records.extend([s for s in workbook if s.split == "test"][:4])
    assert len({s.id for s in records}) == len(records)
    assert len({s.proposition for s in records}) == len(records)
    return records, intended


def collect(statements, intended):
    OUT.mkdir(parents=True, exist_ok=True)
    config = {"statements": [asdict(s) for s in statements], "actions": ACTIONS,
              "proof_timeout_s": 5, "max_heartbeats": 200000, "environment": environment(ROOT)}
    digest = hashlib.sha256(json.dumps(config, sort_keys=True).encode()).hexdigest()
    manifest_path = OUT / "manifest.json"
    if manifest_path.exists():
        manifest = json.loads(manifest_path.read_text())
        if manifest["config_sha256"] != digest:
            raise RuntimeError("Pilot inputs changed; preserve this run and use a new output directory")
    else:
        manifest = {"config_sha256": digest, "config": config,
                    "scope": "handwritten related arithmetic instances; four held-out Workbook targets; symbolic only"}
        manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2))
    log = OUT / "attempts.jsonl"
    rows = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
    completed = {(r["statement_id"], r["settings"]["tactic"], r["direction"]) for r in rows}
    verifier = PersistentLeanVerifier(ROOT / ".tools/mathlib", ROOT / ".tools/repl",
                                    ROOT / ".tools/elan/bin/lake", elan_home=ROOT / ".tools/elan",
                                    timeout_s=5, max_requests=1000)
    worker = SymbolicWorker(verifier)
    try:
        # Load all namespace contexts once; loading is shared setup, never a free
        # hidden reward. Collection time/restarts are logged separately from replay.
        warm = verifier.verify(Statement("warm", "True"), "trivial")
        if warm.status != "certified":
            raise RuntimeError(warm.stderr)
        manifest.setdefault("shared_setup_s", warm.elapsed_s)
        for index, statement in enumerate(statements, 1):
            for tactic, direction in ACTIONS:
                if (statement.id, tactic, direction) in completed:
                    continue
                result = worker.attempt(statement, direction, tactic)
                if result.verification.status in ("infrastructure_error", "generation_error"):
                    raise RuntimeError(result.verification.stderr)
                if result.verification.status == "certified" and statement.id in intended:
                    if (direction == "prove") != intended[statement.id]:
                        raise RuntimeError(f"Certification contradicts intended control label: {statement.id}")
                append_attempt(log, statement, result, config["environment"])
            print(f"collected {index}/{len(statements)}: {statement.id}", flush=True)
        manifest["collection_complete"] = True
        manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2))
        return verifier, worker, manifest
    except BaseException:
        verifier.close()
        raise


def evaluate(statements, setup_s, seeds):
    rows = [json.loads(line) for line in (OUT / "attempts.jsonl").read_text().splitlines()]
    lookup = {s.id: s for s in statements}
    table = {}
    beliefs = Beliefs()
    for row in rows:
        action = Action(row["statement_id"], row["settings"]["tactic"], row["direction"])
        result = row["verification"]
        observation = Observation(result["status"], max(result["proof_s"], 1e-6), result["error_category"])
        if action in table:
            raise RuntimeError("Duplicate logged action")
        table[action] = observation
        statement = lookup[action.statement_id]
        if statement.source == "handwritten_pilot" and statement.split == "train":
            beliefs.observe(statement, action, observation)
    expected = {Action(s.id, t, d) for s in statements for t, d in ACTIONS}
    if set(table) != expected:
        raise RuntimeError("Incomplete collection")
    for statement in statements:
        certified_directions = {a.direction for a, o in table.items()
                                if a.statement_id == statement.id and o.status == "certified"}
        if len(certified_directions) > 1:
            raise RuntimeError("Both directions certified; audit the statement and verifier")
    datasets = {
        "controlled": [s for s in statements if s.source == "handwritten_pilot" and s.split == "test"],
        "workbook": [s for s in statements if s.source != "handwritten_pilot"],
    }
    episodes = []
    summaries = []
    for dataset, targets in datasets.items():
        for unit, budgets in (("attempts", [4, 8, 16, 24, 32, 48, 64]),
                              ("seconds", [0.05, 0.1, 0.25, 0.5, 1, 2, 4])):
            for budget in budgets:
                for policy_type in POLICIES:
                    results = []
                    for seed in range(seeds):
                        shuffled = list(targets)
                        random.Random(seed).shuffle(shuffled)  # same order for all policies
                        policy = policy_type(shuffled, ACTIONS, beliefs, seed=seed)
                        result = run_episode(shuffled, ACTIONS, ReplayBackend(table), policy,
                                             budget, unit, setup_s)
                        episodes.append({"dataset": dataset, "policy": policy.name, "seed": seed, **result})
                        results.append(result["certified"])
                    summaries.append({"dataset": dataset, "unit": unit, "budget": budget,
                                      "policy": policy_type.name, "mean_certified": statistics.mean(results),
                                      "std_certified": statistics.pstdev(results),
                                      "min_certified": min(results), "max_certified": max(results), "seeds": seeds})
    (OUT / "episodes.json").write_text(json.dumps(episodes, indent=2))
    report = {"summary": summaries, "setup_s": setup_s,
              "collection_statuses": dict(Counter(r["verification"]["status"] for r in rows)),
              "logged_solvable": {name: sum(any(table[Action(s.id, t, d)].status == "certified"
                                              for t, d in ACTIONS) for s in targets)
                                  for name, targets in datasets.items()},
              "limitations": ["Related handcrafted arithmetic examples, not broad generalization",
                              "Single recorded timing per deterministic action; seeds vary ordering/policy, not model samples",
                              "Seconds replay models warm verification plus policy overhead, not end-to-end live costs",
                              "Shared setup is added equally to modeled total time; collection/restart costs are not policy deployment costs",
                              "No LLM, no POMCP, no joint truth/difficulty posterior"]}
    (OUT / "summary.json").write_text(json.dumps(report, indent=2))
    for row in summaries:
        if row["unit"] == "attempts" and row["budget"] in (8, 16, 32):
            print(json.dumps(row), flush=True)
    return beliefs, report


def plot(report):
    import os
    cache = ROOT / ".tools/matplotlib"
    cache.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("MPLCONFIGDIR", str(cache))
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    labels = {"uniform": "Uniform", "trained_static": "Trained fixed order",
              "frozen_greedy": "Frozen cost-aware", "adaptive_thompson": "Adaptive"}
    for unit, filename, xlabel in (("attempts", "certified_vs_budget.png", "Allowed tool attempts"),
                                   ("seconds", "certified_vs_seconds.png", "Warm verification + decision budget (seconds)")):
        fig, axes = plt.subplots(1, 2, figsize=(10, 4), constrained_layout=True)
        for ax, dataset, title in zip(axes, ("controlled", "workbook"), ("16 handcrafted test statements", "4 Workbook statements")):
            for policy, label in labels.items():
                rows = [r for r in report["summary"] if r["dataset"] == dataset and r["unit"] == unit and r["policy"] == policy]
                ax.plot([r["budget"] for r in rows], [r["mean_certified"] for r in rows], marker="o", label=label)
            ax.set(title=title, xlabel=xlabel,
                   ylabel=f"Statements certified (mean across {report['summary'][0]['seeds']} seeds)")
            ax.grid(alpha=.2)
            ceiling = 16 if dataset == "controlled" else 4
            ax.set_ylim(-.1, ceiling + .2)
            ax.set_yticks(list(range(0, ceiling + 1, 4)) if ceiling == 16 else list(range(5)))
        axes[0].legend(fontsize=8)
        subtitle = (f"Shared loading cost {report['setup_s']:.2f}s is added equally to total times" if unit == "seconds"
                    else "Replay of real Lean checks; symbolic tools only")
        fig.suptitle("Initial tool allocation pilot\n" + subtitle)
        fig.savefig(OUT / filename, dpi=180)
        plt.close(fig)


def main():
    global OUT
    parser = argparse.ArgumentParser()
    parser.add_argument("--seeds", type=int, default=30)
    parser.add_argument("--evaluate-only", action="store_true", help="Reuse logs without launching Lean")
    parser.add_argument("--output-dir", type=Path, default=OUT)
    args = parser.parse_args()
    OUT = args.output_dir.resolve()
    if args.seeds < 1:
        parser.error("seeds must be positive")
    statements, intended = examples()
    OUT.mkdir(parents=True, exist_ok=True)
    if args.evaluate_only:
        manifest = json.loads((OUT / "manifest.json").read_text())
        if (not manifest.get("collection_complete") or manifest["config"]["statements"] !=
                json.loads(json.dumps([asdict(s) for s in statements]))):
            raise RuntimeError("Completed collection does not match current targets")
        _, report = evaluate(statements, manifest["shared_setup_s"], args.seeds)
        plot(report)
        return
    (OUT / "controls.json").write_text(json.dumps({"intended_truth_audit_only": intended,
                                                 "statements": [asdict(s) for s in statements]}, ensure_ascii=False, indent=2))
    verifier, worker, manifest = collect(statements, intended)
    try:
        beliefs, report = evaluate(statements, manifest["shared_setup_s"], args.seeds)
        # A real online dispatch demonstration, not the replay comparison above.
        targets = [s for s in statements if s.source == "handwritten_pilot" and s.split == "test"]
        policy = ThompsonAllocator(targets, ACTIONS, beliefs, seed=0)
        backend = LiveBackend(worker, targets, lambda s, a: append_attempt(OUT / "live_attempts.jsonl", s, a, environment(ROOT)))
        live = run_episode(targets, ACTIONS, backend, policy, budget=8, unit="attempts", setup_s=manifest["shared_setup_s"])
        (OUT / "live_trace.json").write_text(json.dumps(live, indent=2))
        print("live adaptive demo", live["certified"], "certified in", live["attempts_observed"], "calls", flush=True)
        plot(report)
    finally:
        verifier.close()


if __name__ == "__main__":
    main()
