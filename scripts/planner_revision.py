"""Training-only applicability update and deadline-limited planner comparison."""
import argparse
import hashlib
import json
import random
import statistics
from dataclasses import asdict
from pathlib import Path

from lean_budgeting.allocation import Action, Beliefs, FrozenGreedy, Observation, ReplayBackend, RoundRobin, run_episode
from lean_budgeting.cli import environment
from lean_budgeting.data import namespaces_for
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import fit_model, statement_family
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from lean_budgeting.workers import SymbolicWorker, append_attempt

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/planner_revision"
ACTIONS = [(t, d) for t in ("norm_num", "omega", "linarith", "nlinarith") for d in ("prove", "disprove")]


def examples():
    # Declared before observing the new outcomes. The original eight test cases
    # are a development set; this fresh set is a related-family validation pilot.
    train = [
        ("∀ n : ℕ, n % 5 < 5", True),
        ("∀ n : ℕ, (n + 7) % 7 = n % 7", True),
        ("∀ n : ℕ, (2 * n) % 2 = 0", True),
        ("∀ n : ℕ, n % 4 ≤ 3", True),
        ("∀ x : ℝ, 0 ≤ (x + 2) ^ 2", True),
        ("∀ x y : ℝ, x * y ≤ (x ^ 2 + y ^ 2) / 2", True),
        ("∀ x : ℝ, 0 ≤ x ^ 2 + 4 * x + 4", True),
        ("∀ x y : ℝ, (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2", True),
        ("∀ n m : ℕ, n + 2 ≤ m → n < m", True),
        ("∀ x : ℝ, 4 ≤ x → 8 ≤ 2 * x", True),
        ("∀ x y : ℝ, x ≤ y → 3 * x ≤ 3 * y", True),
        ("∀ n : ℕ, n + n = 2 * n", True),
        ("(23 : ℕ) % 6 = 4", False), ("(29 : ℕ) % 7 = 1", True),
        ("(11 : ℝ) / 4 ≤ 2", False), ("(6 : ℝ) ^ 2 = 35", False),
    ]
    validation = [
        ("∀ n : ℕ, (5 * n) % 5 = 0", True),
        ("∀ n : ℕ, (n + 6) % 6 = n % 6", True),
        ("∀ n : ℕ, n % 9 ≤ 8", True),
        ("∀ x y : ℝ, 0 ≤ x ^ 2 + y ^ 2", True),
        ("∀ x : ℝ, 0 ≤ x * (x - 2) + 1", True),
        ("∀ x y : ℝ, (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y", True),
        ("∀ n m : ℕ, 2 * n + 1 ≤ 2 * m → n < m", True),
        ("∀ x : ℝ, x ≤ -2 → 3 * x ≤ -6", True),
        ("(31 : ℕ) % 8 = 6", False), ("(9 : ℝ) / 4 < 2", False),
        ("(7 : ℕ) * 8 = 55", False), ("(5 : ℝ) ^ 2 ≤ 24", False),
    ]
    statements, intended = [], {}
    for split, pairs in (("train", train), ("validation", validation)):
        for i, (target, truth) in enumerate(pairs):
            s = Statement(f"revision_{split}_{i:02d}", target, source="handwritten_revision",
                          source_revision="v1", split=split, opens=namespaces_for(target))
            statements.append(s)
            intended[s.id] = truth
    return statements, intended


def collect(statements, intended):
    OUT.mkdir(parents=True, exist_ok=True)
    config = {"statements": [asdict(s) for s in statements], "actions": ACTIONS,
              "intended_truth_audit_only": intended, "environment": environment(ROOT),
              "timeout_s": 5, "heartbeats": 200000}
    sha = hashlib.sha256(json.dumps(config, sort_keys=True).encode()).hexdigest()
    path = OUT / "collection_manifest.json"
    if path.exists():
        manifest = json.loads(path.read_text())
        if manifest["sha256"] != sha:
            raise RuntimeError("Changed collection; choose another output directory")
    else:
        manifest = {"config": config, "sha256": sha, "complete": False}
    path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2))
    log = OUT / "attempts.jsonl"
    rows = [json.loads(l) for l in log.read_text().splitlines()] if log.exists() else []
    done = {(r["statement_id"], r["settings"]["tactic"], r["direction"]) for r in rows}
    verifier = PersistentLeanVerifier(ROOT / ".tools/mathlib", ROOT / ".tools/repl", ROOT / ".tools/elan/bin/lake",
                                    elan_home=ROOT / ".tools/elan", timeout_s=5, max_requests=1000)
    worker = SymbolicWorker(verifier)
    try:
        warm = verifier.verify(Statement("warm", "True"), "trivial")
        if warm.status != "certified":
            raise RuntimeError(warm.stderr)
        manifest.setdefault("shared_setup_s", warm.elapsed_s)
        for i, s in enumerate(statements, 1):
            valid = verifier.validate(s)
            if valid.status != "valid_statement":
                raise RuntimeError(f"Invalid target {s.id}: {valid.stdout}")
            for t, d in ACTIONS:
                if (s.id, t, d) in done:
                    continue
                result = worker.attempt(s, d, t)
                if result.verification.status in ("infrastructure_error", "generation_error"):
                    raise RuntimeError(result.verification.stderr)
                if result.verification.status == "certified" and ((d == "prove") != intended[s.id]):
                    raise RuntimeError("Certificate contradicts intended audit label")
                append_attempt(log, s, result, config["environment"])
            print(f"collected {i}/{len(statements)} {s.id}", flush=True)
        manifest["complete"] = True
        path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2))
    finally:
        verifier.close()


def read_rows(path):
    return [json.loads(l) for l in path.read_text().splitlines()]


def table_from(rows):
    return {Action(r["statement_id"], r["settings"]["tactic"], r["direction"]):
            Observation(r["verification"]["status"], r["verification"]["proof_s"], r["verification"]["error_category"])
            for r in rows}


def evaluate(statements, seeds):
    manifest = json.loads((OUT / "collection_manifest.json").read_text())
    if not manifest["complete"]:
        raise RuntimeError("Collection incomplete")
    new_rows = read_rows(OUT / "attempts.jsonl")
    original_train = [r for r in read_rows(ROOT / "results/allocation_pilot/attempts.jsonl") if r["statement"]["split"] == "train"]
    extended_train = original_train + [r for r in new_rows if r["statement"]["split"] == "train"]
    coarse = fit_model(extended_train, feature_applicability=False)
    feature = fit_model(extended_train, feature_applicability=True)
    old_model = fit_model(original_train)
    frozen = Beliefs()
    for r in extended_train:
        a = Action(r["statement_id"], r["settings"]["tactic"], r["direction"])
        frozen.observe(Statement.from_dict(r["statement"]), a, table_from([r])[a])
    development_rows = [r for r in read_rows(ROOT / "results/pomdp_pilot/attempts.jsonl") if r["statement"]["source"] != "internlm/Lean-Workbook"]
    development = list({r["statement_id"]: Statement.from_dict(r["statement"]) for r in development_rows}.values())
    validation = [s for s in statements if s.split == "validation"]
    models = {"coarse": coarse, "feature": feature}
    # Fresh validation outcomes are not provided to either fitting operation.
    cohorts = {"development": (development, table_from(development_rows)),
               "validation": (validation, table_from([r for r in new_rows if r["statement"]["split"] == "validation"]))}
    methods = ["uniform", "frozen_cost", "greedy_coarse", "greedy_feature",
               "pomcp_coarse_256", "pomcp_feature_256", "pomcp_feature_1024", "pomcp_feature_4096"]
    config = {"seeds": seeds, "max_planning_s": .1, "planning_fraction": .1, "reserve_quantile": .8,
              "depth": 6, "training_rows": len(extended_train), "training_targets": len({r['statement_id'] for r in extended_train}),
              "coarse_fit": coarse.fit_metadata, "feature_fit": feature.fit_metadata,
              "model_updates": "training only; no fitting/tuning on development or validation outcomes"}
    (OUT / "evaluation_config.json").write_text(json.dumps(config, indent=2))
    all_episodes, summaries = [], []
    for cohort, (targets, table) in cohorts.items():
        for unit, budgets in (("attempts", (8, 12)), ("seconds", (5, 15))):
            for budget in budgets:
                for name in methods:
                    batch = []
                    for seed in range(seeds):
                        ordered = list(targets)
                        random.Random(seed).shuffle(ordered)
                        if name == "uniform":
                            p = RoundRobin(ordered, ACTIONS)
                        elif name == "frozen_cost":
                            p = FrozenGreedy(ordered, ACTIONS, frozen, seed)
                        elif name.startswith("greedy_"):
                            p = BeliefGreedy(ordered, ACTIONS, models[name.removeprefix("greedy_")], seed)
                        else:
                            _, kind, n = name.split("_")
                            p = POMCPPolicy(ordered, ACTIONS, models[kind], seed, simulations=int(n), max_depth=6,
                                            max_planning_s=.1, planning_fraction=.1, reserve_quantile=.8)
                        result = run_episode(ordered, ACTIONS, ReplayBackend(table), p, budget, unit, manifest["shared_setup_s"])
                        search = getattr(p, "search_trace", [])
                        result.update(cohort=cohort, policy=name, seed=seed,
                                      completed_simulations=[s["simulations"] for s in search],
                                      greedy_fallbacks=sum(s["fallback_reason"] is not None for s in search),
                                      planning_deadline_hits=sum(s["deadline_hit"] for s in search))
                        all_episodes.append(result)
                        batch.append(result)
                    summary = {"cohort": cohort, "targets": len(targets), "unit": unit, "budget": budget, "policy": name,
                               "mean_certified": statistics.mean(r["certified"] for r in batch),
                               "std_certified": statistics.pstdev(r["certified"] for r in batch),
                               "mean_policy_s": statistics.mean(r["policy_s"] for r in batch),
                               "max_budget_overrun_s": max(r["budget_overrun_s"] for r in batch),
                               "mean_calls": statistics.mean(r["attempts_observed"] for r in batch),
                               "mean_completed_simulations": statistics.mean([n for r in batch for n in r["completed_simulations"]] or [0]),
                               "mean_greedy_fallbacks": statistics.mean(r["greedy_fallbacks"] for r in batch)}
                    summaries.append(summary)
                    if budget == 8 or unit == "seconds":
                        print(json.dumps(summary), flush=True)
                    (OUT / "summary.partial.json").write_text(json.dumps(summaries, indent=2))
    predictions = []
    for s in development + validation:
        for t, d in ACTIONS:
            a = Action(s.id, t, d)
            predictions.append({"statement_id": s.id, "family": statement_family(s), "tactic": t, "direction": d,
                                "old16": old_model.success_probability(s, old_model.prior(s), a),
                                "coarse32": coarse.success_probability(s, coarse.prior(s), a),
                                "feature32": feature.success_probability(s, feature.prior(s), a)})
    report = {"config": config, "summaries": summaries, "predictions": predictions,
              "logged_solvable": {name: sum(any(table[Action(s.id, t, d)].status == "certified" for t, d in ACTIONS)
                                            for s in targets) for name, (targets, table) in cohorts.items()}}
    (OUT / "summary.json").write_text(json.dumps(report, indent=2))
    (OUT / "episodes.json").write_text(json.dumps(all_episodes, indent=2))
    return report


def main():
    global OUT
    parser = argparse.ArgumentParser()
    parser.add_argument("--collect-only", action="store_true")
    parser.add_argument("--evaluate-only", action="store_true")
    parser.add_argument("--seeds", type=int, default=5)
    parser.add_argument("--output-dir", type=Path, default=OUT)
    args = parser.parse_args()
    if args.seeds < 1 or (args.collect_only and args.evaluate_only):
        parser.error("Invalid options")
    OUT = args.output_dir.resolve()
    statements, intended = examples()
    if not args.evaluate_only:
        collect(statements, intended)
    if not args.collect_only:
        evaluate(statements, args.seeds)


if __name__ == "__main__":
    main()
