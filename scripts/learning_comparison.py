"""Predeclared offline-data regimes with matched online-learning controls."""
import hashlib
import json
import pickle
import random
import statistics
from collections import defaultdict

from planner_revision import ACTIONS, ROOT, read_rows, table_from
from pomcp_diagnostics import model_signature
from lean_budgeting.allocation import Beliefs, ReplayBackend, RoundRobin, run_episode
from lean_budgeting.learning import FrozenStatementGreedy, ToolRatePolicy
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import fit_model
from lean_budgeting.schema import Statement

OUT = ROOT / "results/learning_comparison"
METHODS = ["uniform", "tool_frozen", "tool_online_greedy", "tool_thompson",
           "statement_frozen", "statement_online", "pomcp"]
BUDGETS = [("attempts", 8), ("attempts", 12), ("seconds", 5), ("seconds", 15)]


def select_training(rows, count, seed):
    if any(r["statement"]["split"] != "train" for r in rows):
        raise ValueError("Only training rows may be sampled")
    ids = sorted({r["statement_id"] for r in rows})
    chosen = set(random.Random(1000 + seed).sample(ids, count))
    return [r for r in rows if r["statement_id"] in chosen]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    if (OUT / "episodes.jsonl").exists():
        raise RuntimeError("Preserve existing experiment before rerunning")
    old = read_rows(ROOT / "results/allocation_pilot/attempts.jsonl")
    new = read_rows(ROOT / "results/planner_revision/attempts.jsonl")
    training = [r for r in old + new if r["statement"]["split"] == "train"]
    assert len({r["statement_id"] for r in training}) == 32 and len(training) == 256
    dev = [r for r in read_rows(ROOT / "results/pomdp_pilot/attempts.jsonl") if r["statement"]["source"] != "internlm/Lean-Workbook"]
    cohorts = {"development": dev, "reused_validation": [r for r in new if r["statement"]["split"] == "validation"]}
    assert not ({r["statement_id"] for r in training} & {r["statement_id"] for rs in cohorts.values() for r in rs})
    setup = json.loads((ROOT / "results/planner_revision/collection_manifest.json").read_text())["shared_setup_s"]
    paths = [*sorted((ROOT / "src/lean_budgeting").glob("*.py")), ROOT / "scripts/learning_comparison.py",
             ROOT / "results/allocation_pilot/attempts.jsonl", ROOT / "results/planner_revision/attempts.jsonl",
             ROOT / "results/pomdp_pilot/attempts.jsonl"]
    manifest = {"regimes": {"none": 0, "small": 8, "all": 32}, "seeds": list(range(5)),
                "methods": METHODS, "budgets": BUDGETS, "small_sampling": "uniform target sample, Random(1000+seed), no outcome stratification",
                "prior_note": "Tool rates Beta(1,1), mean time pseudo-observation 0.05s. Statement model: truth 0.5, conditional success uniform grid; 0.05s unseen cost. Hand-set assumptions, not measured zero-data knowledge.",
                "fairness": "Same raw training rows, target and action orders, and episode budget per paired block. Matched frozen/updating pairs share identical initial estimates; tool-rate and latent-statement families have different model assumptions.",
                "objective": "Success probability for call budgets; success per estimated mean duration for seconds budgets. All policy/update time charged in seconds mode.",
                "pomcp": {"simulations_cap": 256, "max_depth": 6, "max_planning_s": .1, "planning_fraction": .1, "reserve_quantile": .8, "allow_abandon": True, "progressive_widening": False},
                "budget_note": "Equal deployment budgets within each regime. Offline collection reported separately; no free calibration for zero-data agents. No cross-episode online memory.",
                "evaluation_note": "Existing cohorts reused, not fresh holdouts. Five small-subset/order/search seeds confounded by design; descriptive paired pilot only.",
                "source_and_data_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}
    starts = {}
    for regime, count in manifest["regimes"].items():
        for seed in manifest["seeds"]:
            rows = select_training(training, count, seed)
            model = fit_model(rows, feature_applicability=True)
            rates = Beliefs()
            for r in rows:
                action, outcome = next(iter(table_from([r]).items()))
                rates.observe(Statement.from_dict(r["statement"]), action, outcome)
            starts[regime, seed] = (model, rates)
            manifest.setdefault("starting_information", []).append({
                "regime": regime, "seed": seed, "training_ids": sorted({r["statement_id"] for r in rows}),
                "training_attempts": len(rows), "offline_warm_check_s": sum(r["verification"]["proof_s"] for r in rows),
                "model_signature": model_signature(model), "model_fit": model.fit_metadata})
    (OUT / "manifest.json").write_text(json.dumps(manifest, indent=2))
    summaries = []
    for cohort, rows in cohorts.items():
        targets = list({r["statement_id"]: Statement.from_dict(r["statement"]) for r in rows}.values())
        table = table_from(rows)
        # Offline audit labels are not passed to policies.
        truth = {r["statement_id"]: r["direction"] == "prove" for r in rows if r["verification"]["status"] == "certified"}
        for unit, budget in BUDGETS:
            batch = []
            for seed in manifest["seeds"]:
                ordered = list(targets)
                random.Random(seed).shuffle(ordered)
                actions = list(ACTIONS)
                random.Random(2000 + seed).shuffle(actions)
                jobs = [(r, m) for r in manifest["regimes"] for m in METHODS]
                random.Random(3000 + seed).shuffle(jobs)
                for regime, method in jobs:
                    model, rates = starts[regime, seed]
                    before = pickle.dumps((model, rates))
                    if method == "uniform":
                        p = RoundRobin(ordered, actions)
                    elif method.startswith("tool_"):
                        mode = {"tool_frozen": "frozen", "tool_online_greedy": "online_greedy", "tool_thompson": "thompson"}[method]
                        p = ToolRatePolicy(ordered, rates, seed, mode)
                    elif method == "statement_frozen":
                        p = FrozenStatementGreedy(ordered, actions, model, seed)
                    elif method == "statement_online":
                        p = BeliefGreedy(ordered, actions, model, seed)
                    else:
                        p = POMCPPolicy(ordered, actions, model, seed, simulations=256, max_depth=6,
                                        max_planning_s=.1, planning_fraction=.1, reserve_quantile=.8)
                    result = run_episode(ordered, actions, ReplayBackend(table), p, budget, unit, setup)
                    assert pickle.dumps((model, rates)) == before, "Shared initialization mutated"
                    searches = getattr(p, "search_trace", [])
                    executed = [t for t in result["trace"] if t["status"] in ("failed", "certified", "timeout", "rejected")]
                    result.update(cohort=cohort, regime=regime, policy=method, seed=seed,
                                  initial_model_signature=model_signature(model),
                                  online_rate_updates=getattr(p, "updates", 0),
                                  wrong_direction_calls=sum(t["action"]["statement_id"] in truth and
                                    (t["action"]["direction"] == "prove") != truth[t["action"]["statement_id"]] for t in executed),
                                  search_trace=searches, belief_trace=getattr(p, "belief_trace", []))
                    if method in ("tool_online_greedy", "tool_thompson"):
                        assert result["online_rate_updates"] == result["attempts_observed"]
                    with (OUT / "episodes.jsonl").open("a") as f:
                        f.write(json.dumps(result) + "\n")
                    batch.append(result)
                print(f"{cohort} {unit}={budget} seed={seed}: all 21 runs finished", flush=True)
            for regime in manifest["regimes"]:
                for method in METHODS:
                    b = sorted([e for e in batch if e["regime"] == regime and e["policy"] == method], key=lambda e: e["seed"])
                    searches = [s for e in b for s in e["search_trace"]]
                    summaries.append({"cohort": cohort, "unit": unit, "budget": budget, "regime": regime, "policy": method,
                        "counts": [e["certified"] for e in b], "mean_certified": statistics.mean(e["certified"] for e in b),
                        "sd_certified": statistics.pstdev(e["certified"] for e in b),
                        "mean_policy_s": statistics.mean(e["policy_s"] for e in b),
                        "mean_calls": statistics.mean(e["attempts_observed"] for e in b),
                        "mean_wrong_direction_calls": statistics.mean(e["wrong_direction_calls"] for e in b),
                        "mean_abandoned": statistics.mean(len(e["abandoned_ids"]) for e in b),
                        "max_overrun_s": max(e["budget_overrun_s"] for e in b),
                        "fallback_fraction": statistics.mean(s["fallback_reason"] is not None for s in searches) if searches else 0,
                        "mean_simulations": statistics.mean(s["simulations"] for s in searches) if searches else 0})
            (OUT / "summary.partial.json").write_text(json.dumps(summaries, indent=2))
    comparisons = []
    for s in summaries:
        for control in {"tool_online_greedy": ["tool_frozen"], "tool_thompson": ["tool_frozen", "tool_online_greedy"],
                        "statement_online": ["statement_frozen"], "pomcp": ["statement_online"]}.get(s["policy"], []):
            base = next(b for b in summaries if b["policy"] == control and all(b[k] == s[k] for k in ("cohort", "unit", "budget", "regime")))
            ds = [x - y for x, y in zip(s["counts"], base["counts"])]
            comparisons.append({**{k: s[k] for k in ("cohort", "unit", "budget", "regime", "policy")},
                                "control": control, "paired_deltas": ds, "mean_delta": statistics.mean(ds),
                                "wins_ties_losses": [sum(d > 0 for d in ds), sum(d == 0 for d in ds), sum(d < 0 for d in ds)]})
    report = {"manifest": manifest, "summaries": summaries, "paired_comparisons": comparisons,
              "episodes": 840, "solvable": {c: len({r["statement_id"] for r in rs if r["verification"]["status"] == "certified"}) for c, rs in cohorts.items()}}
    (OUT / "summary.json").write_text(json.dumps(report, indent=2))
    (ROOT / "docs/learning_comparison_results.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Finished 840 episodes; shared initialization stayed unchanged.", flush=True)


if __name__ == "__main__":
    main()
