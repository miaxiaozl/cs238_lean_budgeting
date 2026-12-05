"""Fixed-model, interleaved replay comparison of search-action variants."""
import argparse
import hashlib
import json
import pickle
import random
import statistics
from pathlib import Path

from planner_revision import ACTIONS, ROOT, read_rows, table_from
from pomcp_diagnostics import model_signature
from lean_budgeting.allocation import Beliefs, FrozenGreedy, ReplayBackend, RoundRobin, run_episode
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import fit_model
from lean_budgeting.schema import Statement

OUT = ROOT / "results/search_ablation"
METHODS = ["uniform", "frozen_cost", "belief_greedy", "current", "no_abandon", "widening"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    global OUT
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=OUT)
    parser.add_argument("--include-combined", action="store_true")
    args = parser.parse_args()
    OUT = args.output_dir.resolve()
    OUT.mkdir(parents=True, exist_ok=True)
    if (OUT / "episodes.json").exists() or (OUT / "episodes.partial.jsonl").exists():
        raise RuntimeError("Experiment evidence exists; choose a new output directory")
    methods_config = METHODS + (["combined"] if args.include_combined else [])
    previous = json.loads((ROOT / "docs/planner_revision_results.json").read_text())
    # Prove the model implementation and input logs match the previous fit.
    protected = ["src/lean_budgeting/pomdp_model.py", "results/planner_revision/attempts.jsonl",
                 "results/allocation_pilot/attempts.jsonl", "results/pomdp_pilot/attempts.jsonl"]
    for path in protected:
        assert sha(ROOT / path) == previous["source_and_data_sha256"][path], path
    new = read_rows(ROOT / "results/planner_revision/attempts.jsonl")
    train = [r for r in read_rows(ROOT / "results/allocation_pilot/attempts.jsonl") + new if r["statement"]["split"] == "train"]
    model = fit_model(train, feature_applicability=True)
    assert model.fit_metadata == previous["config"]["feature_fit"]
    source_snapshot_sha = None
    if args.include_combined:
        prior_search = json.loads((ROOT / "docs/search_ablation_results.json").read_text())
        prior_bytes = (ROOT / "results/search_ablation/model.pkl").read_bytes()
        source_snapshot_sha = hashlib.sha256(prior_bytes).hexdigest()
        assert source_snapshot_sha == prior_search["config"]["model_sha256"]
        prior_model = pickle.loads(prior_bytes)
        # Dict insertion order can change pickle bytes without changing fitted
        # parameters. Check canonical parameters, then use the exact old model.
        assert model_signature(model) == model_signature(prior_model)
        model = prior_model
        for path in ("src/lean_budgeting/pomcp.py", "src/lean_budgeting/allocation.py"):
            assert sha(ROOT / path) == prior_search["config"]["source_and_data_sha256"][path]
    frozen_model = pickle.dumps(model)
    (OUT / "model.pkl").write_bytes(frozen_model)
    frozen = Beliefs()
    for r in train:
        a, o = next(iter(table_from([r]).items()))
        frozen.observe(Statement.from_dict(r["statement"]), a, o)
    development = [r for r in read_rows(ROOT / "results/pomdp_pilot/attempts.jsonl") if r["statement"]["source"] != "internlm/Lean-Workbook"]
    cohorts = {"development": development, "reused_validation": [r for r in new if r["statement"]["split"] == "validation"]}
    setup = json.loads((ROOT / "results/planner_revision/collection_manifest.json").read_text())["shared_setup_s"]
    config = {"seeds": list(range(5)), "methods": methods_config, "simulations_cap": 256, "depth": 6,
              "max_planning_s": .1, "planning_fraction": .1, "reserve_quantile": .8,
              "widening_k": 2, "widening_alpha": .5, "widening_retains_abandonment": True,
              "widening_formula": "min(actions, max(2, ceil(2*sqrt(node_visits+1)))) tool actions; all control actions retained",
              "widening_direction_coverage": "best prove and best disprove then score order; rollout unchanged",
              "combined": "identical widening schedule with abandonment disabled" if args.include_combined else None,
              "model_sha256": hashlib.sha256(frozen_model).hexdigest(), "fit": model.fit_metadata,
              "model_parameter_sha256": model_signature(model),
              "source_model_snapshot_sha256": source_snapshot_sha,
              "data_note": "Existing development and previously evaluated validation outcomes reused; no fresh holdout, no model or parameter tuning.",
              "source_and_data_sha256": {p: sha(ROOT / p) for p in protected + ["src/lean_budgeting/pomcp.py", "src/lean_budgeting/allocation.py", "scripts/search_ablation.py"]}}
    (OUT / "manifest.json").write_text(json.dumps(config, indent=2))
    episodes = []
    for cohort, rows in cohorts.items():
        targets = list({r["statement_id"]: Statement.from_dict(r["statement"]) for r in rows}.values())
        table = table_from(rows)
        for unit, budget in (("attempts", 8), ("attempts", 12), ("seconds", 5), ("seconds", 15)):
            for seed in config["seeds"]:
                ordered = list(targets)
                random.Random(seed).shuffle(ordered)
                # Interleave policy variants to reduce systematic timing-order bias.
                methods = list(methods_config)
                random.Random(103 + seed).shuffle(methods)
                for method in methods:
                    if method == "uniform":
                        policy = RoundRobin(ordered, ACTIONS)
                    elif method == "frozen_cost":
                        policy = FrozenGreedy(ordered, ACTIONS, frozen, seed)
                    elif method == "belief_greedy":
                        policy = BeliefGreedy(ordered, ACTIONS, model, seed)
                    else:
                        policy = POMCPPolicy(ordered, ACTIONS, model, seed, simulations=256,
                                             max_depth=6, max_planning_s=.1,
                                             planning_fraction=.1, reserve_quantile=.8,
                                             allow_abandon=method not in ("no_abandon", "combined"),
                                             progressive_widening=method in ("widening", "combined"),
                                             widening_k=2, widening_alpha=.5)
                    result = run_episode(ordered, ACTIONS, ReplayBackend(table), policy, budget, unit, setup)
                    result.update(cohort=cohort, policy=method, seed=seed,
                                  search_trace=getattr(policy, "search_trace", []),
                                  belief_trace=getattr(policy, "belief_trace", []))
                    if method == "combined":
                        assert not result["abandoned_ids"]
                        assert all(s["progressive_widening"] and not s["allow_abandon"] for s in result["search_trace"])
                    episodes.append(result)
                    with (OUT / "episodes.partial.jsonl").open("a") as f:
                        f.write(json.dumps(result) + "\n")
                print(f"{cohort} {unit}={budget} seed={seed} finished", flush=True)
    assert pickle.dumps(model) == frozen_model, "Fitted model changed"
    summaries = []
    for cohort in cohorts:
        for unit, budget in (("attempts", 8), ("attempts", 12), ("seconds", 5), ("seconds", 15)):
            for method in methods_config:
                batch = sorted([e for e in episodes if (e["cohort"], e["unit"], e["budget"], e["policy"]) == (cohort, unit, budget, method)], key=lambda e: e["seed"])
                searches = [s for e in batch for s in e["search_trace"]]
                summaries.append({"cohort": cohort, "unit": unit, "budget": budget, "policy": method,
                                  "certified_by_seed": [e["certified"] for e in batch],
                                  "mean_certified": statistics.mean(e["certified"] for e in batch),
                                  "sd_certified": statistics.pstdev(e["certified"] for e in batch),
                                  "mean_policy_s": statistics.mean(e["policy_s"] for e in batch),
                                  "mean_calls": statistics.mean(e["attempts_observed"] for e in batch),
                                  "mean_abandoned": statistics.mean(len(e["abandoned_ids"]) for e in batch),
                                  "max_overrun_s": max(e["budget_overrun_s"] for e in batch),
                                  "mean_simulations": statistics.mean(s["simulations"] for s in searches) if searches else 0,
                                  "fallback_fraction": statistics.mean(s["fallback_reason"] is not None for s in searches) if searches else 0,
                                  "mean_admitted_actions": statistics.mean(s["admitted_tool_actions"] for s in searches) if searches else 0})
    report = {"config": config, "summaries": summaries,
              "solvable": {c: len({r["statement_id"] for r in rows if r["verification"]["status"] == "certified"}) for c, rows in cohorts.items()}}
    (OUT / "episodes.json").write_text(json.dumps(episodes))
    (OUT / "summary.json").write_text(json.dumps(report, indent=2))
    (ROOT / f"docs/{OUT.name}_results.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Complete: model unchanged", flush=True)


if __name__ == "__main__":
    main()
