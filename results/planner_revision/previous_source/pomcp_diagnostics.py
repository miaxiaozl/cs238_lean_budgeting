"""Paired fixed-model search-effort study and offline losing-decision audit.

No Lean/model API calls. Ground-truth replay outcomes are used by the execution
backend and *post-episode audit only*, never passed into the planner. Core source,
model parameters, examples, horizons, and seeds stay fixed across search counts.
"""
import argparse
import dataclasses
import hashlib
import json
import random
import statistics
import time
from collections import Counter
from pathlib import Path

from lean_budgeting.allocation import Action, ControlAction, ReplayBackend, run_episode
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.schema import Statement
if __package__:
    from .pomdp_pilot import ACTIONS, policy, training
else:
    from pomdp_pilot import ACTIONS, policy, training

ROOT = Path(__file__).resolve().parents[1]


def canonical(value):
    if isinstance(value, dict):
        return {"map": [[canonical(k), canonical(v)] for k, v in sorted(value.items(), key=lambda x: repr(x[0]))]}
    if isinstance(value, (tuple, list)):
        return [canonical(x) for x in value]
    return value


def model_signature(model):
    data = {f.name: getattr(model, f.name) for f in dataclasses.fields(model) if not f.name.startswith("_")}
    return hashlib.sha256(json.dumps(canonical(data), sort_keys=True).encode()).hexdigest()


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode_action(data):
    return ControlAction(**data) if "kind" in data else Action(**data)


class TimedPOMCP(POMCPPolicy):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.decision_clocks = []

    def choose(self, available, history):
        wall, cpu = time.perf_counter(), time.process_time()
        result = super().choose(available, history)
        self.decision_clocks.append({"wall_s": time.perf_counter() - wall,
                                     "cpu_s": time.process_time() - cpu})
        return result


def clocks(result, searches, table):
    completed_tool_s = sum(table[decode_action(t["action"])].cost_s for t in result["trace"]
                           if t["status"] in ("certified", "failed", "timeout", "rejected"))
    accounted = result["policy_s"] + completed_tool_s
    overrun = max(0.0, accounted - result["budget"]) if result["unit"] == "seconds" else 0.0
    return {"completed_tool_s": completed_tool_s, "planning_wall_s": result["policy_s"],
            "planning_overrun_s": overrun,
            "searches_without_executed_action": max(0, len(searches) - len(result["trace"]))}


def audit(result, searches, statements, model, table, frozen_baseline):
    """Reconstruct the observable state; reveal future results only for audit."""
    lookup = {s.id: s for s in statements}
    beliefs = {s.id: model.prior(s) for s in statements}
    available = [Action(s.id, t, d) for s in statements for t, d in ACTIONS]
    history, decisions = [], []
    for index, trace in enumerate(result["trace"]):
        chosen = decode_action(trace["action"])
        search = searches[index]
        if search["selected"] != trace["action"]:
            raise AssertionError("Decision/search alignment changed")
        # Same-history comparators: no counterfactual outcomes enter these choices.
        greedy = BeliefGreedy(statements, ACTIONS, model)
        greedy.beliefs = dict(beliefs)
        greedy.set_budget(search["remaining_budget"], result["unit"])
        greedy_action = greedy.choose(tuple(available), tuple(history))
        frozen_action = frozen_baseline.choose(tuple(available), tuple(history))
        edges = {decode_action(e["action"]): e for e in search["root"]}
        def describe(action):
            data = {"action": dataclasses.asdict(action)}
            if action in edges:
                data.update(visits=edges[action]["visits"], model_future_reward=edges[action]["value"])
            if isinstance(action, Action):
                s = lookup[action.statement_id]
                data.update(predicted_immediate_success=model.success_probability(s, beliefs[s.id], action),
                            predicted_cost_s=model.mean_cost(s, action),
                            offline_actual_status=table[action].status, offline_actual_cost_s=table[action].cost_s)
            return data
        winners = [a for a in available if table[a].status == "certified"]
        row = {"decision": index, "remaining_budget": search["remaining_budget"],
               "root_candidates": len(edges), "selected": describe(chosen),
               "belief_greedy_same_history": describe(greedy_action),
               "frozen_same_history": describe(frozen_action),
               "offline_immediately_successful_options": len(winners),
               "selected_status": trace["status"]}
        if isinstance(chosen, Action):
            row["selected_statement_belief"] = beliefs[chosen.statement_id].summary(model.grid)
        elif chosen.kind == "abandon":
            remaining = [a for a in available if a.statement_id == chosen.statement_id]
            row["abandoned_statement_belief"] = beliefs[chosen.statement_id].summary(model.grid)
            row["offline_remaining_certifying_actions"] = [dataclasses.asdict(a) for a in remaining if table[a].status == "certified"]
        decisions.append(row)
        if trace["status"] in ("budget_cutoff", "stopped"):
            break
        if trace["status"] == "abandoned":
            available = [a for a in available if a.statement_id != chosen.statement_id]
            continue
        observation = table[chosen]
        if observation.status != trace["status"]:
            raise AssertionError("Changed outcome table")
        s = lookup[chosen.statement_id]
        beliefs[s.id] = model.update(s, beliefs[s.id], chosen, observation)
        history.append((chosen, observation))
        if observation.status == "certified":
            available = [a for a in available if a.statement_id != s.id]
        else:
            available.remove(chosen)
    return decisions, beliefs


def losses(result, baseline, statements, table, beliefs):
    lost = sorted(set(baseline["resolved_ids"]) - set(result["resolved_ids"]))
    gained = sorted(set(result["resolved_ids"]) - set(baseline["resolved_ids"]))
    output = []
    lookup = {s.id: s for s in statements}
    for identifier in lost:
        attempts = [t for t in result["trace"] if t["action"].get("statement_id") == identifier]
        trials = [t for t in attempts if "tactic" in t["action"]]
        why = ("abandoned" if identifier in result["abandoned_ids"] else
               "never_attempted" if not trials else "unsuccessful_tools_or_direction")
        if any(t["status"] == "budget_cutoff" and table[decode_action(t["action"])].status == "certified" for t in trials):
            why = "budget_cutoff_on_certifying_action"
        attempted = {decode_action(t["action"]) for t in trials if t["status"] != "budget_cutoff"}
        winning = [a for a in table if a.statement_id == identifier and table[a].status == "certified"]
        if any(a in attempted for a in winning):
            raise AssertionError("A certified target was not counted")
        baseline_win = next(t for t in baseline["trace"] if t["status"] == "certified" and t["action"]["statement_id"] == identifier)
        output.append({"statement_id": identifier, "proposition": lookup[identifier].proposition,
                       "reason": why, "pomcp_attempts": attempts,
                       "baseline_certifying_action": baseline_win["action"],
                       "offline_certifying_actions": [dataclasses.asdict(a) for a in winning],
                       "final_truth_probability": beliefs[identifier].truth})
    return {"missed_vs_baseline": output, "gained_vs_baseline": gained,
            "net_certification_deficit": len(lost) - len(gained)}


def load_inputs():
    from lean_budgeting.allocation import Observation
    source = ROOT / "results/pomdp_pilot"
    manifest = json.loads((source / "manifest.json").read_text())
    statements = [Statement.from_dict(r) for r in manifest["config"]["statements"]
                  if r["source"] != "internlm/Lean-Workbook"]
    ids = {s.id for s in statements}
    rows = [json.loads(l) for l in (source / "attempts.jsonl").read_text().splitlines()]
    table = {Action(r["statement_id"], r["settings"]["tactic"], r["direction"]):
             Observation(r["verification"]["status"], r["verification"]["proof_s"], r["verification"]["error_category"])
             for r in rows if r["statement_id"] in ids}
    if set(table) != {Action(s.id, t, d) for s in statements for t, d in ACTIONS}:
        raise ValueError("Incomplete controlled test table")
    _, old_beliefs, model = training()
    return statements, table, old_beliefs, model, manifest


def summarize(jobs):
    groups = {}
    for job in jobs:
        key = (job["unit"], job["budget"], job["simulations"])
        groups.setdefault(key, []).append(job)
    summary = []
    for (unit, budget, simulations), rows in sorted(groups.items()):
        summary.append({"unit": unit, "budget": budget, "simulations": simulations, "seeds": len(rows),
                        "mean_certified": statistics.mean(r["episode"]["certified"] for r in rows),
                        "std_certified": statistics.pstdev(r["episode"]["certified"] for r in rows),
                        "per_seed_certified": {str(r["seed"]): r["episode"]["certified"] for r in rows},
                        "mean_calls": statistics.mean(r["episode"]["attempts_observed"] for r in rows),
                        "mean_planning_wall_s": statistics.mean(r["clock"]["planning_wall_s"] for r in rows),
                        "mean_planning_cpu_s": statistics.mean(sum(c["cpu_s"] for c in r["decision_clocks"]) for r in rows),
                        "mean_planning_overrun_s": statistics.mean(r["clock"]["planning_overrun_s"] for r in rows),
                        "max_planning_overrun_s": max(r["clock"]["planning_overrun_s"] for r in rows),
                        "mean_searches_without_action": statistics.mean(r["clock"]["searches_without_executed_action"] for r in rows),
                        "mean_abandoned": statistics.mean(len(r["episode"]["abandoned_ids"]) for r in rows)})
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=ROOT / "results/pomcp_diagnostics")
    parser.add_argument("--seeds", type=int, default=5)
    args = parser.parse_args()
    if args.seeds < 1:
        parser.error("seeds must be positive")
    out = args.output_dir.resolve()
    (out / "jobs").mkdir(parents=True, exist_ok=True)
    statements, table, old_beliefs, model, source_manifest = load_inputs()
    signature = model_signature(model)
    inputs = [ROOT / "results/allocation_pilot/attempts.jsonl", ROOT / "results/pomdp_pilot/attempts.jsonl"]
    core = [ROOT / f"src/lean_budgeting/{f}.py" for f in ("pomcp", "pomdp_model", "allocation")]
    config = {"model_sha256": signature, "files": {str(p.relative_to(ROOT)): file_hash(p) for p in inputs + core},
              "seeds": list(range(args.seeds)), "simulations": [256, 1024, 4096],
              "budgets": [["attempts", 8], ["seconds", 5], ["seconds", 15]],
              "depth": 6, "exploration": 1, "feedback": True, "candidate_cap": None,
              "cohort": [s.id for s in statements], "runner_version": 1}
    config_sha = hashlib.sha256(json.dumps(config, sort_keys=True).encode()).hexdigest()
    manifest_path = out / "manifest.json"
    if manifest_path.exists() and json.loads(manifest_path.read_text())["config_sha256"] != config_sha:
        raise RuntimeError("Configuration changed; preserve old run and choose another output-dir")
    manifest_path.write_text(json.dumps({"config": config, "config_sha256": config_sha,
                                        "scope": "Replay of existing real Lean checks; no new Lean/API calls",
                                        "shared_setup_s": source_manifest["shared_setup_s"]}, indent=2))
    baselines = {}
    for seed in range(args.seeds):
        ordered = list(statements)
        random.Random(seed).shuffle(ordered)
        for unit, budget in config["budgets"]:
            for name in ("frozen_cost", "belief_greedy"):
                p = policy(name, ordered, model, old_beliefs, seed, 256)
                result = run_episode(ordered, ACTIONS, ReplayBackend(table), p, budget, unit)
                baselines[(seed, unit, budget, name)] = result
    (out / "baselines.json").write_text(json.dumps([{"seed": k[0], "unit": k[1], "budget": k[2], "policy": k[3],
                                                   "episode": v} for k, v in baselines.items()], indent=2))
    specs = [(n, seed, unit, budget) for n in config["simulations"] for seed in config["seeds"] for unit, budget in config["budgets"]]
    random.Random(238).shuffle(specs)  # interleave effort levels to reduce run-order timing bias
    jobs = []
    original = json.loads((ROOT / "results/pomdp_pilot/episodes.json").read_text())
    for number, (n, seed, unit, budget) in enumerate(specs, 1):
        path = out / "jobs" / f"n{n}_{unit}{budget}_seed{seed}.json"
        if path.exists():
            job = json.loads(path.read_text())
            if job["config_sha256"] != config_sha:
                raise ValueError("Mismatched cached job")
        else:
            ordered = list(statements)
            random.Random(seed).shuffle(ordered)
            p = TimedPOMCP(ordered, ACTIONS, model, seed, simulations=n, max_depth=6, exploration=1, max_candidates=None)
            started = time.perf_counter()
            result = run_episode(ordered, ACTIONS, ReplayBackend(table), p, budget, unit,
                                 setup_s=source_manifest["shared_setup_s"])
            elapsed = time.perf_counter() - started
            if model_signature(model) != signature or model_signature(p.model) != signature:
                raise AssertionError("Fitted model parameters changed")
            if n == 256 and unit == "attempts" and seed < 5:
                old = next(r for r in original if r["cohort"] == "controlled" and r["policy"] == "pomcp_feedback" and
                           r["unit"] == "attempts" and r["budget"] == 8 and r["seed"] == seed)
                if result["trace"] != old["trace"]:
                    raise AssertionError("256-simulation replay no longer reproduces original decisions")
            same_history_frozen = policy("frozen_cost", ordered, model, old_beliefs, seed, 256)
            decisions, final_beliefs = audit(result, p.search_trace, ordered, p.model, table, same_history_frozen)
            comparisons = {name: losses(result, baselines[(seed, unit, budget, name)], ordered, table, final_beliefs)
                           for name in ("frozen_cost", "belief_greedy")}
            job = {"config_sha256": config_sha, "simulations": n, "seed": seed, "unit": unit, "budget": budget,
                   "episode": result, "evaluation_wall_s": elapsed, "decision_clocks": p.decision_clocks,
                   "clock": clocks(result, p.search_trace, table), "decisions": decisions,
                   "baseline_comparisons": comparisons, "searches": p.search_trace,
                   "belief_updates": p.belief_trace}
            path.write_text(json.dumps(job, indent=2))
        jobs.append(job)
        print(f"{number}/{len(specs)} n={n} seed={seed} {unit}={budget}: certified={job['episode']['certified']} "
              f"planning={job['clock']['planning_wall_s']:.3f}s overrun={job['clock']['planning_overrun_s']:.3f}s", flush=True)
        (out / "summary.partial.json").write_text(json.dumps(summarize(jobs), indent=2))
    baseline_summaries = []
    for unit, budget in config["budgets"]:
        for name in ("frozen_cost", "belief_greedy"):
            rows = [baselines[(seed, unit, budget, name)] for seed in config["seeds"]]
            baseline_summaries.append({"unit": unit, "budget": budget, "policy": name,
                                       "mean_certified": statistics.mean(r["certified"] for r in rows),
                                       "mean_planning_wall_s": statistics.mean(r["policy_s"] for r in rows)})
    report = {"config": config, "config_sha256": config_sha, "summary": summarize(jobs),
              "baselines": baseline_summaries, "jobs": len(jobs),
              "limits": ["five paired seeds and eight related handcrafted statements",
                         "one fixed recorded outcome and cost per action, not repeated live timing trials",
                         "model, horizon, rollout, stopping rules and controller are unchanged",
                         "seconds budgets charge thinking time but fixed search calls can overrun before returning"]}
    (out / "summary.json").write_text(json.dumps(report, indent=2))
    print(json.dumps(report["summary"], indent=2), flush=True)


if __name__ == "__main__":
    main()
