"""Replay cheap-first, belief greedy, and POMCP on a fixed mixed-tool attempt log."""

import argparse
import hashlib
import json
import math
import random
import statistics
from collections import defaultdict
from pathlib import Path

from lean_budgeting.allocation import Action, Observation, ReplayBackend, RoundRobin, run_episode
from lean_budgeting.counterexample import ACTION as WITNESS_ACTION, TACTIC as WITNESS_TACTIC, applicable
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import fit_model
from lean_budgeting.schema import Statement


DIRECTIONS = ("prove", "disprove")
TACTICS = ("norm_num", "omega", "linarith", "nlinarith", "llm")
ACTIONS = tuple((tactic, direction) for tactic in TACTICS for direction in DIRECTIONS)
SHARED_PASS = tuple(("norm_num", direction) for direction in DIRECTIONS)
POLICIES = {"cheap_first": RoundRobin, "greedy": BeliefGreedy, "pomcp": POMCPPolicy}
POMCP_OPTIONS = {"simulations": 256, "max_depth": 6, "max_planning_s": 0.1, "planning_fraction": 0.1}
OUTCOMES = {"certified", "failed", "timeout", "rejected"}


def actions(with_counterexample):
    return (*ACTIONS[:-2], WITNESS_ACTION, *ACTIONS[-2:]) if with_counterexample else ACTIONS


def action_is_applicable(statement, tactic, direction):
    return tactic != WITNESS_TACTIC or (direction == WITNESS_ACTION[1] and applicable(statement))


def read_rows(paths):
    for path in paths:
        for line in path.read_text().splitlines():
            if line.strip():
                yield json.loads(line)


def tactic_for(row):
    return "llm" if row["worker"] == "llm" else row["settings"].get("tactic")


def observation_for(row, tactic, unit, assumed_llm_generation_s):
    verification = row["verification"]
    status = verification["status"]
    if status not in OUTCOMES:
        raise ValueError(f"{row['statement_id']} has an infrastructure or invalid outcome: {status}")
    check_s = verification.get("proof_s")
    if check_s is None and status == "rejected":
        check_s = verification["elapsed_s"]
    if check_s is None or not math.isfinite(check_s) or check_s < 0:
        raise ValueError(f"Missing or invalid verification timing for {row['statement_id']}")
    generation_s = 0.0
    if tactic == "llm":
        generation_s = row.get("generation_s")
        if generation_s is None:
            generation_s = assumed_llm_generation_s
        if generation_s is None and unit == "seconds":
            raise ValueError("Timed replay requires logged LLM generation time or --assumed-llm-generation-s")
        if generation_s is None:
            generation_s = 0.0  # Call budgets charge one action regardless of duration.
        if not math.isfinite(generation_s) or generation_s < 0:
            raise ValueError(f"Invalid LLM generation timing for {row['statement_id']}")
    setup_s = 0.0
    if tactic == WITNESS_TACTIC:
        setup_s = row["settings"].get("search_setup_s")
        if setup_s is None or not math.isfinite(setup_s) or setup_s < 0:
            raise ValueError(f"Missing or invalid witness setup timing for {row['statement_id']}")
    return Observation(status, max(check_s + generation_s + setup_s, 1e-6), verification.get("error_category"))


def load_evaluation(target_file, logs, unit, assumed_llm_generation_s, with_counterexample=False):
    statements = [Statement.from_dict(row) for row in read_rows([target_file])]
    by_id = {statement.id: statement for statement in statements}
    if not statements or len(by_id) != len(statements):
        raise ValueError("Provide a nonempty target list with unique statement IDs")
    order = actions(with_counterexample)
    tactics = {tactic for tactic, _ in order}
    table = {}
    for row in read_rows(logs):
        tactic = tactic_for(row)
        identifier = row["statement_id"]
        if identifier not in by_id or tactic not in tactics:
            continue
        if by_id[identifier] != Statement.from_dict(row["statement"]):
            raise ValueError(f"Logged proposition or metadata differs from target {identifier}")
        action = Action(identifier, tactic, row["direction"])
        if action in table:
            raise ValueError(f"Expected one logged sample per action, found duplicate {action}")
        table[action] = observation_for(row, tactic, unit, assumed_llm_generation_s)
    expected = {Action(statement.id, *pair) for statement in statements for pair in order
                if action_is_applicable(statement, *pair)}
    if table.keys() != expected:
        missing = sorted((a.statement_id, a.tactic, a.direction) for a in expected - table.keys())
        extra = sorted((a.statement_id, a.tactic, a.direction) for a in table.keys() - expected)
        raise ValueError(f"Incomplete action table. Missing: {missing}. Unexpected: {extra}")
    return statements, table


def load_model(statements, logs, unit, assumed_llm_generation_s, with_counterexample=False):
    evaluation_ids = {statement.id for statement in statements}
    evaluation_text = {statement.proposition for statement in statements}
    training = []
    tactics = {tactic for tactic, _ in actions(with_counterexample)}
    for row in read_rows(logs):
        statement = row["statement"]
        tactic = tactic_for(row)
        if statement["split"] != "train" or tactic not in tactics:
            continue
        if row["statement_id"] in evaluation_ids or statement["proposition"] in evaluation_text:
            raise ValueError(f"Evaluation target appears in the training rows: {row['statement_id']}")
        observation = observation_for(row, tactic, unit, assumed_llm_generation_s)
        training.append({**row, "settings": {**row["settings"], "tactic": tactic},
                         "verification": {**row["verification"], "proof_s": observation.cost_s}})
    model = fit_model(training, feature_applicability=True)
    if unit == "seconds" and assumed_llm_generation_s is not None:
        for direction in DIRECTIONS:
            model.costs.setdefault(("*", "llm", direction), (0.05 + assumed_llm_generation_s,))
    return model, sum(row["settings"]["tactic"] == "llm" for row in training)


class SharedCheapPass:
    """Make the same cheap attempts first while passing observations to the policy."""

    def __init__(self, statements, policy):
        self.screen = RoundRobin(statements, SHARED_PASS)
        self.policy = policy

    def set_budget(self, remaining, unit):
        if hasattr(self.policy, "set_budget"):
            self.policy.set_budget(remaining, unit)

    def choose(self, available, history):
        if self.screen is not None:
            screen_actions = tuple(action for action in available if (action.tactic, action.direction) in SHARED_PASS)
            if screen_actions:
                return self.screen.choose(screen_actions, history)
            self.screen = None
        return self.policy.choose(available, history)

    def observe(self, action, observation):
        self.policy.observe(action, observation)

    def observe_control(self, action):
        if hasattr(self.policy, "observe_control"):
            self.policy.observe_control(action)


def compare(statements, table, model, budgets, unit, seeds, shared_cheap_pass=False,
            with_counterexample=False):
    episodes = []
    grouped = defaultdict(list)
    order = actions(with_counterexample)
    fixed_order = order[-2:] + order[:-2] if shared_cheap_pass else order
    for budget in budgets:
        for seed in seeds:
            ordered = statements.copy()
            random.Random(seed).shuffle(ordered)
            for name, policy_class in POLICIES.items():
                if name == "cheap_first":
                    policy = policy_class(ordered, fixed_order)
                    if shared_cheap_pass:
                        name = "fixed_escalation"
                else:
                    options = POMCP_OPTIONS if name == "pomcp" else {}
                    policy = policy_class(ordered, order, model, seed, **options)
                if shared_cheap_pass:
                    policy = SharedCheapPass(ordered, policy)
                episode = run_episode(ordered, order, ReplayBackend(table), policy, budget, unit,
                                      action_filter=action_is_applicable)
                episode.update(policy=name, seed=seed)
                episodes.append(episode)
                grouped[budget, name].append(episode)
    summary = [
        {"budget": budget, "policy": name, "certificates_by_seed": [r["certified"] for r in group],
         "mean_certified": statistics.mean(r["certified"] for r in group),
         "mean_policy_s": statistics.mean(r["policy_s"] for r in group)}
        for (budget, name), group in grouped.items()
    ]
    return summary, episodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", required=True, type=Path, help="JSONL Statement records")
    parser.add_argument("--evaluation-log", required=True, action="append", type=Path)
    parser.add_argument("--training-log", action="append", type=Path, default=[])
    parser.add_argument("--unit", choices=("attempts", "seconds"), default="seconds")
    parser.add_argument("--budgets", required=True, type=float, nargs="+")
    parser.add_argument("--seeds", type=int, default=5, help="Number of paired seeds, starting at zero")
    parser.add_argument("--assumed-llm-generation-s", type=float,
                        help="Sensitivity analysis only, used for rows without measured LLM generation time")
    parser.add_argument("--shared-cheap-pass", action="store_true",
                        help="Start with the same norm_num pass; the fixed policy then tries model calls first")
    parser.add_argument("--with-counterexample", action="store_true",
                        help="Add bounded numeric witness search on supported disproof targets")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.seeds < 1 or len(set(args.budgets)) != len(args.budgets) or any(
        not math.isfinite(b) or b <= 0 or (args.unit == "attempts" and not b.is_integer())
        for b in args.budgets
    ):
        parser.error("Give at least one seed and distinct positive budgets (whole numbers for attempts)")
    assumed = args.assumed_llm_generation_s
    if assumed is not None and (args.unit != "seconds" or not math.isfinite(assumed) or assumed < 0):
        parser.error("Assumed generation time must be finite and nonnegative, and requires seconds mode")
    if args.output.exists():
        parser.error(f"Output already exists: {args.output}")
    try:
        statements, table = load_evaluation(args.targets, args.evaluation_log, args.unit, assumed,
                                            args.with_counterexample)
        model, llm_training_count = load_model(statements, args.training_log, args.unit, assumed,
                                               args.with_counterexample)
    except ValueError as error:
        parser.error(str(error))
    seeds = list(range(args.seeds))
    summary, episodes = compare(statements, table, model, args.budgets, args.unit, seeds,
                                args.shared_cheap_pass, args.with_counterexample)
    paths = [args.targets, *args.evaluation_log, *args.training_log]
    payload = {
        "unit": args.unit, "budgets": args.budgets, "seeds": seeds, "actions": actions(args.with_counterexample),
        "targets": [s.id for s in statements], "pomcp": POMCP_OPTIONS,
        "common_cheap_pass": SHARED_PASS if args.shared_cheap_pass else (),
        "reachable_with_logged_actions": len({a.statement_id for a, o in table.items() if o.status == "certified"}),
        "llm_training_rows": llm_training_count, "model_fit": model.fit_metadata,
        "assumed_llm_generation_s": assumed,
        "seconds_scope": ("Warm Lean checks plus LLM generation, witness preparation when used, "
                          "and policy time. Shared startup excluded."),
        "llm_cost_priors_s": {d: list(model.costs.get(("*", "llm", d), (0.05,))) for d in DIRECTIONS},
        "inputs_sha256": {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in paths},
        "summary": summary, "episodes": episodes,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as stream:
        json.dump(payload, stream, indent=2)
        stream.write("\n")
    for row in summary:
        print(f"{row['budget']:g} {args.unit:<8} {row['policy']:<11} {row['mean_certified']:.2f} certificates")


if __name__ == "__main__":
    main()
