"""Small budgeted tool-selection experiment, independent of the execution backend.

Policies receive target text, available actions and revealed observations only.
The first model learns a success-rate/cost distribution per target group and tool;
it is a one-step Bayesian allocator, not the proposal's full truth/difficulty POMDP.
"""
import copy
import random
import time
from collections import defaultdict
from dataclasses import asdict, dataclass
from typing import Protocol

from .schema import Statement


@dataclass(frozen=True)
class Action:
    statement_id: str
    tactic: str
    direction: str


@dataclass(frozen=True)
class Observation:
    status: str
    cost_s: float
    error_category: str | None = None


@dataclass(frozen=True)
class ControlAction:
    kind: str  # stop or abandon; these do not dispatch a worker
    statement_id: str | None = None


def target_group(statement: Statement) -> str:
    domain = "real" if "ℝ" in statement.proposition else "nat" if "ℕ" in statement.proposition else "other"
    shape = "quantified" if "∀" in statement.proposition else "closed"
    return f"{domain}/{shape}"


class Backend(Protocol):
    def execute(self, action: Action) -> Observation: ...


class ReplayBackend:
    def __init__(self, table: dict[Action, Observation]):
        self._table = dict(table)

    def execute(self, action):
        return self._table[action]


class LiveBackend:
    """Same controller can dispatch actual Python workers (attempt budgets)."""
    def __init__(self, worker, statements, callback=None):
        self.worker = worker
        self.statements = {s.id: s for s in statements}
        self.callback = callback

    def execute(self, action):
        attempt = self.worker.attempt(self.statements[action.statement_id], action.direction, action.tactic)
        if self.callback:
            self.callback(self.statements[action.statement_id], attempt)
        result = attempt.verification
        if result.status in ("infrastructure_error", "generation_error"):
            raise RuntimeError(f"Worker infrastructure failed: {result.stderr}")
        return Observation(result.status, max(result.proof_s or attempt.elapsed_s, 1e-6), result.error_category)


@dataclass
class Arm:
    successes: int = 0
    failures: int = 0
    cost_sum: float = 0.0

    def update(self, observation):
        if observation.status not in ("certified", "failed", "timeout", "rejected"):
            raise ValueError(f"Not a mathematical outcome: {observation.status}")
        if observation.cost_s <= 0:
            raise ValueError("Costs must be positive")
        self.successes += observation.status == "certified"
        self.failures += observation.status != "certified"
        self.cost_sum += observation.cost_s

    def mean_probability(self):
        return (1 + self.successes) / (2 + self.successes + self.failures)

    def mean_cost(self):
        # One initial 50ms pseudo-observation prevents zero-cost or unseen arms.
        return max((0.05 + self.cost_sum) / (1 + self.successes + self.failures), 1e-4)


class Beliefs:
    def __init__(self):
        self.arms = defaultdict(Arm)

    def arm(self, statement, action):
        return self.arms[(target_group(statement), action.tactic, action.direction)]

    def observe(self, statement, action, observation):
        self.arm(statement, action).update(observation)


class RoundRobin:
    """Fixed action order; one action on each unresolved target per round."""
    name = "uniform"

    def __init__(self, statements, action_order, beliefs=None, seed=0):
        self.statements = {s.id: s for s in statements}
        self.order = [s.id for s in statements]
        self.action_order = action_order
        self.cursor = 0

    def choose(self, available, history):
        for offset in range(len(self.order)):
            index = (self.cursor + offset) % len(self.order)
            choices = [a for a in available if a.statement_id == self.order[index]]
            if choices:
                self.cursor = (index + 1) % len(self.order)
                return min(choices, key=lambda a: self.action_order.index((a.tactic, a.direction)))
        raise RuntimeError("No action available")

    def observe(self, action, observation):
        pass


class TrainedRoundRobin(RoundRobin):
    """Strong static baseline: training success/cost ordering, no test updates."""
    name = "trained_static"

    def __init__(self, statements, action_order, beliefs, seed=0):
        super().__init__(statements, action_order)
        self.beliefs = copy.deepcopy(beliefs)

    def choose(self, available, history):
        action = super().choose(available, history)
        choices = [a for a in available if a.statement_id == action.statement_id]
        def score(a):
            arm = self.beliefs.arm(self.statements[a.statement_id], a)
            return arm.mean_probability() / arm.mean_cost()
        return max(choices, key=score)


class ThompsonAllocator(RoundRobin):
    name = "adaptive_thompson"

    def __init__(self, statements, action_order, beliefs, seed=0):
        super().__init__(statements, action_order)
        self.beliefs = copy.deepcopy(beliefs)
        self.rng = random.Random(seed)

    def choose(self, available, history):
        sampled = {}
        tried = defaultdict(int)
        for action, _ in history:
            tried[action.statement_id] += 1
        scores = []
        for action in available:
            statement = self.statements[action.statement_id]
            key = (target_group(statement), action.tactic, action.direction)
            if key not in sampled:
                arm = self.beliefs.arm(statement, action)
                sampled[key] = self.rng.betavariate(1 + arm.successes, 1 + arm.failures) / arm.mean_cost()
            scores.append((sampled[key], -tried[action.statement_id], -self.order.index(action.statement_id), action))
        return max(scores, key=lambda row: row[:3])[3]

    def observe(self, action, observation):
        self.beliefs.observe(self.statements[action.statement_id], action, observation)


class FrozenGreedy(ThompsonAllocator):
    """Frozen global success/cost ranking isolates scheduling from online learning."""
    name = "frozen_greedy"

    def choose(self, available, history):
        tried = defaultdict(int)
        for action, _ in history:
            tried[action.statement_id] += 1
        def score(action):
            arm = self.beliefs.arm(self.statements[action.statement_id], action)
            return (arm.mean_probability() / arm.mean_cost(), -tried[action.statement_id],
                    -self.order.index(action.statement_id))
        return max(available, key=score)

    def observe(self, action, observation):
        pass


def run_episode(statements, action_order, backend, policy, budget, unit="attempts", setup_s=0.0,
                *, action_filter=None):
    """Budget excludes shared setup, which is added explicitly to reported totals.

    seconds mode is a replay model of recorded warm verification time, not live
    end-to-end runtime. A cutoff consumes remaining time and reveals no result.
    Policy overhead is charged in seconds mode. Attempt mode charges one call.
    """
    if budget <= 0 or setup_s < 0 or unit not in ("attempts", "seconds"):
        raise ValueError("Invalid budget")
    if unit == "attempts" and not float(budget).is_integer():
        raise ValueError("Attempt budgets must be whole numbers")
    if unit == "seconds" and isinstance(backend, LiveBackend):
        raise ValueError("Live backend currently supports attempt budgets only")
    available = [Action(s.id, tactic, direction) for s in statements for tactic, direction in action_order
                 if action_filter is None or action_filter(s, tactic, direction)]
    history = []
    resolved = set()
    abandoned = set()
    spent = policy_s = 0.0
    trace = []
    while available and spent < budget:
        if hasattr(policy, "set_budget"):
            policy.set_budget(budget - spent, unit)
        started = time.perf_counter()
        action = policy.choose(tuple(available), tuple(history))
        overhead = time.perf_counter() - started
        policy_s += overhead
        if not isinstance(action, ControlAction) and action not in available:
            raise ValueError("Policy chose an unavailable or repeated action")
        if unit == "seconds":
            # Preserve actual elapsed thought time; never hide an overrun by clamping.
            spent += overhead
            if spent >= budget:
                trace.append({"action": asdict(action), "spent": spent,
                              "status": "planning_budget_exhausted", "certified": len(resolved)})
                break
        if isinstance(action, ControlAction):
            if action.kind == "stop":
                trace.append({"action": asdict(action), "spent": spent, "status": "stopped", "certified": len(resolved)})
                break
            if action.kind != "abandon" or not any(a.statement_id == action.statement_id for a in available):
                raise ValueError("Invalid control action")
            abandoned.add(action.statement_id)
            available = [a for a in available if a.statement_id != action.statement_id]
            trace.append({"action": asdict(action), "spent": spent, "status": "abandoned", "certified": len(resolved)})
            if hasattr(policy, "observe_control"):
                policy.observe_control(action)
            continue
        observation = backend.execute(action)
        if observation.cost_s <= 0:
            raise ValueError("Invalid observed cost")
        if observation.status not in ("certified", "failed", "timeout", "rejected"):
            raise RuntimeError("Infrastructure failure is not a policy outcome")
        cost = 1.0 if unit == "attempts" else observation.cost_s
        if cost > budget - spent:
            spent = budget
            trace.append({"action": asdict(action), "spent": spent, "status": "budget_cutoff",
                          "certified": len(resolved)})
            break  # Never reveal the unavailable full attempt outcome to policy.
        spent += cost
        history.append((action, observation))
        update_started = time.perf_counter()
        policy.observe(action, observation)
        if observation.status == "certified":
            resolved.add(action.statement_id)
            available = [a for a in available if a.statement_id != action.statement_id]
        else:
            available.remove(action)
        update_s = time.perf_counter() - update_started
        policy_s += update_s
        if unit == "seconds":
            spent += update_s
        trace.append({"action": asdict(action), "spent": spent, "status": observation.status,
                      "certified": len(resolved)})
    return {"unit": unit, "budget": budget, "spent": spent, "certified": len(resolved),
            "attempts_observed": len(history), "resolved_ids": sorted(resolved), "trace": trace,
            "abandoned_ids": sorted(abandoned),
            "policy_s": policy_s, "shared_setup_s": setup_s,
            "budget_overrun_s": max(0.0, spent - budget) if unit == "seconds" else 0.0,
            "total_modeled_s": setup_s + spent if unit == "seconds" else None}
