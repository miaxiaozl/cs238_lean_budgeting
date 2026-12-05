"""Root-sampled POMCP with UCT history search and exact grid belief updates.

The simulator never receives test outcome tables. Search is rebuilt at each real
decision; latent truth/difficulty stay fixed within each simulation. Budget and
available tools are observed state. Rollouts use the updated belief, not latent
truth. This is finite-horizon approximate planning, not a greedy score renamed.
"""
import copy
import math
import random
from dataclasses import dataclass, field

from .allocation import Action, ControlAction
from .pomdp_model import category


STOP = ControlAction("stop")


@dataclass
class Edge:
    visits: int = 0
    value: float = 0.0
    children: dict = field(default_factory=dict)


@dataclass
class Node:
    visits: int = 0
    edges: dict = field(default_factory=dict)


class BeliefGreedy:
    name = "statement_belief_greedy"

    def __init__(self, statements, action_order, model, seed=0, **_):
        self.statements = {s.id: s for s in statements}
        self.model = copy.deepcopy(model)
        self.beliefs = {s.id: self.model.prior(s) for s in statements}
        self.rng = random.Random(seed)
        self.remaining = float("inf")
        self.unit = "attempts"
        self.belief_trace = []
        self.search_trace = []

    def set_budget(self, remaining, unit):
        self.remaining, self.unit = remaining, unit

    def score(self, action, beliefs, unit):
        statement = self.statements[action.statement_id]
        success = self.model.success_probability(statement, beliefs[action.statement_id], action)
        cost = 1 if unit == "attempts" else self.model.mean_cost(statement, action)
        return success / max(cost, 1e-6)

    def choose(self, available, history):
        if not available:
            return STOP
        affordable = [a for a in available if self.unit == "attempts" or
                      min(self.model.cost_values(self.statements[a.statement_id], a)) <= self.remaining]
        if not affordable:
            return STOP
        return max(affordable, key=lambda a: self.score(a, self.beliefs, self.unit))

    def observe(self, action, observation):
        statement = self.statements[action.statement_id]
        before = self.beliefs[action.statement_id]
        after = self.model.update(statement, before, action, observation)
        self.beliefs[action.statement_id] = after
        self.belief_trace.append({"statement_id": statement.id, "tactic": action.tactic,
                                  "direction": action.direction, "status": observation.status,
                                  "error_category": observation.error_category,
                                  "before": before.summary(self.model.grid),
                                  "after": after.summary(self.model.grid)})


class StatementThompson(BeliefGreedy):
    name = "statement_belief_thompson"

    def choose(self, available, history):
        if not available:
            return STOP
        world = self.model.sample_world(list(self.statements.values()), self.beliefs, self.rng)
        def score(action):
            statement = self.statements[action.statement_id]
            truth, prove, disprove = world[statement.id]
            if truth != (action.direction == "prove"):
                return 0.0
            from .pomdp_model import logistic_shift
            hit = logistic_shift(prove if action.direction == "prove" else disprove,
                                 self.model.offset(statement, action))
            cost = 1 if self.unit == "attempts" else self.model.mean_cost(statement, action)
            return hit / max(cost, 1e-6)
        return max(available, key=score)


class POMCPPolicy(BeliefGreedy):
    name = "pomcp"

    def __init__(self, statements, action_order, model, seed=0, simulations=256,
                 max_depth=6, exploration=1.0, max_candidates=None):
        super().__init__(statements, action_order, model, seed)
        if simulations < 1 or max_depth < 1:
            raise ValueError("Positive search limits required")
        self.simulations, self.max_depth = simulations, max_depth
        self.exploration, self.max_candidates = exploration, max_candidates

    def _choices(self, available, beliefs, remaining):
        affordable = [a for a in available if self.unit == "attempts" or
                      min(self.model.cost_values(self.statements[a.statement_id], a)) <= remaining]
        affordable.sort(key=lambda a: self.score(a, beliefs, self.unit), reverse=True)
        if self.max_candidates is not None:
            affordable = affordable[:self.max_candidates]
        # Abandonment changes the observed unresolved set, never the truth label.
        ids = sorted({a.statement_id for a in available})
        return tuple(affordable) + tuple(ControlAction("abandon", i) for i in ids) + (STOP,)

    def _step(self, action, available, beliefs, remaining, world):
        if isinstance(action, ControlAction):
            if action.kind == "stop":
                return (), beliefs, remaining, 0, ("stop",)
            rest = tuple(a for a in available if a.statement_id != action.statement_id)
            return rest, beliefs, remaining, 0, ("abandon", action.statement_id)
        statement = self.statements[action.statement_id]
        observation = self.model.simulate(statement, action, world, self.rng)
        cost = 1 if self.unit == "attempts" else observation.cost_s
        if cost > remaining:
            return (), beliefs, 0, 0, ("cutoff",)
        after = dict(beliefs)
        after[statement.id] = self.model.update(statement, beliefs[statement.id], action, observation)
        success = observation.status == "certified"
        rest = tuple(a for a in available if (a.statement_id != statement.id if success else a != action))
        # Finite cost bins permit history branching with continuous logged costs.
        cost_bin = 0 if self.unit == "attempts" else round(math.log2(max(cost, 1e-6) * 1000))
        key = (observation.status, category(observation) if self.model.use_feedback else "binary", cost_bin)
        return rest, after, remaining - cost, int(success), key

    def _rollout(self, available, beliefs, remaining, world, depth):
        if not available or remaining <= 0 or depth >= self.max_depth:
            return 0.0
        choices = [a for a in self._choices(available, beliefs, remaining) if isinstance(a, Action)]
        if not choices:
            return 0.0
        # Only observable beliefs enter action selection; world enters simulator only.
        action = max(choices, key=lambda a: self.score(a, beliefs, self.unit))
        rest, after, budget, reward, _ = self._step(action, available, beliefs, remaining, world)
        return reward + self._rollout(rest, after, budget, world, depth + 1)

    def _simulate(self, node, available, beliefs, remaining, world, depth):
        if not available or remaining <= 0 or depth >= self.max_depth:
            return 0.0
        choices = self._choices(available, beliefs, remaining)
        for action in choices:
            node.edges.setdefault(action, Edge())
        unvisited = [a for a in choices if node.edges[a].visits == 0]
        if unvisited:
            # Prior-ordered expansion but all actions are visited before UCT reuse.
            action = unvisited[0]
        else:
            log_n = math.log(max(node.visits, 1))
            action = max(choices, key=lambda a: node.edges[a].value + self.exploration *
                         math.sqrt(log_n / node.edges[a].visits))
        edge = node.edges[action]
        rest, after, budget, reward, key = self._step(action, available, beliefs, remaining, world)
        if key not in edge.children:
            edge.children[key] = Node()
            future = self._rollout(rest, after, budget, world, depth + 1)
        else:
            future = self._simulate(edge.children[key], rest, after, budget, world, depth + 1)
        value = reward + future
        node.visits += 1
        edge.visits += 1
        edge.value += (value - edge.value) / edge.visits
        return value

    def choose(self, available, history):
        if not available or self.remaining <= 0:
            return STOP
        root = Node()
        statements = [self.statements[i] for i in sorted({a.statement_id for a in available})]
        for _ in range(self.simulations):
            world = self.model.sample_world(statements, self.beliefs, self.rng)
            self._simulate(root, tuple(available), self.beliefs, self.remaining, world, 0)
        # Standard robust root choice by visit count; stop wins zero-value ties.
        if not any(edge.value > 0 for edge in root.edges.values()):
            chosen = STOP
        else:
            chosen = max(root.edges, key=lambda a: (root.edges[a].visits, root.edges[a].value))
        from dataclasses import asdict
        self.search_trace.append({"remaining_budget": self.remaining, "unit": self.unit,
                                  "simulations": self.simulations, "max_depth": self.max_depth,
                                  "selected": asdict(chosen),
                                  "root": [{"action": asdict(a), "visits": e.visits, "value": e.value}
                                           for a, e in root.edges.items()]})
        return chosen
