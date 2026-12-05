"""Matched frozen/online controls for the offline-data experiment."""
import copy
import random
from collections import Counter

from .allocation import target_group
from .pomcp import BeliefGreedy


class ToolRatePolicy:
    """Same initial arm estimates; only updating and sampling differ.

    Attempts maximize success probability; seconds maximize success / mean cost.
    Each chosen observation updates its arm once, with no inferred truth label.
    """

    def __init__(self, statements, beliefs, seed=0, mode="frozen"):
        if mode not in ("frozen", "online_greedy", "thompson"):
            raise ValueError("Unknown learning mode")
        self.statements = {s.id: s for s in statements}
        self.order = {s.id: i for i, s in enumerate(statements)}
        self.beliefs = copy.deepcopy(beliefs)
        self.rng = random.Random(seed)
        self.mode = mode
        self.unit = "attempts"
        self.updates = 0

    def set_budget(self, remaining, unit):
        self.unit = unit

    def choose(self, available, history):
        tried = Counter(a.statement_id for a, _ in history)
        samples = {}
        def score(action):
            s = self.statements[action.statement_id]
            arm = self.beliefs.arm(s, action)
            key = (target_group(s), action.tactic, action.direction)
            if self.mode == "thompson":
                if key not in samples:
                    samples[key] = self.rng.betavariate(1 + arm.successes, 1 + arm.failures)
                probability = samples[key]
            else:
                probability = arm.mean_probability()
            cost = 1 if self.unit == "attempts" else arm.mean_cost()
            return probability / cost, -tried[action.statement_id], -self.order[action.statement_id]
        return max(available, key=score)

    def observe(self, action, observation):
        if self.mode != "frozen":
            self.beliefs.observe(self.statements[action.statement_id], action, observation)
            self.updates += 1


class FrozenStatementGreedy(BeliefGreedy):
    """Same statement model and ranking as BeliefGreedy, without filtering."""

    def observe(self, action, observation):
        pass
