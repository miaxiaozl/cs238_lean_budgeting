"""Matched frozen/online controls for the offline-data experiment."""
import copy
import math
import random
from collections import Counter, defaultdict

from .allocation import target_group
from .pomcp import BeliefGreedy, POMCPPolicy
from .pomdp_model import StatementBelief, logistic_shift, statement_family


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


class _OnlineSharedToolModelMixin:
    """Adds leak-free online shared tool-rate, cost, and group-truth learning.

    Initializes identically to the underlying training-fitted POMDPModel, then
    updates only the episode-local copy of `self.model` from observed outcomes:
      1. Shared warm action costs for (group, tactic, direction) and (*, tactic, direction).
      2. Shared conditional tool success rates via fractional Bayesian updates
         weighted by the statement's posterior direction-validity probability.
      3. Shared group-level truth prevalence from certified statements, applied
         only to unattempted unresolved statements in the same syntactic group.
    """

    def _init_shared_learning(self):
        self.updates = 0
        self._attempted_ids = set()
        self._initial_truth_prior = self.model.truth_prior
        self._n_train_cert = int(self.model.fit_metadata.get("certified_truth_labels", 0))
        self._prior_strength = 2.0 + 0.5 * self._n_train_cert
        self._initial_offsets = {}
        self._initial_applicability = {k: dict(v) for k, v in self.model.applicability.items()}
        self._online_arm_s = defaultdict(float)
        self._online_arm_f = defaultdict(float)
        self._online_feat_s = defaultdict(float)
        self._online_feat_f = defaultdict(float)
        self._group_true = defaultdict(float)
        self._group_false = defaultdict(float)

    def _update_shared_model(self, action, observation):
        statement = self.statements[action.statement_id]
        self._attempted_ids.add(statement.id)
        g = target_group(statement)
        t, d = action.tactic, action.direction
        family = statement_family(statement)

        # 1. Online shared cost update.
        for key in ((g, t, d), ("*", t, d)):
            existing = self.model.costs.get(key, (0.05,))
            self.model.costs[key] = tuple(existing) + (observation.cost_s,)

        # 2. Fractional Bayesian update for shared conditional tool ability.
        after = self.beliefs[statement.id]
        if observation.status == "certified":
            ds, df = 1.0, 0.0
        else:
            q_valid = after.truth if d == "prove" else 1.0 - after.truth
            ds, df = 0.0, q_valid

        arm_key = (g, t, d)
        if arm_key not in self._initial_offsets:
            self._initial_offsets[arm_key] = self.model.offsets.get(
                arm_key, self.model.offsets.get(("*", t, d), 0.0))
        a, b = self.model.priors.get((g, d), self.model.priors.get(("*", d), (1.0, 1.0)))
        center = a / (a + b)
        p0 = logistic_shift(center, self._initial_offsets[arm_key])
        self._online_arm_s[arm_key] += ds
        self._online_arm_f[arm_key] += df
        m = self._prior_strength
        p_new = (m * p0 + self._online_arm_s[arm_key]) / (m + self._online_arm_s[arm_key] + self._online_arm_f[arm_key])
        p_new = min(max(p_new, 1e-4), 1.0 - 1e-4)
        self.model.offsets[arm_key] = math.log(p_new / (1.0 - p_new)) - math.log(center / (1.0 - center))

        # Keep feature-applicability table in sync if present for this (g, family, t, d).
        feat_key = (g, family, t, d)
        if feat_key in self._initial_applicability:
            f0 = self._initial_applicability[feat_key]["probability"]
            n0 = float(self._initial_applicability[feat_key].get("n", 0))
            mf = 4.0 + n0
            self._online_feat_s[feat_key] += ds
            self._online_feat_f[feat_key] += df
            pf = (mf * f0 + self._online_feat_s[feat_key]) / (mf + self._online_feat_s[feat_key] + self._online_feat_f[feat_key])
            pf = min(max(pf, 1e-4), 1.0 - 1e-4)
            self.model.applicability[feat_key] = {
                "probability": pf,
                "n": n0 + self._online_feat_s[feat_key] + self._online_feat_f[feat_key],
            }

        # 3. Online group truth prevalence from observed certificates -> unattempted peers only.
        if observation.status == "certified":
            if d == "prove":
                self._group_true[g] += 1.0
            else:
                self._group_false[g] += 1.0
            mt = self._prior_strength
            p_true_g = (mt * self._initial_truth_prior + self._group_true[g]) / (
                mt + self._group_true[g] + self._group_false[g])
            p_true_g = min(max(p_true_g, 1e-4), 1.0 - 1e-4)
            for sid, other in self.statements.items():
                if sid not in self._attempted_ids and not self.beliefs[sid].resolved and target_group(other) == g:
                    b_other = self.beliefs[sid]
                    self.beliefs[sid] = StatementBelief(p_true_g, b_other.prove, b_other.disprove, False)

        # Invalidate model caches so subsequent scoring/simulations see updated rates.
        self.model._hit_cache.clear()
        self.model._failure_cache.clear()
        self.model._offset_cache.clear()
        self.updates += 1


class ToolLearningStatementGreedy(_OnlineSharedToolModelMixin, BeliefGreedy):
    """Statement-belief greedy with online shared tool-rate, cost, and group-truth learning."""
    name = "statement_tool_learning"

    def __init__(self, statements, action_order, model, seed=0, **kwargs):
        super().__init__(statements, action_order, model, seed, **kwargs)
        self._init_shared_learning()

    def observe(self, action, observation):
        super().observe(action, observation)
        self._update_shared_model(action, observation)


class ToolLearningPOMCP(_OnlineSharedToolModelMixin, POMCPPolicy):
    """POMCP with the exact same online shared tool-rate learning as ToolLearningStatementGreedy."""
    name = "pomcp_tool_learning"

    def __init__(self, statements, action_order, model, seed=0, **kwargs):
        super().__init__(statements, action_order, model, seed, **kwargs)
        self._init_shared_learning()

    def observe(self, action, observation):
        super().observe(action, observation)
        self._update_shared_model(action, observation)
