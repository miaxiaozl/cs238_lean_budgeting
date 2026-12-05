"""Finite-grid Bayesian truth/difficulty model and POMDP generative simulator.

Each statement has a fixed hidden truth and two conditional success propensities.
Beta-shaped discrete priors approximate continuous Beta priors. Conditional
weights are retained separately under true/false hypotheses; no failure is a
truth label. Tools shift log-odds of success, preserving shared difficulty.
"""
import math
import random
import re
from functools import lru_cache
from collections import Counter, defaultdict
from dataclasses import dataclass, field

from .allocation import Action, Observation, target_group


@lru_cache(maxsize=4096)
def statement_family(statement):
    """Observable syntax only; no labels, solver outcomes, or statement IDs."""
    text = statement.proposition
    if any(token in text for token in ("%", "[MOD", "[ZMOD", "ModEq")):
        return "modular"
    if any(token in text for token in ("sqrt", "sin", "cos", "tan", "exp", "log")):
        return "special_functions"
    if re.search(r"\^\s*(?:[2-9]|\([2-9])|\b[a-zA-Z]\w*\s*\*\s*[a-zA-Z]\w*", text):
        return "polynomial"
    return "linear"


def normalize(weights):
    total = sum(weights)
    if total <= 0 or not math.isfinite(total):
        raise ValueError("Observation has zero or invalid likelihood under model")
    return tuple(w / total for w in weights)


def beta_weights(grid, alpha, beta):
    if alpha <= 0 or beta <= 0 or any(not 0 < x < 1 for x in grid):
        raise ValueError("Invalid Beta grid")
    logs = [(alpha - 1) * math.log(x) + (beta - 1) * math.log1p(-x) for x in grid]
    peak = max(logs)
    return normalize([math.exp(x - peak) for x in logs])


def logistic_shift(p, offset):
    x = math.log(p / (1 - p)) + offset
    return 1 / (1 + math.exp(-x)) if x >= 0 else math.exp(x) / (1 + math.exp(x))


def category(observation):
    return observation.error_category or ("timeout" if observation.status == "timeout" else "failed")


@dataclass(frozen=True)
class StatementBelief:
    truth: float
    prove: tuple[float, ...]
    disprove: tuple[float, ...]
    resolved: bool = False

    def summary(self, grid):
        return {"probability_true": self.truth, "resolved": self.resolved,
                "prove_propensity_if_true": sum(p * w for p, w in zip(grid, self.prove)),
                "disprove_propensity_if_false": sum(p * w for p, w in zip(grid, self.disprove)),
                "probability_prove_hard_if_true": sum(w for p, w in zip(grid, self.prove) if p < .5),
                "probability_disprove_hard_if_false": sum(w for p, w in zip(grid, self.disprove) if p < .5)}


@dataclass
class POMDPModel:
    grid: tuple[float, ...] = tuple((i + .5) / 21 for i in range(21))
    truth_prior: float = .5
    # Keys are (target group, tactic, direction); fallback group is '*'.
    offsets: dict = field(default_factory=dict)
    priors: dict = field(default_factory=dict)  # (group, direction) -> (alpha,beta)
    costs: dict = field(default_factory=dict)
    # Failure distributions: (group, tactic, direction, valid, hard-or-None).
    feedback: dict = field(default_factory=dict)
    use_feedback: bool = True
    fit_metadata: dict = field(default_factory=dict)
    applicability: dict = field(default_factory=dict)
    _hit_cache: dict = field(default_factory=dict, init=False, repr=False)
    _failure_cache: dict = field(default_factory=dict, init=False, repr=False)
    _offset_cache: dict = field(default_factory=dict, init=False, repr=False)

    def __post_init__(self):
        if not self.grid or any(not 0 < p < 1 for p in self.grid) or not 0 <= self.truth_prior <= 1:
            raise ValueError("Invalid latent grid or truth prior")

    def key(self, statement, action):
        return target_group(statement), action.tactic, action.direction

    def offset(self, statement, action):
        g, t, d = self.key(statement, action)
        family = statement_family(statement)
        for key in ((g, family, t, d), ("*", family, t, d)):
            if key in self.applicability:
                probability = self.applicability[key]["probability"]
                a, b = self.priors.get((g, d), self.priors.get(("*", d), (1, 1)))
                center = a / (a + b)
                cache_key = (probability, a, b)
                if cache_key not in self._offset_cache:
                    self._offset_cache[cache_key] = math.log(probability / (1 - probability)) - math.log(center / (1 - center))
                return self._offset_cache[cache_key]
        return self.offsets.get((g, t, d), self.offsets.get(("*", t, d), 0.0))

    def hits(self, statement, action):
        offset = self.offset(statement, action)
        key = (self.grid, offset)
        if key not in self._hit_cache:
            self._hit_cache[key] = tuple(logistic_shift(p, offset) for p in self.grid)
        return self._hit_cache[key]

    def prior(self, statement):
        def weights(direction):
            shapes = self.priors.get((target_group(statement), direction), self.priors.get(("*", direction), (1, 1)))
            return beta_weights(self.grid, *shapes)
        return StatementBelief(self.truth_prior, weights("prove"), weights("disprove"))

    def cost_values(self, statement, action):
        g, t, d = self.key(statement, action)
        return self.costs.get((g, t, d), self.costs.get(("*", t, d), (.05,)))

    def mean_cost(self, statement, action):
        values = self.cost_values(statement, action)
        return sum(values) / len(values)

    def feedback_distribution(self, statement, action, valid, hard):
        if not self.use_feedback:
            return {"failed": 1.0}
        g, t, d = self.key(statement, action)
        hard = hard if valid else None
        for key in ((g, t, d, valid, hard), ("*", t, d, valid, hard),
                    ("*", t, d, valid, None)):
            if key in self.feedback:
                return self.feedback[key]
        return {"failed": .5, "other": .5}

    def feedback_probability(self, statement, action, valid, hard, label):
        if not self.use_feedback:
            return 1.0
        distribution = self.feedback_distribution(statement, action, valid, hard)
        return distribution.get(label, distribution.get("other", 0.0))

    def success_probability(self, statement, belief, action):
        if belief.resolved:
            return 0.0
        correct = belief.truth if action.direction == "prove" else 1 - belief.truth
        weights = belief.prove if action.direction == "prove" else belief.disprove
        return correct * sum(w * h for w, h in zip(weights, self.hits(statement, action)))

    def update(self, statement, belief, action, observation):
        if belief.resolved:
            raise ValueError("Cannot update a resolved statement")
        if action.direction not in ("prove", "disprove") or action.statement_id != statement.id:
            raise ValueError("Invalid statement action")
        if observation.status not in ("certified", "failed", "timeout", "rejected"):
            raise ValueError("Infrastructure/cutoff observations are not mathematical evidence")
        hits = self.hits(statement, action)
        weights = belief.prove if action.direction == "prove" else belief.disprove
        correct_prior = belief.truth if action.direction == "prove" else 1 - belief.truth
        if observation.status == "certified":
            if correct_prior <= 0:
                raise ValueError("Certificate contradicts a zero-probability truth hypothesis")
            updated = normalize([w * p for w, p in zip(weights, hits)])
            correct_posterior = 1.0
        else:
            label = category(observation)
            key = (*self.key(statement, action), self.offset(statement, action), label, self.use_feedback)
            if key not in self._failure_cache:
                self._failure_cache[key] = (
                    tuple((1 - h) * self.feedback_probability(statement, action, True, p < .5, label)
                          for p, h in zip(self.grid, hits)),
                    self.feedback_probability(statement, action, False, None, label))
            likelihood, evidence_wrong = self._failure_cache[key]
            evidence_correct = sum(w * likelihood for w, likelihood in zip(weights, likelihood))
            denominator = correct_prior * evidence_correct + (1 - correct_prior) * evidence_wrong
            if denominator <= 0:
                raise ValueError("Impossible failure observation")
            correct_posterior = correct_prior * evidence_correct / denominator
            updated = (normalize([w * likelihood for w, likelihood in zip(weights, likelihood)])
                       if evidence_correct > 0 else weights)
        truth = correct_posterior if action.direction == "prove" else 1 - correct_posterior
        return StatementBelief(truth, updated if action.direction == "prove" else belief.prove,
                               updated if action.direction == "disprove" else belief.disprove,
                               observation.status == "certified")

    def sample_world(self, statements, beliefs, rng):
        return {s.id: (rng.random() < beliefs[s.id].truth,
                       rng.choices(self.grid, weights=beliefs[s.id].prove)[0],
                       rng.choices(self.grid, weights=beliefs[s.id].disprove)[0]) for s in statements}

    def simulate(self, statement, action, world, rng):
        truth, prove, disprove = world[statement.id]
        valid = truth == (action.direction == "prove")
        propensity = prove if action.direction == "prove" else disprove
        success = valid and rng.random() < logistic_shift(propensity, self.offset(statement, action))
        cost = rng.choice(self.cost_values(statement, action))
        if success:
            return Observation("certified", cost)
        distribution = self.feedback_distribution(statement, action, valid, propensity < .5)
        label = rng.choices(list(distribution), weights=list(distribution.values()))[0]
        return Observation("failed", cost, label)


def fit_model(training_rows, grid_size=21, use_feedback=True, feature_applicability=False):
    """Fit only from training logs; truth labels require an actual certificate.

    Priors have concentration 2 (deliberately broad). Tool offsets and failure
    likelihoods use smoothed counts. Unresolved training truth is never guessed.
    Known certificate labels constrain finite-training prevalence. Unknown labels
    give an identification interval; its midpoint avoids discarding known facts
    or declaring the unresolved targets true/false. It is not a credible interval.
    """
    from .schema import Statement
    truth = {}
    for row in training_rows:
        if row["statement"]["split"] != "train":
            raise ValueError("Non-training row supplied to model fit")
        if row["verification"]["status"] == "certified":
            value = row["direction"] == "prove"
            if row["statement_id"] in truth and truth[row["statement_id"]] != value:
                raise ValueError("Contradictory training certificates")
            truth[row["statement_id"]] = value
    model = POMDPModel(grid=tuple((i + .5) / grid_size for i in range(grid_size)), use_feedback=use_feedback)
    training_ids = {r["statement_id"] for r in training_rows}
    unknown = len(training_ids) - len(truth)
    lower = (1 + sum(truth.values())) / (2 + len(training_ids))
    upper = (1 + sum(truth.values()) + unknown) / (2 + len(training_ids))
    model.truth_prior = (lower + upper) / 2
    action_counts, pooled, costs, rates = defaultdict(Counter), defaultdict(Counter), defaultdict(list), defaultdict(list)
    feature_counts = defaultdict(Counter)
    categories = {"failed", "other", "timeout", "unsolved_goals", "lean_error", "type_mismatch", "unknown_identifier", "heartbeat_limit", "syntax_error", "rejected"}
    for row in training_rows:
        s = Statement.from_dict(row["statement"])
        t, d, g = row["settings"]["tactic"], row["direction"], target_group(s)
        result = row["verification"]
        if result["status"] not in ("certified", "failed", "timeout", "rejected"):
            raise ValueError("Invalid training status")
        cost = result["proof_s"]
        if cost is None or cost <= 0:
            raise ValueError("Missing warm training cost")
        for group in (g, "*"):
            costs[(group, t, d)].append(cost)
        if row["statement_id"] in truth and truth[row["statement_id"]] == (d == "prove"):
            success = result["status"] == "certified"
            rates[row["statement_id"]].append(success)
            for group in (g, "*"):
                action_counts[(group, t, d)]["success" if success else "failure"] += 1
                pooled[(group, d)]["success" if success else "failure"] += 1
                feature_counts[(group, statement_family(s), t, d)]["success" if success else "failure"] += 1
        if result["error_category"]:
            categories.add(result["error_category"])
    for key, values in costs.items():
        # Empirical stochastic cost support, fitted without test runtimes.
        model.costs[key] = tuple(values)
    for key, count in pooled.items():
        mu = (1 + count["success"]) / (2 + sum(count.values()))
        model.priors[key] = (2 * mu, 2 * (1 - mu))
    for (g, t, d), count in action_counts.items():
        mu = (1 + count["success"]) / (2 + sum(count.values()))
        base = pooled[(g, d)]
        center = (1 + base["success"]) / (2 + sum(base.values()))
        model.offsets[(g, t, d)] = math.log(mu / (1 - mu)) - math.log(center / (1 - center))
    if feature_applicability:
        for (g, family, t, d), count in feature_counts.items():
            coarse = action_counts[(g, t, d)]
            prior = (1 + coarse["success"]) / (2 + sum(coarse.values()))
            n = sum(count.values())
            # Four pseudo-observations shrink sparse feature cells toward the
            # training-only coarse estimate; no hard-coded tactic preference.
            probability = (count["success"] + 4 * prior) / (n + 4)
            model.applicability[(g, family, t, d)] = {"probability": probability, "n": n}
    feedback_counts = defaultdict(Counter)
    for row in training_rows:
        if row["statement_id"] not in truth or row["verification"]["status"] == "certified":
            continue
        s = Statement.from_dict(row["statement"])
        t, d, g = row["settings"]["tactic"], row["direction"], target_group(s)
        valid = truth[s.id] == (d == "prove")
        rate = rates[s.id]
        hard = sum(rate) / len(rate) < .5 if valid and rate else None
        label = row["verification"]["error_category"] or ("timeout" if row["verification"]["status"] == "timeout" else "failed")
        keys = {(g, t, d, valid, hard), ("*", t, d, valid, hard), ("*", t, d, valid, None)}
        for key in keys:
            feedback_counts[key][label] += 1
    for key, counts in feedback_counts.items():
        total = sum(counts.values()) + len(categories)
        model.feedback[key] = {label: (counts[label] + 1) / total for label in sorted(categories)}
    model.fit_metadata = {"training_rows": len(training_rows), "certified_truth_labels": len(truth),
                          "true_labels": sum(truth.values()), "false_labels": len(truth) - sum(truth.values()),
                          "unresolved_truth_excluded_from_conditional_fit": len({r['statement_id'] for r in training_rows}) - len(truth),
                          "truth_prior": model.truth_prior,
                          "truth_prior_source": "all_training_certificates" if truth and not unknown else "bounded_partial_training_labels",
                          "training_prevalence_identification_bounds": [lower, upper],
                          "grid_size": grid_size, "feedback_enabled": use_feedback}
    model.fit_metadata.update(feature_applicability=feature_applicability,
                              feature_families=["modular", "polynomial", "special_functions", "linear"],
                              feature_prior_strength=4 if feature_applicability else None)
    return model
