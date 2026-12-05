import math
import unittest

from lean_budgeting.allocation import Action, ControlAction, Observation, ReplayBackend, run_episode
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import POMDPModel, beta_weights, fit_model, logistic_shift
from lean_budgeting.schema import Statement


def information_model():
    """Probe has zero immediate reward but reveals which 2s finish action to use."""
    model = POMDPModel(grid=(.5,), use_feedback=True)
    for tactic, direction, offset, cost in (("probe", "prove", -40, 1),
                                           ("finish", "prove", 40, 2),
                                           ("finish", "disprove", 40, 2)):
        model.offsets[("*", tactic, direction)] = offset
        model.costs[("*", tactic, direction)] = (cost,)
    model.feedback[("*", "probe", "prove", True, None)] = {"signal_true": 1}
    model.feedback[("*", "probe", "prove", False, None)] = {"signal_false": 1}
    return model


class BeliefTests(unittest.TestCase):
    def setUp(self):
        self.s = Statement("x", "True")
        self.model = POMDPModel(grid=(.25, .75), use_feedback=False)
        self.prove = Action("x", "tool", "prove")
        self.disprove = Action("x", "tool", "disprove")

    def test_failure_updates_truth_and_difficulty_by_bayes_rule(self):
        prior = self.model.prior(self.s)
        after = self.model.update(self.s, prior, self.prove, Observation("failed", 1))
        self.assertAlmostEqual(after.truth, 1 / 3)
        self.assertAlmostEqual(after.summary(self.model.grid)["prove_propensity_if_true"], .375)
        self.assertEqual(after.disprove, prior.disprove)
        self.assertFalse(after.resolved)
        both = self.model.update(self.s, after, self.disprove, Observation("failed", 1))
        self.assertAlmostEqual(both.truth, .5)
        self.assertAlmostEqual(both.summary(self.model.grid)["disprove_propensity_if_false"], .375)

    def test_certificate_clamps_truth_and_updates_conditional_difficulty(self):
        prior = self.model.prior(self.s)
        for action, truth in ((self.prove, 1), (self.disprove, 0)):
            result = self.model.update(self.s, prior, action, Observation("certified", 1))
            self.assertEqual(result.truth, truth)
            self.assertTrue(result.resolved)
            weights = result.prove if truth else result.disprove
            self.assertAlmostEqual(sum(p * w for p, w in zip(self.model.grid, weights)), .625)
            with self.assertRaises(ValueError):
                self.model.update(self.s, result, action, Observation("failed", 1))

    def test_failures_never_become_false_certificates(self):
        belief = self.model.prior(self.s)
        for _ in range(50):
            belief = self.model.update(self.s, belief, self.prove, Observation("failed", 1))
        self.assertGreater(belief.truth, 0)
        self.assertFalse(belief.resolved)

    def test_other_statement_and_other_tool_predictions(self):
        p = BeliefGreedy([self.s, Statement("y", "True")], [], self.model)
        before = p.beliefs["y"]
        initial = self.model.success_probability(self.s, p.beliefs["x"], Action("x", "other", "prove"))
        p.observe(self.prove, Observation("failed", 1))
        self.assertEqual(p.beliefs["y"], before)
        after = self.model.success_probability(self.s, p.beliefs["x"], Action("x", "other", "prove"))
        self.assertLess(after, initial)

    def test_feedback_can_reveal_truth_without_certifying(self):
        model = information_model()
        for label, expected in (("signal_true", 1), ("signal_false", 0)):
            result = model.update(self.s, model.prior(self.s), Action("x", "probe", "prove"),
                                  Observation("failed", 1, label))
            self.assertAlmostEqual(result.truth, expected)
            self.assertFalse(result.resolved)

    def test_reject_infrastructure_and_test_rows(self):
        with self.assertRaises(ValueError):
            self.model.update(self.s, self.model.prior(self.s), self.prove, Observation("infrastructure_error", 1))
        with self.assertRaises(ValueError):
            fit_model([{"statement": {"split": "test"}}])

    def test_beta_grid_normalized_and_monotone(self):
        weights = beta_weights(self.model.grid, 4, 1)
        self.assertAlmostEqual(sum(weights), 1)
        self.assertGreater(weights[1], weights[0])

    def test_structured_filter_matches_full_joint_enumeration(self):
        from dataclasses import replace
        m = POMDPModel(grid=(.25, .75), truth_prior=.3)
        for d in ("prove", "disprove"):
            m.feedback[("*", "tool", d, True, True)] = {"signal": .8, "other": .2}
            m.feedback[("*", "tool", d, True, False)] = {"signal": .2, "other": .8}
            m.feedback[("*", "tool", d, False, None)] = {"signal": .5, "other": .5}
        prior = m.prior(self.s)
        obs = Observation("failed", 1, "signal")
        result = m.update(self.s, m.update(self.s, prior, self.prove, obs), self.disprove, obs)
        joint = []
        for truth, zweight in ((True, .3), (False, .7)):
            for i, pp in enumerate(m.grid):
                for j, pd in enumerate(m.grid):
                    weight = zweight * prior.prove[i] * prior.disprove[j]
                    for action, p in ((self.prove, pp), (self.disprove, pd)):
                        valid = truth == (action.direction == "prove")
                        weight *= ((1 - p) if valid else 1) * m.feedback_probability(self.s, action, valid, p < .5, "signal")
                    joint.append((truth, pp, pd, weight))
        total = sum(w for _, _, _, w in joint)
        ztrue = sum(w for z, _, _, w in joint if z)
        zfalse = total - ztrue
        self.assertAlmostEqual(result.truth, ztrue / total)
        self.assertAlmostEqual(result.summary(m.grid)["prove_propensity_if_true"],
                               sum(p * w for z, p, _, w in joint if z) / ztrue)
        self.assertAlmostEqual(result.summary(m.grid)["disprove_propensity_if_false"],
                               sum(p * w for z, _, p, w in joint if not z) / zfalse)

    def test_wrong_direction_can_never_certify_in_simulator(self):
        import random
        m = POMDPModel()
        rng = random.Random(1)
        for _ in range(100):
            self.assertNotEqual(m.simulate(self.s, self.prove, {"x": (False, .99, .99)}, rng).status, "certified")


class PlannerTests(unittest.TestCase):
    def test_lookahead_prefers_informative_zero_reward_probe(self):
        s = Statement("x", "True")
        model = information_model()
        order = [("finish", "prove"), ("finish", "disprove"), ("probe", "prove")]
        available = tuple(Action("x", t, d) for t, d in order)
        greedy = BeliefGreedy([s], order, model)
        greedy.set_budget(3, "seconds")
        self.assertEqual(greedy.choose(available, ()).tactic, "finish")
        for seed in (0, 1, 2):
            planner = POMCPPolicy([s], order, model, seed=seed, simulations=512, max_depth=3, max_planning_s=None)
            planner.set_budget(3, "seconds")
            choice = planner.choose(available, ())
            self.assertEqual(choice, Action("x", "probe", "prove"))

    def test_no_affordable_action_stops(self):
        s = Statement("x", "True")
        model = information_model()
        planner = POMCPPolicy([s], [], model, simulations=32)
        planner.set_budget(.1, "seconds")
        self.assertEqual(planner.choose((Action("x", "finish", "prove"),), ()), ControlAction("stop"))

    def test_control_actions_dispatch_no_workers_and_do_not_change_truth(self):
        class Abandon:
            def choose(self, available, history):
                return ControlAction("abandon", available[0].statement_id)
        class NoBackend:
            def execute(self, action):
                raise AssertionError("Control action dispatched a tool")
        result = run_episode([Statement("x", "True")], [("tool", "prove")], NoBackend(), Abandon(), 3)
        self.assertEqual(result["abandoned_ids"], ["x"])
        self.assertEqual(result["certified"], 0)
        self.assertEqual(result["spent"], 0)

    def test_search_is_reproducible_and_only_returns_available_or_control(self):
        s = Statement("x", "True")
        available = (Action("x", "tool", "prove"), Action("x", "tool", "disprove"))
        decisions = []
        for _ in range(2):
            p = POMCPPolicy([s], [], POMDPModel(use_feedback=False), seed=9, simulations=64, max_planning_s=None)
            p.set_budget(2, "attempts")
            decisions.append(p.choose(available, ()))
        self.assertEqual(decisions[0], decisions[1])
        self.assertTrue(decisions[0] in available or isinstance(decisions[0], ControlAction))


if __name__ == "__main__":
    unittest.main()
