import copy
import time
import unittest
from unittest.mock import patch

from lean_budgeting.allocation import Action, ControlAction, Observation, ReplayBackend, run_episode
from lean_budgeting.pomcp import POMCPPolicy
from lean_budgeting.pomdp_model import POMDPModel, statement_family, fit_model
from lean_budgeting.schema import Statement


class DeadlineTests(unittest.TestCase):
    def test_zero_thinking_budget_returns_valid_greedy_fallback(self):
        s = Statement("x", "True")
        actions = (Action("x", "tool", "prove"), Action("x", "tool", "disprove"))
        p = POMCPPolicy([s], [], POMDPModel(), simulations=1000000, max_planning_s=0)
        p.set_budget(8, "attempts")
        chosen = p.choose(actions, ())
        self.assertIn(chosen, actions)
        trace = p.search_trace[-1]
        self.assertTrue(trace["deadline_hit"])
        self.assertEqual(trace["simulations"], 0)
        self.assertEqual(trace["fallback_reason"], "incomplete_root_exploration")

    def test_deadline_is_checked_inside_search_not_only_between_decisions(self):
        s = Statement("x", "True")
        p = POMCPPolicy([s], [], POMDPModel(), simulations=1000000, max_planning_s=.004)
        p.set_budget(10, "attempts")
        clock = iter(i * .001 for i in range(1000))
        with patch("lean_budgeting.pomcp.time.perf_counter", side_effect=lambda: next(clock)):
            chosen = p.choose((Action("x", "tool", "prove"),), ())
        self.assertIsInstance(chosen, Action)
        self.assertTrue(p.search_trace[-1]["deadline_hit"])
        self.assertLess(p.search_trace[-1]["simulations"], 1000000)

    def test_reserves_time_for_tool_and_bounds_planning_fraction(self):
        s = Statement("x", "True")
        m = POMDPModel(costs={("*", "tool", "prove"): (.02,)})
        p = POMCPPolicy([s], [], m, simulations=1000000, max_planning_s=.1)
        p.set_budget(.03, "seconds")
        before = time.perf_counter()
        p.choose((Action("x", "tool", "prove"),), ())
        elapsed = time.perf_counter() - before
        self.assertLessEqual(p.search_trace[-1]["planning_limit_s"], .003001)
        self.assertEqual(p.search_trace[-1]["tool_reserve_s"], .02)
        self.assertLess(elapsed, .1)  # generous scheduler tolerance, not a hard-RT claim

    def test_controller_exposes_overrun_instead_of_clamping_it_away(self):
        s = Statement("x", "True")
        class Slow:
            def choose(self, available, history):
                time.sleep(.02)
                return available[0]
        class NoCalls:
            def execute(self, action):
                raise AssertionError("Tool executed after budget was exhausted")
        result = run_episode([s], [("tool", "prove")], NoCalls(), Slow(), .005, "seconds")
        self.assertGreater(result["spent"], .005)
        self.assertGreater(result["budget_overrun_s"], 0)
        self.assertEqual(result["attempts_observed"], 0)
        self.assertEqual(result["trace"][0]["status"], "planning_budget_exhausted")


class ApplicabilityTests(unittest.TestCase):
    def test_features_use_syntax_not_ids(self):
        self.assertEqual(statement_family(Statement("a", "∀ n : ℕ, n % 5 < 5")), "modular")
        self.assertEqual(statement_family(Statement("arbitrary", "∀ n : ℕ, n % 5 < 5")), "modular")
        self.assertEqual(statement_family(Statement("x", "∀ x : ℝ, 0 ≤ (x + 2)^2")), "polynomial")
        self.assertEqual(statement_family(Statement("x", "Real.sin x ≤ 1")), "special_functions")
        self.assertEqual(statement_family(Statement("x", "∀ x : ℝ, x ≤ x + 2")), "linear")

    def test_failure_cache_does_not_mix_feature_families(self):
        modular = Statement("m", "∀ n : ℕ, n % 5 < 5")
        linear = Statement("l", "∀ n : ℕ, n < n + 1")
        m = POMDPModel(use_feedback=False)
        for family, probability in (("modular", .9), ("linear", .1)):
            m.applicability[("nat/quantified", family, "tool", "prove")] = {"probability": probability, "n": 4}
        pristine = copy.deepcopy(m)
        m.update(modular, m.prior(modular), Action("m", "tool", "prove"), Observation("failed", 1))
        mixed = m.update(linear, m.prior(linear), Action("l", "tool", "prove"), Observation("failed", 1))
        expected = pristine.update(linear, pristine.prior(linear), Action("l", "tool", "prove"), Observation("failed", 1))
        self.assertEqual(mixed, expected)

    def test_training_only_feature_fit_recovers_different_tool_applicability(self):
        from dataclasses import asdict
        s = Statement("train", "∀ n : ℕ, n % 5 < 5", split="train")
        rows = []
        for tool, status in (("omega", "certified"), ("linarith", "failed")):
            rows.append({"statement_id": s.id, "statement": asdict(s), "direction": "prove",
                         "settings": {"tactic": tool},
                         "verification": {"status": status, "proof_s": .01, "error_category": None}})
        m = fit_model(rows, feature_applicability=True)
        target = Statement("unseen", "∀ k : ℕ, k % 7 < 7")
        prior = m.prior(target)
        self.assertGreater(m.success_probability(target, prior, Action(target.id, "omega", "prove")),
                           m.success_probability(target, prior, Action(target.id, "linarith", "prove")))
        invalid = copy.deepcopy(rows)
        invalid[0]["statement"]["split"] = "validation"
        with self.assertRaises(ValueError):
            fit_model(invalid, feature_applicability=True)

    def test_unknown_training_label_does_not_erase_known_truth_information(self):
        from dataclasses import asdict
        rows = []
        for i, status in enumerate(("certified", "certified", "failed")):
            s = Statement(str(i), "True", split="train")
            rows.append({"statement_id": s.id, "statement": asdict(s), "direction": "prove",
                         "settings": {"tactic": "tool"},
                         "verification": {"status": status, "proof_s": .01, "error_category": None}})
        m = fit_model(rows, feature_applicability=True)
        self.assertEqual(m.fit_metadata["unresolved_truth_excluded_from_conditional_fit"], 1)
        self.assertEqual(m.fit_metadata["training_prevalence_identification_bounds"], [.6, .8])
        self.assertAlmostEqual(m.truth_prior, .7)


if __name__ == "__main__":
    unittest.main()
