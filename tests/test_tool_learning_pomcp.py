import copy
import pickle
import unittest

from lean_budgeting.allocation import Action, Observation, ReplayBackend, run_episode
from lean_budgeting.learning import ToolLearningPOMCP, ToolLearningStatementGreedy
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import POMDPModel
from lean_budgeting.schema import Statement


def _stmt(sid, prop):
    return Statement(sid, "test", "test", "test", (), (), prop, "test")


class ToolLearningPOMCPTests(unittest.TestCase):
    def setUp(self):
        self.stmts = [
            _stmt("s1", "∀ n : ℕ, n + 0 = n"),
            _stmt("s2", "∀ n : ℕ, 0 + n = n"),
            _stmt("s3", "(3 : ℕ) + 2 = 6"),
            _stmt("s4", "(4 : ℕ) + 2 = 7"),
        ]
        self.actions = [("omega", "prove"), ("omega", "disprove"), ("norm_num", "prove"), ("norm_num", "disprove")]
        self.model = POMDPModel()

    def test_identical_initial_estimates_with_matched_controls(self):
        base_greedy = BeliefGreedy(self.stmts, self.actions, self.model, seed=0)
        tl_greedy = ToolLearningStatementGreedy(self.stmts, self.actions, self.model, seed=0)
        base_pomcp = POMCPPolicy(self.stmts, self.actions, self.model, seed=0, simulations=16)
        tl_pomcp = ToolLearningPOMCP(self.stmts, self.actions, self.model, seed=0, simulations=16)
        for s in self.stmts:
            for t, d in self.actions:
                a = Action(s.id, t, d)
                self.assertAlmostEqual(
                    base_greedy.score(a, base_greedy.beliefs, "attempts"),
                    tl_greedy.score(a, tl_greedy.beliefs, "attempts"),
                )
                self.assertAlmostEqual(
                    base_pomcp.score(a, base_pomcp.beliefs, "attempts"),
                    tl_pomcp.score(a, tl_pomcp.beliefs, "attempts"),
                )

    def test_shared_model_updates_without_mutating_input_model(self):
        before = pickle.dumps(self.model)
        tl_greedy = ToolLearningStatementGreedy(self.stmts, self.actions, self.model, seed=0)
        a1 = Action("s1", "omega", "prove")
        a2 = Action("s2", "omega", "prove")
        p_before = tl_greedy.model.success_probability(self.stmts[1], tl_greedy.beliefs["s2"], a2)
        tl_greedy.observe(a1, Observation("certified", 0.02))
        p_after = tl_greedy.model.success_probability(self.stmts[1], tl_greedy.beliefs["s2"], a2)
        # Certifying s1 with omega/prove should boost s2 (same group nat/quantified) for omega/prove.
        self.assertGreater(p_after, p_before)
        self.assertEqual(tl_greedy.updates, 1)
        # Original model must remain completely unmutated.
        self.assertEqual(pickle.dumps(self.model), before)

    def test_zero_overrun_and_cutoff_does_not_update(self):
        table = {}
        for s in self.stmts:
            for t, d in self.actions:
                is_true = s.id in ("s1", "s2")
                ok = (d == "prove") if is_true else (d == "disprove")
                status = "certified" if (ok and t == "omega") else "failed"
                table[Action(s.id, t, d)] = Observation(status, 0.25)
        policy = ToolLearningPOMCP(
            self.stmts, self.actions, self.model, seed=1,
            simulations=32, max_depth=4, max_planning_s=0.05, planning_fraction=0.1,
        )
        res = run_episode(self.stmts, self.actions, ReplayBackend(table), policy, budget=1.0, unit="seconds")
        self.assertEqual(res["budget_overrun_s"], 0.0)
        self.assertEqual(policy.updates, res["attempts_observed"])


if __name__ == "__main__":
    unittest.main()
