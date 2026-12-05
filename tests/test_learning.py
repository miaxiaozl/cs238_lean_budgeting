import copy
import unittest

from lean_budgeting.allocation import Action, Beliefs, Observation, ReplayBackend, run_episode
from lean_budgeting.learning import FrozenStatementGreedy, ToolRatePolicy
from lean_budgeting.pomcp import BeliefGreedy
from lean_budgeting.pomdp_model import fit_model
from lean_budgeting.schema import Statement


class LearningTests(unittest.TestCase):
    def setUp(self):
        self.targets = [Statement("a", "True"), Statement("b", "True")]
        self.actions = [Action("a", "one", "prove"), Action("a", "two", "prove")]

    def test_frozen_and_online_start_identical_then_only_online_learns(self):
        b = Beliefs()
        b.observe(self.targets[0], self.actions[0], Observation("certified", .1))
        saved = copy.deepcopy(b.arms)
        frozen = ToolRatePolicy(self.targets, b)
        online = ToolRatePolicy(self.targets, b, mode="online_greedy")
        self.assertEqual(frozen.choose(self.actions, []), online.choose(self.actions, []))
        # Looking up an unseen arm lazily inserts its unchanged prior.
        frozen_before = copy.deepcopy(frozen.beliefs.arms)
        frozen.observe(self.actions[0], Observation("failed", .5))
        online.observe(self.actions[0], Observation("failed", .5))
        self.assertEqual(b.arms, saved)
        self.assertEqual(frozen.beliefs.arms, frozen_before)
        self.assertEqual(online.beliefs.arm(self.targets[0], self.actions[0]).failures, 1)
        # Online evidence transfers to another statement in the same group.
        self.assertEqual(online.beliefs.arm(self.targets[1], Action("b", "one", "prove")).failures, 1)

    def test_call_budget_does_not_rank_by_runtime(self):
        b = Beliefs()
        b.observe(self.targets[0], self.actions[0], Observation("certified", 10))
        b.observe(self.targets[0], self.actions[1], Observation("failed", .001))
        p = ToolRatePolicy(self.targets, b)
        p.set_budget(8, "attempts")
        self.assertEqual(p.choose(self.actions, []), self.actions[0])
        p.set_budget(5, "seconds")
        self.assertEqual(p.choose(self.actions, []), self.actions[1])

    def test_no_offline_data_has_no_tool_specific_statistics(self):
        b = Beliefs()
        p = ToolRatePolicy(self.targets, b)
        for a in self.actions:
            arm = p.beliefs.arm(self.targets[0], a)
            self.assertEqual((arm.successes, arm.failures, arm.mean_probability(), arm.mean_cost()), (0, 0, .5, .05))
        m = fit_model([], feature_applicability=True)
        self.assertEqual(m.truth_prior, .5)
        self.assertFalse(m.costs or m.offsets or m.applicability or m.feedback)

    def test_statement_controls_start_identical_only_filter_updates(self):
        m = fit_model([], feature_applicability=True)
        f = FrozenStatementGreedy(self.targets, [], m)
        u = BeliefGreedy(self.targets, [], m)
        self.assertEqual(f.beliefs, u.beliefs)
        self.assertEqual(f.choose(self.actions, []), u.choose(self.actions, []))
        before = copy.deepcopy(u.beliefs)
        obs = Observation("failed", .1)
        f.observe(self.actions[0], obs)
        u.observe(self.actions[0], obs)
        self.assertEqual(f.beliefs, before)
        self.assertNotEqual(u.beliefs["a"], before["a"])
        self.assertEqual(u.beliefs["b"], before["b"])

    def test_zero_data_exploration_is_charged_and_cutoff_reveals_nothing(self):
        p = ToolRatePolicy(self.targets, Beliefs(), mode="online_greedy")
        table = {Action(s.id, "one", "prove"): Observation("failed", 1) for s in self.targets}
        result = run_episode(self.targets, [("one", "prove")], ReplayBackend(table), p, 1)
        self.assertEqual(result["attempts_observed"], 1)
        self.assertEqual(p.updates, 1)
        p = ToolRatePolicy(self.targets, Beliefs(), mode="online_greedy")
        run_episode(self.targets, [("one", "prove")], ReplayBackend(table), p, .01, "seconds")
        self.assertEqual(p.updates, 0)


if __name__ == "__main__":
    unittest.main()
