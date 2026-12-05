import copy
import unittest

from lean_budgeting.allocation import (Action, Beliefs, FrozenGreedy, LiveBackend, Observation, ReplayBackend,
                                      RoundRobin, ThompsonAllocator, TrainedRoundRobin, run_episode)
from lean_budgeting.schema import Statement


class AllocationTests(unittest.TestCase):
    def setUp(self):
        self.targets = [Statement("a", "True"), Statement("b", "False")]
        self.order = [("simp", "prove"), ("simp", "disprove")]
        self.table = {Action("a", "simp", "prove"): Observation("certified", .2),
                      Action("a", "simp", "disprove"): Observation("failed", .1),
                      Action("b", "simp", "prove"): Observation("failed", .1),
                      Action("b", "simp", "disprove"): Observation("certified", .3)}

    def run_policy(self, policy_type, budget, unit="attempts"):
        policy = policy_type(self.targets, self.order, Beliefs(), seed=0)
        return run_episode(self.targets, self.order, ReplayBackend(self.table), policy, budget, unit)

    def test_resolved_target_removed_no_duplicate_reward(self):
        result = self.run_policy(RoundRobin, 10)
        self.assertEqual(result["certified"], 2)
        self.assertEqual(result["attempts_observed"], 3)
        self.assertEqual(result["spent"], 3)

    def test_uniform_round_robin_and_one_attempt_limit(self):
        result = self.run_policy(RoundRobin, 2)
        self.assertEqual([x["action"]["statement_id"] for x in result["trace"]], ["a", "b"])
        self.assertEqual(self.run_policy(RoundRobin, 1)["attempts_observed"], 1)

    def test_seconds_cutoff_hides_full_outcome(self):
        policy = RoundRobin(self.targets, self.order)
        observed = []
        policy.observe = lambda action, observation: observed.append(observation)
        result = run_episode(self.targets, self.order, ReplayBackend(self.table), policy, .05, "seconds", setup_s=2)
        self.assertEqual(observed, [])
        self.assertEqual(result["certified"], 0)
        self.assertEqual(result["spent"], .05)
        self.assertAlmostEqual(result["total_modeled_s"], 2.05)
        self.assertEqual(result["trace"][0]["status"], "budget_cutoff")

    def test_failed_proof_does_not_establish_falsity(self):
        result = self.run_policy(RoundRobin, 2)
        self.assertEqual(result["resolved_ids"], ["a"])

    def test_training_beliefs_are_copied_not_mutated_by_test(self):
        beliefs = Beliefs()
        beliefs.observe(self.targets[0], Action("a", "simp", "prove"), Observation("certified", .1))
        before = copy.deepcopy(beliefs.arms)
        policy = ThompsonAllocator(self.targets, self.order, beliefs, seed=0)
        run_episode(self.targets, self.order, ReplayBackend(self.table), policy, 4)
        self.assertEqual(dict(before), dict(beliefs.arms))

    def test_frozen_baseline_does_not_update_its_model(self):
        beliefs = Beliefs()
        policy = FrozenGreedy(self.targets, self.order, beliefs)
        arm = policy.beliefs.arm(self.targets[0], Action("a", "simp", "prove"))
        before = copy.deepcopy(arm)
        run_episode(self.targets, self.order, ReplayBackend(self.table), policy, 4)
        self.assertEqual(arm, before)

    def test_no_repeated_actions_and_seed_reproducibility(self):
        one, two = self.run_policy(ThompsonAllocator, 4), self.run_policy(ThompsonAllocator, 4)
        self.assertEqual(one["trace"], two["trace"])
        actions = [tuple(x["action"].values()) for x in one["trace"]]
        self.assertEqual(len(actions), len(set(actions)))

    def test_changing_hidden_unused_outcome_does_not_change_first_choice(self):
        other = dict(self.table)
        other[Action("b", "simp", "disprove")] = Observation("failed", 100)
        decisions = []
        for table in (self.table, other):
            p = ThompsonAllocator(self.targets, self.order, Beliefs(), seed=4)
            r = run_episode(self.targets, self.order, ReplayBackend(table), p, 1)
            decisions.append(r["trace"][0]["action"])
        self.assertEqual(decisions[0], decisions[1])

    def test_infrastructure_errors_not_counted_as_solver_failures(self):
        table = dict(self.table)
        table[Action("a", "simp", "prove")] = Observation("infrastructure_error", .1)
        with self.assertRaises(RuntimeError):
            run_episode(self.targets, self.order, ReplayBackend(table), RoundRobin(self.targets, self.order), 1)

    def test_live_dispatch_uses_same_controller(self):
        class Worker:
            def attempt(_self, statement, direction, tactic):
                from lean_budgeting.schema import Attempt, Verification
                return Attempt(statement.id, direction, "symbolic", tactic,
                               Verification("certified", .1, proof_s=.1), .1)
        backend = LiveBackend(Worker(), self.targets)
        result = run_episode(self.targets, self.order, backend, RoundRobin(self.targets, self.order), 1)
        self.assertEqual(result["certified"], 1)
        with self.assertRaises(ValueError):
            run_episode(self.targets, self.order, backend, RoundRobin(self.targets, self.order), 1, "seconds")


if __name__ == "__main__":
    unittest.main()
