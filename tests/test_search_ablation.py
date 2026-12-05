import unittest

from lean_budgeting.allocation import Action, ControlAction
from lean_budgeting.pomcp import POMCPPolicy
from lean_budgeting.pomdp_model import POMDPModel
from lean_budgeting.schema import Statement


class SearchAblationTests(unittest.TestCase):
    def setUp(self):
        self.statements = [Statement(str(i), "True") for i in range(8)]
        self.actions = tuple(Action(s.id, t, d) for s in self.statements
                             for t in ("one", "two") for d in ("prove", "disprove"))

    def policy(self, **kwargs):
        return POMCPPolicy(self.statements, [], POMDPModel(), max_planning_s=None, **kwargs)

    def test_no_abandon_preserves_all_tool_choices_and_stop(self):
        p = self.policy(allow_abandon=False)
        choices = p._choices(self.actions, p.beliefs, 8, 0)
        self.assertEqual([a for a in choices if isinstance(a, Action)], list(self.actions))
        self.assertEqual([a.kind for a in choices if isinstance(a, ControlAction)], ["stop"])

    def test_widening_expands_nested_sets_and_keeps_both_directions(self):
        p = self.policy(progressive_widening=True)
        previous = set()
        for visits, expected in ((0, 2), (3, 4), (15, 8), (255, 32)):
            choices = p._choices(self.actions, p.beliefs, 8, visits)
            tools = {a for a in choices if isinstance(a, Action)}
            self.assertEqual(len(tools), expected)
            self.assertLessEqual(previous, tools)
            self.assertEqual({a.direction for a in tools}, {"prove", "disprove"})
            self.assertEqual(sum(isinstance(a, ControlAction) and a.kind == "abandon" for a in choices), 8)
            previous = tools
        # Rollout remains the same full-action greedy policy.
        self.assertEqual(sum(isinstance(a, Action) for a in p._choices(self.actions, p.beliefs, 8)), 32)

    def test_default_keeps_current_full_action_behavior(self):
        p = self.policy()
        self.assertEqual(len(p._choices(self.actions, p.beliefs, 8, 0)), 41)

    def test_no_abandon_search_never_selects_abandon(self):
        p = self.policy(allow_abandon=False, simulations=64)
        p.set_budget(8, "attempts")
        a = p.choose(self.actions, ())
        self.assertFalse(isinstance(a, ControlAction) and a.kind == "abandon")
        self.assertTrue(all(r["action"].get("kind") != "abandon" for r in p.search_trace[-1]["root"]))

    def test_combined_widens_without_reintroducing_control_actions(self):
        p = self.policy(allow_abandon=False, progressive_widening=True)
        for visits, expected in ((0, 2), (3, 4), (15, 8), (255, 32)):
            choices = p._choices(self.actions, p.beliefs, 8, visits)
            tools = [a for a in choices if isinstance(a, Action)]
            self.assertEqual(len(tools), expected)
            self.assertEqual({a.direction for a in tools}, {"prove", "disprove"})
            self.assertEqual([a.kind for a in choices if isinstance(a, ControlAction)], ["stop"])

    def test_combined_search_exercises_shortlist_and_never_abandons(self):
        p = self.policy(allow_abandon=False, progressive_widening=True, simulations=16)
        p.set_budget(8, "attempts")
        action = p.choose(self.actions, ())
        trace = p.search_trace[-1]
        self.assertTrue(action in self.actions or action.kind == "stop")
        self.assertLess(trace["admitted_tool_actions"], len(self.actions))
        self.assertTrue(all(r["action"].get("kind") != "abandon" for r in trace["root"]))


if __name__ == "__main__":
    unittest.main()
