import unittest

from lean_budgeting.allocation import Action
from lean_budgeting.pomdp_model import POMDPModel
from lean_budgeting.schema import Statement
from scripts.pomcp_diagnostics import clocks, losses, model_signature


class DiagnosticTests(unittest.TestCase):
    def test_model_signature_ignores_dictionary_insertion_order(self):
        m = POMDPModel(offsets={("*", "one", "prove"): .2,
                                ("*", "two", "prove"): -.1})
        before = model_signature(m)
        m.offsets = dict(reversed(list(m.offsets.items())))
        self.assertEqual(model_signature(m), before)

    def test_fixed_model_signature_ignores_caches_but_detects_parameter_change(self):
        m = POMDPModel()
        before = model_signature(m)
        s = Statement("x", "True")
        m.success_probability(s, m.prior(s), Action("x", "tool", "prove"))
        self.assertEqual(before, model_signature(m))
        m.truth_prior = .6
        self.assertNotEqual(before, model_signature(m))

    def test_thinking_overrun_includes_already_completed_tool_cost(self):
        from lean_budgeting.allocation import Observation
        action = Action("x", "tool", "prove")
        result = {"policy_s": 5.5, "unit": "seconds", "budget": 5,
                  "trace": [{"action": {"statement_id": "x", "tactic": "tool", "direction": "prove"},
                             "status": "certified"}]}
        measured = clocks(result, [{}, {}], {action: Observation("certified", 1)})
        self.assertEqual(measured["planning_overrun_s"], 1.5)
        self.assertEqual(measured["searches_without_executed_action"], 1)

    def test_censored_action_does_not_charge_its_full_hidden_duration(self):
        result = {"policy_s": 1, "unit": "seconds", "budget": 5,
                  "trace": [{"action": {"statement_id": "x", "tactic": "tool", "direction": "prove"},
                             "status": "budget_cutoff"}]}
        measured = clocks(result, [{}], {})
        self.assertEqual(measured["completed_tool_s"], 0)
        self.assertEqual(measured["planning_overrun_s"], 0)

    def test_missed_target_is_offset_by_a_different_gained_target(self):
        from lean_budgeting.allocation import Observation
        m = POMDPModel()
        s = Statement("x", "True")
        a = Action("x", "tool", "prove")
        baseline = {"resolved_ids": ["x"], "trace": [{"action": {"statement_id": "x", "tactic": "tool", "direction": "prove"}, "status": "certified"}]}
        result = {"resolved_ids": ["y"], "abandoned_ids": ["x"],
                  "trace": [{"action": {"kind": "abandon", "statement_id": "x"}, "status": "abandoned"}]}
        audit = losses(result, baseline, [s], {a: Observation("certified", 1)}, {"x": m.prior(s)})
        self.assertEqual(audit["missed_vs_baseline"][0]["reason"], "abandoned")
        self.assertEqual(audit["net_certification_deficit"], 0)
        self.assertEqual(audit["gained_vs_baseline"], ["y"])


if __name__ == "__main__":
    unittest.main()
