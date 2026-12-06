"""Reproducible replay log for Disproof-First Greedy and Standard QMDP action traces
on the 233-statement live Lean 4.8.0-rc1 Workbook benchmark.

Reads the recorded live kernel results in `results/lean4_workbook_233/attempts.jsonl`
using the exact same train/test split (64 train, 233 held-out test), action space,
seeds (0..4), and `run_episode` harness as `scripts/lean4_workbook_233_benchmark.py`.

Outputs:
  1. docs/lean4_workbook_233_disproof_first_results.json
     - 5-ordering comparison results across all budgets (100/250 attempts; 15/40/80 s)
       and training regimes (0/16/64 train), including per-seed counts, tool breakdowns,
       and episode traces for the 64-train 80 s runs.
  2. docs/lean4_workbook_233_qmdp_action_trace.json
     - Full action traces and per-tool attempt counts for Standard QMDP (`ch21_qmdp`)
       at 80 s (64 train) across all 5 orderings (seeds 0..4), documenting the
       omega-dominance failure mode (e.g., 223/302 attempts on ordering 0).
"""
import copy
import json
import random
import statistics
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean4_workbook_live_benchmark import LIVE_ACTIONS
from lean_workbook_real_benchmark import select_wb_training, table_from_wb
from lean_budgeting.allocation import Beliefs, ReplayBackend, run_episode
from lean_budgeting.schema import Statement
from textbook_benchmark import TextbookPOMDPSolver


class DisproofFirstGreedyPolicy:
    """Disproof-first cascade baseline: exhausts available disproof actions before
    attempting proofs, ranking actions within each direction by online p / c."""

    def __init__(self, statements, beliefs):
        self.statements = {s.id: s for s in statements}
        self.order = {s.id: i for i, s in enumerate(statements)}
        self.beliefs = copy.deepcopy(beliefs)
        self.unit = "attempts"

    def set_budget(self, remaining, unit):
        self.unit = unit

    def choose(self, available, history):
        tried = Counter(a.statement_id for a, _ in history)

        def score(a):
            s = self.statements[a.statement_id]
            arm = self.beliefs.arm(s, a)
            p = (1.0 + arm.successes) / (2.0 + arm.successes + arm.failures)
            c = 1.0 if self.unit == "attempts" else max(arm.mean_cost(), 1e-4)
            is_disprove = 1 if a.direction == "disprove" else 0
            return (is_disprove, p / c, -tried[a.statement_id], -self.order[a.statement_id])

        return max(available, key=score)

    def observe(self, action, observation):
        self.beliefs.observe(self.statements[action.statement_id], action, observation)


def summarize_trace(trace):
    """Count executed tool actions (excluding cutoffs/control actions) in an episode trace."""
    executed = [
        t for t in trace
        if t["status"] in ("certified", "failed", "timeout", "rejected")
    ]
    by_tool = Counter(f"{t['action']['direction']}:{t['action']['tactic']}" for t in executed)
    by_tactic = Counter(t["action"]["tactic"] for t in executed)
    by_status = Counter(t["status"] for t in trace)
    return {
        "total_trace_events": len(trace),
        "attempts_executed": len(executed),
        "by_tool": dict(by_tool.most_common()),
        "by_tactic": dict(by_tactic.most_common()),
        "by_status": dict(by_status),
    }


def main():
    att_path = ROOT / "results/lean4_workbook_233/attempts.jsonl"
    src_path = ROOT / "results/scale_audit_1000/validated_1000.jsonl"
    if not att_path.exists():
        raise FileNotFoundError(f"Missing live attempts log: {att_path}")

    all_rows = [json.loads(line) for line in att_path.open() if line.strip()]
    raw_stmts = [json.loads(line) for line in src_path.open() if line.strip()]
    test_raw = [r for r in raw_stmts if r["split"] == "test"]

    train_rows_all = [r for r in all_rows if r["statement"]["split"] == "train"]
    test_rows_all = [r for r in all_rows if r["statement"]["split"] == "test"]
    test_stmts = [
        Statement.from_dict({k: v for k, v in r.items() if k != "workbook_status"})
        for r in test_raw
    ]
    test_table = table_from_wb(test_rows_all)

    budgets = [
        ("attempts", 100),
        ("attempts", 250),
        ("seconds", 15.0),
        ("seconds", 40.0),
        ("seconds", 80.0),
    ]
    regimes = {"none": 0, "small": 16, "all": 64}
    seeds = list(range(5))

    starts = {}
    for reg, cnt in regimes.items():
        for seed in seeds:
            tr = select_wb_training(train_rows_all, cnt, seed)
            rates = Beliefs()
            for r in tr:
                act, obs = next(iter(table_from_wb([r]).items()))
                rates.observe(Statement.from_dict(r["statement"]), act, obs)
            starts[(reg, seed)] = (tr, rates)

    # 1. Disproof-First Greedy full comparison replay
    df_summaries = []
    df_traces_80s_all = []
    for unit, budget in budgets:
        for reg in regimes:
            eps = []
            for seed in seeds:
                ordered = list(test_stmts)
                random.Random(seed).shuffle(ordered)
                actions = list(LIVE_ACTIONS)
                random.Random(2000 + seed).shuffle(actions)
                _, rates = starts[(reg, seed)]
                policy = DisproofFirstGreedyPolicy(ordered, rates)
                ep = run_episode(ordered, actions, ReplayBackend(test_table), policy, budget, unit, 0.0)
                eps.append(ep)
                if unit == "seconds" and budget == 80.0 and reg == "all":
                    df_traces_80s_all.append({
                        "seed": seed,
                        "certified": ep["certified"],
                        "spent_s": ep["spent"],
                        "policy_s": ep["policy_s"],
                        "budget_overrun_s": ep["budget_overrun_s"],
                        "resolved_ids": ep["resolved_ids"],
                        "action_summary": summarize_trace(ep["trace"]),
                        "trace": ep["trace"],
                    })
            df_summaries.append({
                "cohort": "lean4_workbook_test_233",
                "unit": unit,
                "budget": budget,
                "regime": reg,
                "policy": "disproof_first_greedy",
                "counts": [e["certified"] for e in eps],
                "mean_certified": statistics.mean(e["certified"] for e in eps),
                "std_certified": statistics.stdev(e["certified"] for e in eps) if len(eps) > 1 else 0.0,
                "mean_policy_s": statistics.mean(e["policy_s"] for e in eps),
                "max_overrun_s": max(e["budget_overrun_s"] for e in eps),
                "per_seed_action_summaries": [
                    {"seed": s, **summarize_trace(e["trace"])} for s, e in zip(seeds, eps)
                ],
            })

    df_payload = {
        "source_attempts_log": "results/lean4_workbook_233/attempts.jsonl",
        "train_n": 64,
        "test_n": len(test_stmts),
        "policy": "disproof_first_greedy",
        "summaries": df_summaries,
        "episodes_all_train_80s": df_traces_80s_all,
    }
    df_out = ROOT / "docs/lean4_workbook_233_disproof_first_results.json"
    df_out.write_text(json.dumps(df_payload, indent=2) + "\n", encoding="utf-8")

    # 2. Standard QMDP (ch21_qmdp) full action traces at 80 s, 64 train, seeds 0..4
    qmdp_episodes = []
    for seed in seeds:
        ordered = list(test_stmts)
        random.Random(seed).shuffle(ordered)
        actions = list(LIVE_ACTIONS)
        random.Random(2000 + seed).shuffle(actions)
        tr, _ = starts[("all", seed)]
        policy = TextbookPOMDPSolver(ordered, tr, seed, solver="qmdp")
        ep = run_episode(ordered, actions, ReplayBackend(test_table), policy, 80.0, "seconds", 0.0)
        qmdp_episodes.append({
            "seed": seed,
            "certified": ep["certified"],
            "spent_s": ep["spent"],
            "policy_s": ep["policy_s"],
            "budget_overrun_s": ep["budget_overrun_s"],
            "resolved_ids": ep["resolved_ids"],
            "action_summary": summarize_trace(ep["trace"]),
            "trace": ep["trace"],
        })

    qmdp_payload = {
        "source_attempts_log": "results/lean4_workbook_233/attempts.jsonl",
        "cohort": "lean4_workbook_test_233",
        "policy": "ch21_qmdp",
        "regime": "all",
        "train_n": 64,
        "test_n": len(test_stmts),
        "unit": "seconds",
        "budget": 80.0,
        "counts": [e["certified"] for e in qmdp_episodes],
        "mean_certified": statistics.mean(e["certified"] for e in qmdp_episodes),
        "std_certified": statistics.stdev(e["certified"] for e in qmdp_episodes),
        "mean_policy_s": statistics.mean(e["policy_s"] for e in qmdp_episodes),
        "episodes": qmdp_episodes,
    }
    qmdp_out = ROOT / "docs/lean4_workbook_233_qmdp_action_trace.json"
    qmdp_out.write_text(json.dumps(qmdp_payload, indent=2) + "\n", encoding="utf-8")

    print("=== Disproof-First Greedy (64 train, 5 orderings) ===")
    for s in df_summaries:
        if s["regime"] == "all":
            print(
                f"  {s['unit']:8s} {s['budget']:5.1f} | "
                f"{s['mean_certified']:.2f} +/- {s['std_certified']:.2f} | "
                f"counts={s['counts']} | plan={s['mean_policy_s']:.3f}s"
            )

    print("\n=== Standard QMDP (ch21_qmdp, 64 train, 80 s) ===")
    for e in qmdp_episodes:
        sm = e["action_summary"]
        omega_n = sm["by_tactic"].get("omega", 0)
        print(
            f"  seed={e['seed']} | cert={e['certified']:2d} | "
            f"attempts={sm['attempts_executed']:3d} | omega={omega_n:3d} | "
            f"tools={sm['by_tool']}"
        )
    print(f"\nWrote {df_out.relative_to(ROOT)} and {qmdp_out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
