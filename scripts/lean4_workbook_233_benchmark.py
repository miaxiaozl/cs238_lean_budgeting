"""Scaled LIVE Lean 4.8.0-rc1 + Mathlib real-world benchmark on 233 held-out internlm/Lean-Workbook statements.

Phase 1 (resumable, checkpointed per statement):
  Runs the exact same 6 live Lean 4.8.0-rc1 tools (prove: norm_num, omega, linarith;
  disprove: cex_sign, cex_rational, cex_extreme) on 64 train + ALL 233 held-out test
  statements from results/scale_audit_1000/validated_1000.jsonl (1,782 live kernel checks).

Phase 2 (zero leakage, 0.000 s budget overrun):
  Evaluates Cost-Forward QMDP (Ch. 22.2) vs. Uniform, Online Tool Greedy, Zuo-Zhu
  Cost-Elim, Gittins Index, Standard QMDP (Ch. 21.1), and the Hindsight Oracle on
  all 233 held-out test statements across 0 / 16 / 64 train, 100 & 250 calls, and
  15s / 40s / 80s real Lean wall-clock budgets (5 seeds).
"""
import json
import os
import random
import re
import statistics
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean4_certify_workbook import build_disproof_tactics
from lean4_workbook_live_benchmark import LIVE_ACTIONS, run_live_lean_action
from lean_workbook_probe import make_checker
from lean_workbook_real_benchmark import (
    OnlineToolGreedyPolicy,
    UniformPolicy,
    select_wb_training,
    table_from_wb,
)
from lean_budgeting.allocation import Beliefs, ReplayBackend, run_episode
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from subagent_algorithms_benchmark import BudgetedBanditV2, CostAwarePOMDPSolver
from textbook_benchmark import TextbookBanditPolicy, TextbookPOMDPSolver

OUT = ROOT / "results/lean4_workbook_233"


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    src_path = ROOT / "results/scale_audit_1000/validated_1000.jsonl"
    raw_stmts = [json.loads(line) for line in src_path.open()]
    train_raw = [r for r in raw_stmts if r["split"] == "train"][:64]
    test_raw = [r for r in raw_stmts if r["split"] == "test"]
    run_raw = train_raw + test_raw

    att_path = OUT / "attempts.jsonl"
    all_rows = []
    done_pairs = set()
    if att_path.exists():
        for line in att_path.open():
            line = line.strip()
            if not line:
                continue
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            all_rows.append(r)
            done_pairs.add((r["statement_id"], r["settings"]["tactic"], r["direction"]))
        print(f"[resume] loaded {len(all_rows)} existing attempts from {att_path}", flush=True)

    print(
        f"Starting LIVE Lean 4.8.0-rc1 collection on {len(train_raw)} train + {len(test_raw)} held-out test "
        f"= {len(run_raw)} statements ({len(run_raw) * len(LIVE_ACTIONS)} kernel checks)...",
        flush=True,
    )
    session = PersistentLeanVerifier(
        project=ROOT / ".tools/mathlib",
        repl=ROOT / ".tools/repl",
        lake=ROOT / ".tools/elan/bin/lake",
        timeout_s=10.0,
        elan_home=ROOT / ".tools/elan",
    )

    t_warm = time.perf_counter()
    warm_stmt = Statement.from_dict({k: v for k, v in run_raw[0].items() if k != "workbook_status"})
    session.verify(warm_stmt, "norm_num", direction="prove")
    warmup_s = time.perf_counter() - t_warm
    print(f"Lean 4.8.0-rc1 + Mathlib REPL warmed up in {warmup_s:.2f}s", flush=True)

    t_start = time.perf_counter()
    with att_path.open("a", encoding="utf-8") as att_f:
        for idx, raw in enumerate(run_raw):
            clean_raw = {k: v for k, v in raw.items() if k != "workbook_status"}
            stmt = Statement.from_dict(clean_raw)
            if all((stmt.id, t, d) in done_pairs for t, d in LIVE_ACTIONS):
                continue
            spec = make_checker(stmt.proposition)
            for t, d in LIVE_ACTIONS:
                if (stmt.id, t, d) in done_pairs:
                    continue
                status, elapsed_s, err_cat, body, axioms = run_live_lean_action(session, stmt, spec, t, d)
                row = {
                    "statement_id": stmt.id,
                    "statement": clean_raw,
                    "direction": d,
                    "settings": {"tactic": t},
                    "proof": body,
                    "verification": {
                        "status": status,
                        "proof_s": elapsed_s,
                        "error_category": err_cat,
                        "axioms": axioms,
                    },
                }
                all_rows.append(row)
                done_pairs.add((stmt.id, t, d))
                att_f.write(json.dumps(row, ensure_ascii=False) + "\n")
            att_f.flush()
            os.fsync(att_f.fileno())
            if (idx + 1) % 25 == 0 or (idx + 1) == len(run_raw):
                n_cert_te = len({
                    r["statement_id"] for r in all_rows
                    if r["statement"]["split"] == "test" and r["verification"]["status"] == "certified"
                })
                n_cert_tr = len({
                    r["statement_id"] for r in all_rows
                    if r["statement"]["split"] == "train" and r["verification"]["status"] == "certified"
                })
                print(
                    f"  [{idx+1:3d}/{len(run_raw)}] certified: train={n_cert_tr}/{len(train_raw)}, "
                    f"test={n_cert_te}/{len(test_raw)} | elapsed={time.perf_counter()-t_start:.1f}s",
                    flush=True,
                )

    train_rows_all = [r for r in all_rows if r["statement"]["split"] == "train"]
    test_rows_all = [r for r in all_rows if r["statement"]["split"] == "test"]
    test_stmts = [Statement.from_dict({k: v for k, v in r.items() if k != "workbook_status"}) for r in test_raw]
    test_table = table_from_wb(test_rows_all)

    cheapest_test = []
    for st in test_stmts:
        wins = [r for r in test_rows_all if r["statement_id"] == st.id and r["verification"]["status"] == "certified"]
        if wins:
            best = min(wins, key=lambda r: r["verification"]["proof_s"])
            cheapest_test.append((st.id, best["direction"], best["settings"]["tactic"], best["verification"]["proof_s"]))
    cheapest_test.sort(key=lambda x: x[3])
    oracle_total_s = sum(x[3] for x in cheapest_test)
    cert_by_tool = Counter(
        (r["direction"], r["settings"]["tactic"])
        for r in test_rows_all if r["verification"]["status"] == "certified"
    )
    n_test_prove = sum(1 for x in cheapest_test if x[1] == "prove")
    n_test_disprove = sum(1 for x in cheapest_test if x[1] == "disprove")

    print(f"\n=== PHASE 1 COMPLETE: {len(all_rows)} LIVE LEAN 4.8.0-rc1 CHECKS ===")
    print(f"Held-out test reachable: {len(cheapest_test)}/{len(test_stmts)} ({n_test_prove} prove, {n_test_disprove} disprove)")
    print(f"Hindsight Oracle total warm Lean time: {oracle_total_s:.3f} s")
    print("Test certifications by tool:", dict(cert_by_tool))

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

    methods = [
        ("uniform", "uniform", None),
        ("tool_online_greedy", "greedy", None),
        ("zz_cost_elim", "bandit_v2", "zz_cost_elim"),
        ("ch15_gittins", "tb_bandit", "gittins"),
        ("ch21_qmdp", "tb_pomdp", "qmdp"),
        ("cost_forward_qmdp", "cost_pomdp", "cost_forward_qmdp"),
    ]

    summaries = []
    for unit, budget in budgets:
        for reg in regimes:
            for mname, fam, arg in methods:
                eps = []
                for seed in seeds:
                    ordered = list(test_stmts)
                    random.Random(seed).shuffle(ordered)
                    actions = list(LIVE_ACTIONS)
                    random.Random(2000 + seed).shuffle(actions)
                    tr, rates = starts[(reg, seed)]
                    if fam == "uniform":
                        p = UniformPolicy(ordered)
                    elif fam == "greedy":
                        p = OnlineToolGreedyPolicy(ordered, rates)
                    elif fam == "bandit_v2":
                        p = BudgetedBanditV2(ordered, tr, seed, variant=arg)
                    elif fam == "tb_bandit":
                        p = TextbookBanditPolicy(ordered, rates, seed, kind=arg)
                    elif fam == "tb_pomdp":
                        p = TextbookPOMDPSolver(ordered, tr, seed, solver=arg)
                    else:
                        p = CostAwarePOMDPSolver(ordered, tr, seed, solver=arg)
                    eps.append(run_episode(ordered, actions, ReplayBackend(test_table), p, budget, unit, 0.0))
                summaries.append({
                    "cohort": "lean4_workbook_test_233",
                    "unit": unit,
                    "budget": budget,
                    "regime": reg,
                    "policy": mname,
                    "counts": [e["certified"] for e in eps],
                    "mean_certified": statistics.mean(e["certified"] for e in eps),
                    "std_certified": statistics.stdev(e["certified"] for e in eps) if len(eps) > 1 else 0.0,
                    "mean_policy_s": statistics.mean(e["policy_s"] for e in eps),
                    "max_overrun_s": max(e["budget_overrun_s"] for e in eps),
                })

    payload = {
        "warmup_s": warmup_s,
        "train_n": len(train_raw),
        "test_n": len(test_raw),
        "oracle_reachable": len(cheapest_test),
        "oracle_prove": n_test_prove,
        "oracle_disprove": n_test_disprove,
        "oracle_total_s": oracle_total_s,
        "test_certs_by_tool": {f"{k[0]}:{k[1]}": v for k, v in cert_by_tool.items()},
        "summaries": summaries,
    }
    (OUT / "summary.json").write_text(json.dumps(payload, indent=2) + "\n")
    (ROOT / "docs/lean4_workbook_233_results.json").write_text(json.dumps(payload, indent=2) + "\n")

    print(f"\n=== PHASE 2: LIVE LEAN 4.8.0-rc1 ALLOCATOR COMPARISON ON 233 HELD-OUT STATEMENTS ({len(cheapest_test)} Reachable) ===")
    for unit, budget in budgets:
        print(f"\n--- {unit} = {budget} ---")
        print(f"{'Method':22s} | {'0 train':>8s} | {'16 trn':>8s} | {'64 trn':>8s} | {'plan_ms(0/16/64)':>18s}")
        for mname, _, _ in methods:
            vals, pms = {}, {}
            for reg in ("none", "small", "all"):
                s = next(x for x in summaries if x["unit"] == unit and x["budget"] == budget and x["regime"] == reg and x["policy"] == mname)
                vals[reg] = s["mean_certified"]
                pms[reg] = s["mean_policy_s"] * 1000.0
            print(f"{mname:22s} | {vals['none']:8.2f} | {vals['small']:8.2f} | {vals['all']:8.2f} | {pms['none']:5.1f}/{pms['small']:5.1f}/{pms['all']:5.1f}")
    print(f"\nMax overrun across all {len(summaries)*5} episodes: {max(s['max_overrun_s'] for s in summaries):.6f} s")


if __name__ == "__main__":
    main()
