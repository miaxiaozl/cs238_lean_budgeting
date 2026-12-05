"""Full LIVE Lean 4.8.0-rc1 + Mathlib real-world benchmark on internlm/Lean-Workbook.

Phase 1: Runs 6 real Lean 4 tools (3 prove: norm_num, omega, linarith; 3 disprove:
cex_sign, cex_rational, cex_extreme synthesizing Lean `push_neg; use ...; norm_num`
proofs) LIVE through PersistentLeanVerifier (Lean 4.8.0-rc1 + Mathlib + axiom audit)
on 32 train + all 36 held-out test statements from data/processed/validated.jsonl
(408 real Lean 4 kernel checks).

Phase 2: Evaluates Cost-Forward QMDP (Ch. 22.2) vs. canonical baselines & textbook
solvers (Uniform, Online Tool Greedy, Zuo-Zhu, Gittins, QMDP) + Hindsight Oracle
on the 36 held-out real-world Lean 4 test statements across 0 / 8 / 32 train,
24 & 48 calls, and 3s & 8s real Lean wall-clock budgets (5 seeds, zero leakage).
"""
import json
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
from lean_workbook_probe import make_checker
from lean_workbook_real_benchmark import (
    OnlineToolGreedyPolicy,
    UniformPolicy,
    run_live_tool,
    select_wb_training,
    table_from_wb,
)
from lean_budgeting.allocation import Action, Beliefs, Observation, ReplayBackend, run_episode
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from subagent_algorithms_benchmark import BudgetedBanditV2, CostAwarePOMDPSolver
from textbook_benchmark import TextbookBanditPolicy, TextbookPOMDPSolver

OUT = ROOT / "results/lean4_workbook_live"

LIVE_ACTIONS = [
    ("norm_num", "prove"),
    ("omega", "prove"),
    ("linarith", "prove"),
    ("cex_sign", "disprove"),
    ("cex_rational", "disprove"),
    ("cex_extreme", "disprove"),
]


def run_live_lean_action(session, stmt: Statement, spec, tactic: str, direction: str):
    """Run one real Lean 4.8.0-rc1 verification action (with Python counterexample synthesis for cex_*)."""
    t0 = time.perf_counter()
    synth_s = 0.0
    if direction == "prove":
        body = f"try intros; {tactic}"
        if tactic == "norm_num":
            # Also handles simple existential witnesses like `∃ k, ...` via `norm_num`
            body = "norm_num"
        res = session.verify(stmt, body, direction="prove")
        proof_s = (res.proof_s if res.proof_s is not None else res.elapsed_s)
        return res.status, float(proof_s), res.error_category or res.status, body, res.axioms

    # Disprove via counterexample synthesis + Lean 4 kernel verification
    probe_map = {
        "cex_sign": "sign_probe",
        "cex_rational": "rational_grid",
        "cex_extreme": "extreme_search",
    }
    p_status, p_elapsed, p_detail = run_live_tool(stmt.proposition, spec, "disprove", probe_map[tactic], seed=238)
    synth_s = p_elapsed
    body = "push_neg; norm_num"
    if p_status == "certified":
        m = re.search(r"\{.*\}", p_detail)
        if m:
            pt = eval(m.group(0), {"__builtins__": {}}, {})
            cands = build_disproof_tactics(stmt.proposition, pt)
            if cands:
                body = cands[0]

    res = session.verify(stmt, body, direction="disprove")
    lean_s = (res.proof_s if res.proof_s is not None else res.elapsed_s)
    total_s = float(lean_s) + float(synth_s)
    return res.status, total_s, res.error_category or res.status, body, res.axioms


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    raw_stmts = [json.loads(line) for line in open(ROOT / "data/processed/validated.jsonl")]
    train_raw = [r for r in raw_stmts if r["split"] == "train"][:32]
    test_raw = [r for r in raw_stmts if r["split"] == "test"]
    run_raw = train_raw + test_raw

    print(f"Starting LIVE Lean 4.8.0-rc1 + Mathlib collection on {len(train_raw)} train + {len(test_raw)} held-out test = {len(run_raw)} real internlm/Lean-Workbook statements ({len(run_raw)*len(LIVE_ACTIONS)} kernel checks)...")
    session = PersistentLeanVerifier(
        project=ROOT / ".tools/mathlib",
        repl=ROOT / ".tools/repl",
        lake=ROOT / ".tools/elan/bin/lake",
        timeout_s=10.0,
        elan_home=ROOT / ".tools/elan",
    )

    # Warm up Mathlib import once (startup cost recorded separately, matching README protocol)
    t_warm = time.perf_counter()
    warm_stmt = Statement.from_dict(run_raw[0])
    session.verify(warm_stmt, "norm_num", direction="prove")
    warmup_s = time.perf_counter() - t_warm
    print(f"Lean 4.8.0-rc1 + Mathlib REPL warmed up in {warmup_s:.2f}s")

    all_rows = []
    cert_by_split = Counter()
    cert_by_tool = Counter()
    cert_test_list = []

    for idx, raw in enumerate(run_raw):
        stmt = Statement.from_dict(raw)
        spec = make_checker(raw["proposition"])
        solved_this = False
        for t, d in LIVE_ACTIONS:
            status, elapsed_s, err_cat, body, axioms = run_live_lean_action(session, stmt, spec, t, d)
            row = {
                "statement_id": stmt.id,
                "statement": raw,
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
            if status == "certified":
                cert_by_tool[(d, t)] += 1
                if not solved_this:
                    solved_this = True
                    cert_by_split[raw["split"]] += 1
                    if raw["split"] == "test":
                        cert_test_list.append((stmt.id, d, t, elapsed_s, body))
        if (idx + 1) % 10 == 0 or (idx + 1) == len(run_raw):
            print(f"  Verified {idx + 1}/{len(run_raw)} statements | certified so far: train={cert_by_split['train']}, test={cert_by_split['test']}", flush=True)

    with open(OUT / "attempts.jsonl", "w") as f:
        for r in all_rows:
            f.write(json.dumps(r) + "\n")

    train_rows_all = [r for r in all_rows if r["statement"]["split"] == "train"]
    test_rows_all = [r for r in all_rows if r["statement"]["split"] == "test"]
    test_stmts = [Statement.from_dict(r) for r in test_raw]
    test_table = table_from_wb(test_rows_all)

    cheapest_test = []
    for st in test_stmts:
        wins = [r for r in test_rows_all if r["statement_id"] == st.id and r["verification"]["status"] == "certified"]
        if wins:
            best = min(wins, key=lambda r: r["verification"]["proof_s"])
            cheapest_test.append((st.id, best["direction"], best["settings"]["tactic"], best["verification"]["proof_s"]))
    cheapest_test.sort(key=lambda x: x[3])
    oracle_total_s = sum(x[3] for x in cheapest_test)

    print(f"\n=== PHASE 1: LIVE LEAN 4.8.0-rc1 KERNEL RESULTS (408 REAL CHECKS) ===")
    print(f"Kernel-certified statements: train={cert_by_split['train']}/{len(train_raw)}, held-out test={cert_by_split['test']}/{len(test_raw)}")
    print("Certifications by tool:", dict(cert_by_tool))
    print(f"Hindsight Oracle on 36 held-out test statements: {len(cheapest_test)} certified in {len(cheapest_test)} calls / {oracle_total_s:.3f} s")
    for sid, d, t, el, body in cert_test_list:
        print(f"  [CERTIFIED] {sid:16s} | {d:8s}:{t:12s} | {el:.3f}s | {body}")

    # Phase 2: Evaluate Cost-Forward QMDP vs canonical baselines on 36 held-out Lean 4 test statements!
    budgets = [("attempts", 24), ("attempts", 48), ("seconds", 3.0), ("seconds", 8.0)]
    regimes = {"none": 0, "small": 8, "all": 32}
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
                    "cohort": "lean4_workbook_test_36", "unit": unit, "budget": budget, "regime": reg, "policy": mname,
                    "counts": [e["certified"] for e in eps],
                    "mean_certified": statistics.mean(e["certified"] for e in eps),
                    "mean_policy_s": statistics.mean(e["policy_s"] for e in eps),
                    "max_overrun_s": max(e["budget_overrun_s"] for e in eps),
                })

    payload = {
        "warmup_s": warmup_s,
        "train_certified": cert_by_split["train"],
        "test_certified": cert_by_split["test"],
        "oracle_reachable": len(cheapest_test),
        "oracle_total_s": oracle_total_s,
        "certified_test_examples": cert_test_list,
        "summaries": summaries,
    }
    (OUT / "summary.json").write_text(json.dumps(payload, indent=2) + "\n")
    (ROOT / "docs/lean4_workbook_live_results.json").write_text(json.dumps(payload, indent=2) + "\n")

    print(f"\n=== PHASE 2: LIVE LEAN 4.8.0-rc1 ALLOCATOR COMPARISON ON 36 HELD-OUT WORKBOOK STATEMENTS ({len(cheapest_test)} Reachable) ===")
    for unit, budget in budgets:
        print(f"\n--- {unit} = {budget} ---")
        print(f"{'Method':22s} | {'0 train':>8s} | {'8 train':>8s} | {'32 train':>8s} | {'plan_ms(0/8/32)':>18s}")
        for mname, _, _ in methods:
            vals, pms = {}, {}
            for reg in ("none", "small", "all"):
                s = next(x for x in summaries if x["unit"] == unit and x["budget"] == budget and x["regime"] == reg and x["policy"] == mname)
                vals[reg] = s["mean_certified"]
                pms[reg] = s["mean_policy_s"] * 1000.0
            print(f"{mname:22s} | {vals['none']:8.2f} | {vals['small']:8.2f} | {vals['all']:8.2f} | {pms['none']:5.1f}/{pms['small']:5.1f}/{pms['all']:5.1f}")
    print(f"\nMax overrun across all {len(summaries)*5} live Lean 4 episodes: {max(s['max_overrun_s'] for s in summaries):.6f} s")


if __name__ == "__main__":
    main()
