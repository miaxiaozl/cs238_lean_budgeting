"""Certify all Python-flagged counterexamples & witnesses across the full 182
validated internlm/Lean-Workbook statements in live Lean 4.8.0-rc1 + Mathlib.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean4_certify_workbook import build_disproof_tactics
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier


def main():
    wb_rows = [json.loads(line) for line in open(ROOT / "results/lean_workbook_real/attempts.jsonl")]
    seen = {}
    for r in wb_rows:
        if r["verification"]["status"] == "certified" and r["statement_id"] not in seen:
            seen[r["statement_id"]] = r

    print(f"Testing all {len(seen)} candidates across 182 Lean Workbook statements in LIVE Lean 4.8.0-rc1...")
    session = PersistentLeanVerifier(
        project=ROOT / ".tools/mathlib",
        repl=ROOT / ".tools/repl",
        lake=ROOT / ".tools/elan/bin/lake",
        timeout_s=15.0,
        elan_home=ROOT / ".tools/elan",
    )

    certified = []
    for sid, r in seen.items():
        stmt = Statement.from_dict(r["statement"])
        d = r["direction"]
        det = r["verification"]["detail"]
        cands = ["norm_num", "omega", "linarith"] if d == "prove" else []
        if d == "disprove":
            m = re.search(r"\{.*\}", det)
            if m:
                pt = eval(m.group(0), {"__builtins__": {}}, {})
                cands = build_disproof_tactics(stmt.proposition, pt)
            cands.append("push_neg; norm_num")

        ok = False
        for tac in cands:
            res = session.verify(stmt, tac, direction=d)
            if res.status == "certified":
                certified.append({
                    "id": sid,
                    "split": r["statement"]["split"],
                    "direction": d,
                    "proof": tac,
                    "proof_s": res.proof_s or res.elapsed_s,
                    "axioms": res.axioms,
                })
                print(f"  [CERTIFIED] {sid:18s} ({r['statement']['split']:5s}, {d:8s}) {(res.proof_s or res.elapsed_s):.3f}s | {tac}", flush=True)
                ok = True
                break
        if not ok and d == "prove":
            res = session.verify(stmt, "push_neg; norm_num", direction="disprove")
            if res.status == "certified":
                certified.append({
                    "id": sid,
                    "split": r["statement"]["split"],
                    "direction": "disprove",
                    "proof": "push_neg; norm_num",
                    "proof_s": res.proof_s or res.elapsed_s,
                    "axioms": res.axioms,
                })
                print(f"  [CERTIFIED] {sid:18s} ({r['statement']['split']:5s}, disprove) {(res.proof_s or res.elapsed_s):.3f}s | push_neg; norm_num", flush=True)

    out_path = ROOT / "docs/lean4_certified_all182.json"
    out_path.write_text(json.dumps(certified, indent=2) + "\n")
    n_dis = sum(1 for c in certified if c["direction"] == "disprove")
    n_prv = sum(1 for c in certified if c["direction"] == "prove")
    n_tr = sum(1 for c in certified if c["split"] == "train")
    n_te = sum(1 for c in certified if c["split"] == "test")
    print(f"\nTOTAL LIVE LEAN 4.8.0-rc1 KERNEL-CERTIFIED ACROSS ALL 182 WORKBOOK STATEMENTS: {len(certified)} ({n_dis} disproofs, {n_prv} proofs | train={n_tr}, test={n_te})")


if __name__ == "__main__":
    main()
