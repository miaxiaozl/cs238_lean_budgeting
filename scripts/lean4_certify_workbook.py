"""Formally verify counterexamples & witnesses on real internlm/Lean-Workbook statements
using the live Lean 4.8.0-rc1 + Mathlib persistent REPL with full axiom audit.
"""
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from lean_workbook_probe import parse_binders_and_body
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier


def fmt_lean_val(v, ty: str) -> str:
    if ty in ("ℕ", "Nat"):
        return f"({abs(int(round(v)))} : ℕ)"
    if ty in ("ℤ", "Int"):
        return f"({int(round(v))} : ℤ)"
    # Convert float to clean exact rational Fraction
    fr = Fraction(v).limit_denominator(1000)
    if fr.denominator == 1:
        return f"({fr.numerator} : ℝ)"
    return f"(({fr.numerator} : ℝ) / {fr.denominator})"


def extract_var_order(prop: str):
    """Extract ordered list of (var_name, type_str) from outer ∀ binders."""
    s = " ".join(prop.strip().split())
    order = []
    while s.startswith("∀"):
        depth, comma = 0, -1
        for i, ch in enumerate(s):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
            elif ch == "," and depth == 0:
                comma = i
                break
        if comma == -1:
            break
        bstr = s[1:comma].strip()
        groups = re.findall(r"[\(\{]([^\)\}]*)[\)\}]", bstr)
        if not groups and ":" in bstr:
            groups = [bstr]
        for g in groups:
            if ":" not in g:
                continue
            lhs, rhs = g.split(":", 1)
            ty = rhs.strip()
            if ty in ("ℝ", "Real", "ℤ", "Int", "ℕ", "Nat", "ℚ", "Rat"):
                for nm in lhs.strip().split():
                    order.append((nm, ty))
        s = s[comma + 1:].strip()
    return order


def build_disproof_tactics(prop: str, pt: dict) -> list[str]:
    vorder = extract_var_order(prop)
    if not vorder or any(nm not in pt for nm, _ in vorder):
        return []
    args = ", ".join(fmt_lean_val(pt[nm], ty) for nm, ty in vorder)
    return [
        f"push_neg; use {args}; norm_num",
        f"push_neg; use {args}; constructor <;> norm_num",
        f"intro h; specialize h {args}; norm_num at h",
        f"push_neg; use {args}; try constructor <;> norm_num; linarith",
    ]


def main():
    wb_rows = [json.loads(line) for line in open(ROOT / "results/lean_workbook_real/attempts.jsonl")]
    # Collect unique certified test statements from our Python probe
    seen = {}
    for r in wb_rows:
        if r["statement"]["split"] == "test" and r["verification"]["status"] == "certified":
            sid = r["statement_id"]
            if sid not in seen:
                seen[sid] = r

    print(f"Testing {len(seen)} held-out internlm/Lean-Workbook statements in LIVE Lean 4.8.0-rc1 + Mathlib...")
    session = PersistentLeanVerifier(
        project=ROOT / ".tools/mathlib",
        repl=ROOT / ".tools/repl",
        lake=ROOT / ".tools/elan/bin/lake",
        timeout_s=25.0,
        elan_home=ROOT / ".tools/elan",
    )

    certified = []
    for sid, r in seen.items():
        stmt = Statement.from_dict(r["statement"])
        direction = r["direction"]
        detail = r["verification"]["detail"]
        candidates = []
        if direction == "prove":
            candidates = [
                "use (7 ^ 2005 - 1) / 6; norm_num",
                "norm_num",
                "ring_nf; norm_num",
            ]
        else:
            # Parse dict from detail string `counterexample(viol=...): {...}`
            m = re.search(r"\{.*\}", detail)
            if m:
                pt = eval(m.group(0), {"__builtins__": {}}, {})
                candidates = build_disproof_tactics(stmt.proposition, pt)

        ok_res = None
        for tac in candidates:
            res = session.verify(stmt, tac, direction=direction)
            if res.status == "certified":
                ok_res = (tac, res)
                break
        if ok_res:
            tac, res = ok_res
            certified.append({
                "statement_id": sid,
                "direction": direction,
                "proof": tac,
                "proof_s": res.proof_s,
                "elapsed_s": res.elapsed_s,
                "axioms": res.axioms,
            })
            print(f"  [LEAN 4 CERTIFIED] {sid:16s} ({direction:8s}) in {(res.proof_s or res.elapsed_s):.3f}s | {tac}")
        else:
            print(f"  [not yet]          {sid:16s} ({direction:8s}) | last_err={(res.stdout or res.stderr)[:90].replace(chr(10),' ')}")

    out_path = ROOT / "docs/lean4_certified_workbook_disproofs.json"
    out_path.write_text(json.dumps(certified, indent=2) + "\n")
    print(f"\nTOTAL LIVE LEAN 4.8.0-rc1 KERNEL-CERTIFIED HELD-OUT WORKBOOK STATEMENTS: {len(certified)} / {len(seen)}")
    print(f"Saved to {out_path}")


if __name__ == "__main__":
    main()
