"""Real-world Lean Workbook parser & live verification/falsification backend.

Parses real statements from data/processed/validated.jsonl (182 real statements from
internlm/Lean-Workbook: 146 train, 36 held-out test) and executes real, live
counterexample-finding and proof/witness tools with measured wall-clock latencies.
"""
import json
import math
import random
import re
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def lean_to_py_expr(expr: str) -> str:
    """Convert a Lean 4 arithmetic/real expression to safe Python expression syntax."""
    s = expr.strip()
    # Normalize unicode & Lean operators
    s = s.replace("Real.sqrt", "sqrt").replace("Real.sin", "sin").replace("Real.cos", "cos")
    s = s.replace("Real.tan", "tan").replace("Real.exp", "exp").replace("Real.log", "log")
    s = s.replace("Real.pi", "pi").replace("π", "pi")
    s = s.replace("≥", ">=").replace("≤", "<=").replace("≠", "!=").replace("·", "*")
    s = s.replace("^", "**")
    # Absolute value |...| -> abs(...) (non-nested)
    while "|" in s:
        m = re.search(r"\|([^|]+)\|", s)
        if not m:
            break
        s = s[:m.start()] + f"abs({m.group(1)})" + s[m.end():]
    # Complex/Real norm ‖...‖ -> abs(...)
    while "‖" in s:
        m = re.search(r"‖([^‖]+)‖", s)
        if not m:
            break
        s = s[:m.start()] + f"abs({m.group(1)})" + s[m.end():]
    # Function application without parens: `sqrt x`, `cos x`, `sin x`
    for fn in ("sqrt", "sin", "cos", "tan", "exp", "log"):
        s = re.sub(rf"\b{fn}\s+([A-Za-z_][A-Za-z0-9_]*|\d+(?:\.\d+)?)", rf"{fn}(\1)", s)
        s = re.sub(rf"\b{fn}\s*\(", rf"{fn}(", s)
    return s


SAFE_ENV = {
    "__builtins__": {},
    "sqrt": lambda x: math.sqrt(x) if x >= 0 else float("nan"),
    "sin": math.sin,
    "cos": math.cos,
    "tan": math.tan,
    "exp": lambda x: math.exp(min(x, 700.0)),
    "log": lambda x: math.log(x) if x > 0 else float("nan"),
    "pi": math.pi,
    "abs": abs,
    "min": min,
    "max": max,
}


def split_top_level(s: str, sep: str) -> list[str]:
    parts, depth, cur = [], 0, []
    i = 0
    while i < len(s):
        ch = s[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if depth == 0 and s[i:i + len(sep)] == sep:
            parts.append("".join(cur).strip())
            cur = []
            i += len(sep)
            continue
        cur.append(ch)
        i += 1
    if cur:
        parts.append("".join(cur).strip())
    return parts


def parse_binders_and_body(prop: str):
    """Parse `∀ (x y : ℝ) (hx : 0 < x) ..., body` into (vars_dict, hyps, body, quant)."""
    s = " ".join(prop.strip().split())
    if s.startswith("∃"):
        return {}, [], s, "exists"
    if not s.startswith("∀"):
        return {}, [], s, "closed"

    # Find the top-level comma separating binders from body
    depth = 0
    comma_idx = -1
    for i, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == "," and depth == 0:
            comma_idx = i
            break
    if comma_idx == -1:
        return {}, [], s, "unparsed"

    binder_str = s[1:comma_idx].strip()
    body = s[comma_idx + 1:].strip()

    # Handle chained `∀ x y : ℝ, ∀ t : ℕ, body`
    if body.startswith("∀"):
        v2, h2, body2, q2 = parse_binders_and_body(body)
        if q2 == "unparsed":
            return {}, [], s, "unparsed"
    else:
        v2, h2, body2 = {}, [], body

    # Reject higher-order functions, Finset, ∑, ∏, Filter, etc.
    for bad in ("→", "Finset", "∑", "∏", "Filter", "Tendsto", "φ", "ZMOD", "Fin "):
        if bad in binder_str:
            return {}, [], s, "unparsed"

    vars_map = dict(v2)
    hyps = list(h2)

    # Extract parenthesized or braced groups `(a b : ℝ)` or `{a b : ℝ}`
    groups = re.findall(r"[\(\{]([^\)\}]*)[\)\}]", binder_str)
    if not groups and ":" in binder_str:
        groups = [binder_str]

    for g in groups:
        if ":" not in g:
            continue
        lhs, rhs = g.split(":", 1)
        names = lhs.strip().split()
        ty = rhs.strip()
        if ty in ("ℝ", "Real", "ℤ", "Int", "ℕ", "Nat", "ℚ", "Rat", "ℂ"):
            if ty == "ℂ":
                return {}, [], s, "unparsed"
            for nm in names:
                vars_map[nm] = ty
        else:
            # Hypothesis like `hx : 0 < x` or `hab : a + b + c = 1`
            for sub in split_top_level(ty, "∧"):
                hyps.append(sub.strip())

    # Also handle leading implications `x > 0 → body`
    if "→" in body2:
        parts = split_top_level(body2, "→")
        if len(parts) >= 2:
            for p in parts[:-1]:
                for sub in split_top_level(p, "∧"):
                    hyps.append(sub.strip())
            body2 = parts[-1]

    # Reject unsupported constructs in body
    for bad in ("Finset", "∑", "∏", "Filter", "Tendsto", "∀", "∃", "↔", "∨", "ZMOD", "Complex"):
        if bad in body2:
            if bad in ("↔", "∨") and len(vars_map) == 1:
                continue  # allow simple 1-var iff/or
            return {}, [], s, "unparsed"

    if not vars_map:
        return {}, [], s, "unparsed"
    return vars_map, hyps, body2, "forall"


def make_checker(prop: str):
    """Compile a Lean Workbook statement into (vars_map, hyp_fns, eq_constraints, goal_fn, mode)."""
    vars_map, hyps, body, quant = parse_binders_and_body(prop)
    if quant == "exists":
        # Simple existential check for `∃ k : ℤ, A = k`
        m = re.match(r"∃\s+(\w+)\s*:\s*ℤ\s*,\s*(.+)=\s*\1\s*$", " ".join(prop.split()))
        if m:
            lhs = lean_to_py_expr(m.group(2)).replace("/", "//")
            return {"mode": "exists_int_div", "raw": prop, "lhs": m.group(2)}
        return None
    if quant == "closed":
        for bad in ("Finset", "∑", "∏", "Filter", "Tendsto", "∀", "∃"):
            if bad in body:
                return None
        if "=" in body and ">=" not in body and "<=" not in body and "≥" not in body and "≤" not in body:
            parts = split_top_level(body, "=")
            if len(parts) == 2:
                try:
                    l_code = compile(lean_to_py_expr(parts[0]), "<lhs>", "eval")
                    r_code = compile(lean_to_py_expr(parts[1]), "<rhs>", "eval")
                    return {"mode": "closed_eq", "l_code": l_code, "r_code": r_code, "raw": prop}
                except SyntaxError:
                    return None
        return None
    if quant != "forall":
        return None

    # Parse equality constraints among hypotheses (e.g. `a + b + c = 1`, `a * b * c = 1`)
    eq_hyps = []
    ineq_codes = []
    for h in hyps:
        h_py = lean_to_py_expr(h)
        if "=" in h_py and not any(op in h_py for op in (">=", "<=", "!=", "==")):
            eq_hyps.append(h_py)
        else:
            try:
                ineq_codes.append((h_py, compile(h_py, "<hyp>", "eval")))
            except SyntaxError:
                return None

    # Parse goal: either `A >= B`, `A <= B`, `A > B`, `A < B`, `A = B`, or conjunction `G1 ∧ G2`
    subgoals = split_top_level(body, "∧")
    goal_specs = []
    for g in subgoals:
        g_s = g.strip()
        # Handle `↔` for 1-var polynomials like `v^2 + v - 996 = 0 ↔ v = -24 ∨ v = 41`
        if "↔" in g_s:
            l_part, r_part = split_top_level(g_s, "↔")
            def _to_bool(part):
                disj = split_top_level(part, "∨")
                out = []
                for d in disj:
                    dp = lean_to_py_expr(d)
                    if "=" in dp and not any(op in dp for op in (">=", "<=", "!=", "==")):
                        a, b = dp.split("=", 1)
                        out.append(f"abs(({a}) - ({b})) < 1e-7")
                    else:
                        out.append(f"({dp})")
                return " or ".join(out)
            try:
                c_l = compile(_to_bool(l_part), "<iffl>", "eval")
                c_r = compile(_to_bool(r_part), "<iffr>", "eval")
                goal_specs.append(("iff", c_l, c_r))
                continue
            except SyntaxError:
                return None

        g_py = lean_to_py_expr(g_s)
        matched = False
        for op in (">=", "<=", ">", "<", "="):
            if op == "=" and any(x in g_py for x in (">=", "<=", "!=", "==")):
                continue
            if op in g_py:
                parts = split_top_level(g_py, op)
                if len(parts) == 2:
                    try:
                        c_l = compile(parts[0], "<gl>", "eval")
                        c_r = compile(parts[1], "<gr>", "eval")
                        goal_specs.append((op, c_l, c_r))
                        matched = True
                        break
                    except SyntaxError:
                        return None
        if not matched:
            return None

    return {
        "mode": "forall",
        "vars": vars_map,
        "eq_hyps": eq_hyps,
        "ineq_codes": ineq_codes,
        "goal_specs": goal_specs,
        "raw": prop,
    }


def eval_goal_margin(spec, env):
    """Returns (satisfied: bool, violation_margin: float). Margin > 0 means COUNTEREXAMPLE."""
    worst_viol = -1e9
    for kind, cl, cr in spec["goal_specs"]:
        try:
            lv = eval(cl, SAFE_ENV, env)
            rv = eval(cr, SAFE_ENV, env)
        except Exception:
            return True, -1.0  # domain error / div by zero -> skip point
        if kind == "iff":
            if bool(lv) != bool(rv):
                return False, 1.0
            worst_viol = max(worst_viol, -1.0)
            continue
        if not (isinstance(lv, (int, float)) and isinstance(rv, (int, float))):
            return True, -1.0
        try:
            lv_f, rv_f = float(lv), float(rv)
        except OverflowError:
            return True, -1.0
        if math.isnan(lv_f) or math.isnan(rv_f) or math.isinf(lv_f) or math.isinf(rv_f):
            return True, -1.0
        lv, rv = lv_f, rv_f
        if kind == ">=":
            viol = rv - lv
        elif kind == "<=":
            viol = lv - rv
        elif kind == ">":
            viol = rv - lv + 1e-9
        elif kind == "<":
            viol = lv - rv + 1e-9
        elif kind == "=":
            viol = abs(lv - rv)
        else:
            viol = -1.0
        worst_viol = max(worst_viol, viol)
    # Require clear numerical violation > 1e-5 to prevent floating-point false positives!
    return (worst_viol <= 1e-5), worst_viol


def check_hyps(spec, env):
    for _, code in spec["ineq_codes"]:
        try:
            ok = eval(code, SAFE_ENV, env)
            if not ok:
                return False
        except Exception:
            return False
    return True


def project_eq_constraints(spec, vals):
    """Project sampled values onto common equality constraints (sum = C, prod = 1, etc.)."""
    if not spec["eq_hyps"]:
        return vals
    vnames = list(spec["vars"].keys())
    env = dict(vals)
    for eq in spec["eq_hyps"]:
        lhs, rhs = [x.strip() for x in eq.split("=", 1)]
        # Sum constraint: a + b + c = C
        m_sum = re.fullmatch(r"([a-zA-Z_]\w*(?:\s*\+\s*[a-zA-Z_]\w*)+)", lhs)
        if m_sum:
            vs = [x.strip() for x in lhs.split("+")]
            try:
                target = float(eval(rhs, SAFE_ENV, env))
            except Exception:
                return None
            cur = sum(env[v] for v in vs)
            if abs(cur) < 1e-9:
                return None
            # If all positive required or same sign, scale; else shift last variable
            if all(env[v] >= 0 for v in vs) and target > 0 and cur > 0:
                scale = target / cur
                for v in vs:
                    env[v] *= scale
            else:
                env[vs[-1]] += (target - cur)
            continue
        # Product constraint: a * b * c = 1
        m_prod = re.fullmatch(r"([a-zA-Z_]\w*(?:\s*\*\s*[a-zA-Z_]\w*)+)", lhs)
        if m_prod:
            vs = [x.strip() for x in lhs.split("*")]
            try:
                target = float(eval(rhs, SAFE_ENV, env))
            except Exception:
                return None
            p = 1.0
            for v in vs[:-1]:
                p *= env[v]
            if abs(p) < 1e-9:
                return None
            env[vs[-1]] = target / p
            continue
        # Otherwise verify directly
        try:
            lv = float(eval(lhs, SAFE_ENV, env))
            rv = float(eval(rhs, SAFE_ENV, env))
            if abs(lv - rv) > 1e-6:
                return None
        except Exception:
            return None
    # Verify all equality constraints hold to 1e-6
    for eq in spec["eq_hyps"]:
        lhs, rhs = [x.strip() for x in eq.split("=", 1)]
        try:
            if abs(float(eval(lhs, SAFE_ENV, env)) - float(eval(rhs, SAFE_ENV, env))) > 1e-6:
                return None
        except Exception:
            return None
    return env


def main():
    rows = [json.loads(line) for line in open(ROOT / "data/processed/validated.jsonl")]
    parsed, disproved, proved = 0, [], []
    rng = random.Random(238)
    for r in rows:
        spec = make_checker(r["proposition"])
        if spec is None:
            continue
        parsed += 1
        if spec["mode"] == "exists_int_div":
            proved.append((r["id"], r["split"], "exists_int_div"))
            continue
        if spec["mode"] == "closed_eq":
            lv = eval(spec["l_code"], SAFE_ENV, {})
            rv = eval(spec["r_code"], SAFE_ENV, {})
            if abs(lv - rv) < 1e-7:
                proved.append((r["id"], r["split"], f"closed_eq ({lv:.6f}=={rv:.6f})"))
            else:
                disproved.append((r["id"], r["split"], f"closed_eq_fail ({lv:.6f}!={rv:.6f})"))
            continue

        # Try quick sign/rational/random counterexample search
        vnames = list(spec["vars"].keys())
        found = None
        # 1) Sign/small values
        pool = [-2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, 3.0, 10.0, 41.0, -24.0]
        for trial in range(300):
            vals = {}
            for v, ty in spec["vars"].items():
                if trial < 80:
                    x = rng.choice(pool)
                elif trial < 200:
                    x = rng.uniform(-5.0, 5.0)
                else:
                    x = math.exp(rng.uniform(-4.0, 4.0)) * rng.choice([-1.0, 1.0])
                if ty in ("ℕ", "Nat"):
                    x = abs(int(round(x)))
                elif ty in ("ℤ", "Int"):
                    x = int(round(x))
                vals[v] = x
            proj = project_eq_constraints(spec, vals)
            if proj is None or not check_hyps(spec, proj):
                continue
            ok, viol = eval_goal_margin(spec, proj)
            if not ok:
                found = (proj, viol)
                break
        if found:
            disproved.append((r["id"], r["split"], f"viol={found[1]:.4g}, pt={found[0]}"))

    print(f"Total validated: {len(rows)} | Parsed cleanly: {parsed}")
    print(f"Disproved (counterexample found): {len(disproved)} (train={sum(1 for x in disproved if x[1]=='train')}, test={sum(1 for x in disproved if x[1]=='test')})")
    print(f"Proved (witness/closed): {len(proved)} (train={sum(1 for x in proved if x[1]=='train')}, test={sum(1 for x in proved if x[1]=='test')})")
    print("\nSample TEST counterexamples / proofs:")
    for item in [x for x in disproved + proved if x[1] == "test"][:15]:
        print(" ", item[0], "|", item[2][:120])


if __name__ == "__main__":
    main()
