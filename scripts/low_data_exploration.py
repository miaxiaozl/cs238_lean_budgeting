"""Systematic exploration of 9 principled low-data & analytical-POMDP techniques
across BOTH cohorts (reused_validation and development), all 3 regimes (0/8/32 train),
all 4 budgets (8/12 calls, 5/15s), and all 5 seeds (exact learning_comparison protocol).

Strictly leak-free; writes only to results/low_data_exploration/.
"""
import copy
import json
import math
import pickle
import random
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from learning_comparison import BUDGETS, select_training
from planner_revision import ACTIONS, read_rows, table_from
from lean_budgeting.advanced_policies import HierarchicalBeliefGreedy, _HierarchicalArmModel
from lean_budgeting.allocation import Action, Arm, Beliefs, ReplayBackend, run_episode, target_group
from lean_budgeting.pomdp_model import StatementBelief, fit_model, statement_family
from lean_budgeting.schema import Statement

OUT = ROOT / "results/low_data_exploration"


# ---------- Observable-only syntactic feature extractor ----------

def syntax_features(statement: Statement) -> list[float]:
    text = statement.proposition
    fam = statement_family(statement)
    is_nat = float("ℕ" in text or "Nat" in text)
    is_real = float("ℝ" in text or "Real" in text)
    is_quant = float("∀" in text or "∃" in text)
    is_closed = 1.0 - is_quant
    is_eq = float("=" in text and "≤" not in text and "≥" not in text and "<" not in text and ">" not in text)
    is_ineq = float(any(op in text for op in ("≤", "≥", "<", ">", "≠")))
    is_mod = float(fam == "modular")
    is_poly = float(fam == "polynomial")
    is_lin = float(fam == "linear")
    return [1.0, is_nat, is_real, is_quant, is_closed, is_eq, is_ineq, is_mod, is_poly, is_lin]


# ---------- Track A: Prior-Calibrated Online Greedy (Jeffreys & Sparse Beta) ----------

class PriorCalibratedToolPolicy:
    """Tool-rate online greedy with configurable Beta(alpha0, beta0) prior.

    Beta(1, 1) has mean 0.50 (optimistic for sparse-success proving, causing
    excessive exploration before exploiting a discovered working tool).
    Beta(0.5, 0.5) (Jeffreys) responds faster to the first observation.
    Beta(0.5, 1.5) (Sparse, mean 0.25 matching zero-data POMDP prior) immediately
    exploits a working tool across all peers after a single certification!
    """

    def __init__(self, statements, beliefs, seed=0, alpha0=0.5, beta0=1.5, group_size_tiebreak=False):
        self.statements = {s.id: s for s in statements}
        self.order = {s.id: i for i, s in enumerate(statements)}
        self.beliefs = copy.deepcopy(beliefs)
        self.alpha0, self.beta0 = alpha0, beta0
        self.group_size_tiebreak = group_size_tiebreak
        self.unit = "attempts"
        self.updates = 0

    def set_budget(self, remaining, unit):
        self.unit = unit

    def choose(self, available, history):
        tried = Counter(a.statement_id for a, _ in history)
        group_counts = Counter()
        if self.group_size_tiebreak:
            seen = set()
            for a in available:
                if a.statement_id not in seen:
                    seen.add(a.statement_id)
                    group_counts[target_group(self.statements[a.statement_id])] += 1

        def score(action):
            s = self.statements[action.statement_id]
            arm = self.beliefs.arm(s, action)
            prob = (self.alpha0 + arm.successes) / (self.alpha0 + self.beta0 + arm.successes + arm.failures)
            cost = 1.0 if self.unit == "attempts" else arm.mean_cost()
            g_bonus = group_counts[target_group(s)] if self.group_size_tiebreak else 0
            return (prob / cost, g_bonus, -tried[action.statement_id], -self.order[action.statement_id])

        return max(available, key=score)

    def observe(self, action, observation):
        self.beliefs.observe(self.statements[action.statement_id], action, observation)
        self.updates += 1


# ---------- Track B: Dual-Direction Coupled Tactic-Truth Bandit ----------

class CoupledTacticTruthPolicy:
    """Factorizes P(cert | s, t, d) = P(valid(d) | s, g) * P(t succeeds | g, valid).

    Key idea: Tactic competence P(t succeeds | g, valid) is SHARED across prove
    and disprove, while truth prevalence P(true | g) is learned per group and
    updated per statement on failure. Uses sparse Beta(0.5, 1.5) competence prior.
    """

    def __init__(self, statements, training_rows=(), seed=0):
        self.statements = {s.id: s for s in statements}
        self.order = {s.id: i for i, s in enumerate(statements)}
        self.unit = "attempts"
        self.updates = 0
        self.tactic_s = defaultdict(float)   # (g, t)
        self.tactic_f = defaultdict(float)   # (g, t)
        self.glob_t_s = defaultdict(float)   # t
        self.glob_t_f = defaultdict(float)   # t
        self.group_true = defaultdict(float)
        self.group_false = defaultdict(float)
        self.costs = defaultdict(lambda: [0.05, 1])  # (g, t, d) -> [sum, n]
        self.stmt_fail_ll = defaultdict(lambda: {"prove": 0.0, "disprove": 0.0})

        # Fit strictly from training rows.
        cert_truth = {}
        for r in training_rows:
            if r["verification"]["status"] == "certified":
                cert_truth[r["statement_id"]] = (r["direction"] == "prove")
        seen = set()
        for r in training_rows:
            st = Statement.from_dict(r["statement"])
            g = target_group(st)
            t, d = r["settings"]["tactic"], r["direction"]
            ok = r["verification"]["status"] == "certified"
            cost = float(r["verification"]["proof_s"])
            self.costs[(g, t, d)][0] += cost
            self.costs[(g, t, d)][1] += 1
            if st.id in cert_truth:
                if st.id not in seen:
                    seen.add(st.id)
                    if cert_truth[st.id]:
                        self.group_true[g] += 1.0
                    else:
                        self.group_false[g] += 1.0
                if cert_truth[st.id] == (d == "prove"):
                    self.tactic_s[(g, t)] += float(ok)
                    self.tactic_f[(g, t)] += float(not ok)
                    self.glob_t_s[t] += float(ok)
                    self.glob_t_f[t] += float(not ok)

    def set_budget(self, remaining, unit):
        self.unit = unit

    def _p_true(self, statement):
        g = target_group(statement)
        p0 = (0.5 + self.group_true[g]) / (1.0 + self.group_true[g] + self.group_false[g])
        ll = self.stmt_fail_ll[statement.id]
        lt = math.log(max(p0, 1e-6)) + ll["prove"]
        lf = math.log(max(1.0 - p0, 1e-6)) + ll["disprove"]
        m = max(lt, lf)
        return math.exp(lt - m) / (math.exp(lt - m) + math.exp(lf - m))

    def _p_tactic(self, g, t):
        # Hierarchical sparse prior: global tactic -> (g, t)
        p_glob = (0.5 + self.glob_t_s[t]) / (2.0 + self.glob_t_s[t] + self.glob_t_f[t])
        return (2.0 * p_glob + self.tactic_s[(g, t)]) / (2.0 + self.tactic_s[(g, t)] + self.tactic_f[(g, t)])

    def choose(self, available, history):
        tried = Counter(a.statement_id for a, _ in history)
        group_counts = Counter()
        seen = set()
        for a in available:
            if a.statement_id not in seen:
                seen.add(a.statement_id)
                group_counts[target_group(self.statements[a.statement_id])] += 1

        def score(action):
            s = self.statements[action.statement_id]
            g = target_group(s)
            pt = self._p_true(s)
            p_dir = pt if action.direction == "prove" else (1.0 - pt)
            p_tac = self._p_tactic(g, action.tactic)
            prob = p_dir * p_tac
            c_sum, c_n = self.costs[(g, action.tactic, action.direction)]
            cost = 1.0 if self.unit == "attempts" else max(c_sum / c_n, 1e-4)
            return (prob / cost, group_counts[g], -tried[action.statement_id], -self.order[action.statement_id])

        return max(available, key=score)

    def observe(self, action, observation):
        s = self.statements[action.statement_id]
        g = target_group(s)
        t, d = action.tactic, action.direction
        self.costs[(g, t, d)][0] += observation.cost_s
        self.costs[(g, t, d)][1] += 1
        if observation.status == "certified":
            self.tactic_s[(g, t)] += 1.0
            self.glob_t_s[t] += 1.0
            if d == "prove":
                self.group_true[g] += 1.0
            else:
                self.group_false[g] += 1.0
        else:
            p_tac = min(max(self._p_tactic(g, t), 0.1), 0.85)
            self.stmt_fail_ll[s.id][d] += math.log(1.0 - p_tac)
            pt_post = self._p_true(s)
            q_valid = pt_post if d == "prove" else (1.0 - pt_post)
            self.tactic_f[(g, t)] += q_valid
            self.glob_t_f[t] += q_valid
        self.updates += 1


# ---------- Track C: Online Contextual Logistic Regression Bandit ----------

class OnlineLogisticContextualPolicy:
    """L2-regularized online logistic regression per (tactic, direction) over
    purely observable syntactic features, with diagonal Laplace uncertainty.
    """

    def __init__(self, statements, training_rows=(), seed=0, lr=0.45, l2=0.5, ucb_w=0.0):
        self.statements = {s.id: s for s in statements}
        self.order = {s.id: i for i, s in enumerate(statements)}
        self.feats = {s.id: syntax_features(s) for s in statements}
        self.dim = len(next(iter(self.feats.values())))
        self.lr, self.l2, self.ucb_w = lr, l2, ucb_w
        self.unit = "attempts"
        self.updates = 0
        # Initialize bias to -1.1 (sigmoid(-1.1) ~= 0.25 sparse prior!).
        self.w = defaultdict(lambda: [-1.1] + [0.0] * (self.dim - 1))
        self.h = defaultdict(lambda: [l2] * self.dim)  # diagonal Hessian
        self.costs = defaultdict(lambda: [0.05, 1])

        # Fit on training rows with 5 epochs of online Newton/SGD.
        if training_rows:
            parsed = [(Statement.from_dict(r["statement"]), r["settings"]["tactic"], r["direction"],
                       1.0 if r["verification"]["status"] == "certified" else 0.0,
                       float(r["verification"]["proof_s"])) for r in training_rows]
            for st, t, d, _, cost in parsed:
                self.costs[(target_group(st), t, d)][0] += cost
                self.costs[(target_group(st), t, d)][1] += 1
            for _ in range(6):
                for st, t, d, y, _ in parsed:
                    self._update_weights((t, d), syntax_features(st), y, step=0.25)

    def _sigmoid(self, z):
        if z >= 0:
            return 1.0 / (1.0 + math.exp(-z))
        ez = math.exp(z)
        return ez / (1.0 + ez)

    def _update_weights(self, key, x, y, step=None):
        w = self.w[key]
        h = self.h[key]
        z = sum(wi * xi for wi, xi in zip(w, x))
        p = self._sigmoid(z)
        grad_scale = y - p
        step_size = self.lr if step is None else step
        for i in range(self.dim):
            h[i] += p * (1.0 - p) * (x[i] ** 2)
            # Preconditioned online Newton step with L2 shrinkage toward prior.
            prior_i = -1.1 if i == 0 else 0.0
            w[i] += step_size * (grad_scale * x[i] - self.l2 * 0.1 * (w[i] - prior_i)) / max(math.sqrt(h[i]), 0.5)

    def set_budget(self, remaining, unit):
        self.unit = unit

    def choose(self, available, history):
        tried = Counter(a.statement_id for a, _ in history)

        def score(action):
            x = self.feats[action.statement_id]
            key = (action.tactic, action.direction)
            w = self.w[key]
            h = self.h[key]
            z = sum(wi * xi for wi, xi in zip(w, x))
            if self.ucb_w > 0:
                var = sum((xi ** 2) / max(hi, 1e-4) for xi, hi in zip(x, h))
                z += self.ucb_w * math.sqrt(var)
            p = self._sigmoid(z)
            g = target_group(self.statements[action.statement_id])
            c_sum, c_n = self.costs[(g, action.tactic, action.direction)]
            cost = 1.0 if self.unit == "attempts" else max(c_sum / c_n, 1e-4)
            return (p / cost, -tried[action.statement_id], -self.order[action.statement_id])

        return max(available, key=score)

    def observe(self, action, observation):
        x = self.feats[action.statement_id]
        y = 1.0 if observation.status == "certified" else 0.0
        self._update_weights((action.tactic, action.direction), x, y)
        g = target_group(self.statements[action.statement_id])
        self.costs[(g, action.tactic, action.direction)][0] += observation.cost_s
        self.costs[(g, action.tactic, action.direction)][1] += 1
        self.updates += 1


# ---------- Track D: Exact Analytical 2-Step VoI & Gittins Index POMDP ----------

class AnalyticalVoIPOMDP(HierarchicalBeliefGreedy):
    """Exact 2-step Bellman Value-of-Information over the 21-point StatementBelief grid.

    Evaluates immediate certification + expected 1-step continuation value on the
    same statement after a failure (using exact Bayesian posterior update without
    Monte Carlo noise or POMCP's 1.7s overhead).
    """

    def __init__(self, statements, action_order, model, seed=0, training_rows=(), gamma=0.5, mode="voi"):
        super().__init__(statements, action_order, model, seed, training_rows=training_rows)
        self.gamma = gamma
        self.mode = mode  # "voi" or "gittins"

    def choose(self, available, history):
        if not available:
            return super().choose(available, history)
        by_stmt = defaultdict(list)
        for a in available:
            by_stmt[a.statement_id].append(a)

        from lean_budgeting.allocation import Observation
        fail_obs = Observation("failed", 0.05, "failed")

        best_action = None
        best_val = -1.0
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            b = self.beliefs[sid]
            for a in acts:
                p1 = self.model.success_probability(st, b, a)
                c1 = 1.0 if self.unit == "attempts" else self.model.mean_cost(st, a)
                r1 = p1 / max(c1, 1e-6)

                # Compute exact posterior belief if `a` fails.
                rem_acts = [a2 for a2 in acts if a2 != a]
                if not rem_acts or (self.unit == "attempts" and self.remaining <= 1.0):
                    val = r1
                else:
                    try:
                        b_fail = self.model.update(st, b, a, fail_obs)
                        best_next_p, best_next_c = 0.0, 1.0
                        best_next_r = 0.0
                        for a2 in rem_acts:
                            p2 = self.model.success_probability(st, b_fail, a2)
                            c2 = 1.0 if self.unit == "attempts" else self.model.mean_cost(st, a2)
                            if p2 / max(c2, 1e-6) > best_next_r:
                                best_next_r = p2 / max(c2, 1e-6)
                                best_next_p, best_next_c = p2, c2
                        if self.mode == "gittins":
                            # Exact 2-step Gittins index: max(p1/c1, (p1 + (1-p1)*p2) / (c1 + (1-p1)*c2))
                            r2 = (p1 + (1.0 - p1) * best_next_p) / max(c1 + (1.0 - p1) * best_next_c, 1e-6)
                            val = max(r1, r2)
                        else:
                            # Exact 2-step VoI lookahead: immediate rate + discounted continuation gain
                            val = (p1 + (1.0 - p1) * self.gamma * best_next_p) / max(c1, 1e-6)
                    except ValueError:
                        val = r1
                if val > best_val:
                    best_val = val
                    best_action = a
        return best_action


def inspect_error_category_signal(training_rows):
    """Quantify Lean error_category signal on the 32 training statements (train-only!)."""
    truth = {r["statement_id"]: r["direction"] == "prove" for r in training_rows if r["verification"]["status"] == "certified"}
    counts = defaultdict(Counter)
    for r in training_rows:
        if r["statement_id"] not in truth or r["verification"]["status"] == "certified":
            continue
        valid = truth[r["statement_id"]] == (r["direction"] == "prove")
        cat = r["verification"]["error_category"] or "failed"
        counts["valid_dir_fail" if valid else "wrong_dir_fail"][cat] += 1
    print("=== TRAINING-ONLY ERROR CATEGORY SIGNAL (32 training statements) ===")
    all_cats = sorted(set(counts["valid_dir_fail"]) | set(counts["wrong_dir_fail"]))
    v_tot = sum(counts["valid_dir_fail"].values())
    w_tot = sum(counts["wrong_dir_fail"].values())
    for c in all_cats:
        vc, wc = counts["valid_dir_fail"][c], counts["wrong_dir_fail"][c]
        print(f"  {c:22s}: valid_dir={vc:3d}/{v_tot} ({vc/v_tot*100:5.1f}%) | wrong_dir={wc:3d}/{w_tot} ({wc/w_tot*100:5.1f}%)")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    old = read_rows(ROOT / "results/allocation_pilot/attempts.jsonl")
    new = read_rows(ROOT / "results/planner_revision/attempts.jsonl")
    training = [r for r in old + new if r["statement"]["split"] == "train"]
    dev = [r for r in read_rows(ROOT / "results/pomdp_pilot/attempts.jsonl")
           if r["statement"]["source"] != "internlm/Lean-Workbook"]
    cohorts = {
        "reused_validation": [r for r in new if r["statement"]["split"] == "validation"],
        "development": dev,
    }
    setup = json.loads((ROOT / "results/planner_revision/collection_manifest.json").read_text())["shared_setup_s"]
    regimes = {"none": 0, "small": 8, "all": 32}
    seeds = list(range(5))

    inspect_error_category_signal(training)

    methods = [
        "jeffreys_beta_greedy",
        "sparse_beta_greedy",
        "sparse_beta_group_sweep",
        "coupled_tactic_truth",
        "contextual_logistic",
        "contextual_logistic_ucb",
        "analytical_voi_pomdp",
        "gittins_index_pomdp",
    ]

    starts = {}
    for regime, count in regimes.items():
        for seed in seeds:
            rows = select_training(training, count, seed)
            pomdp_model = fit_model(rows, feature_applicability=True)
            rates = Beliefs()
            for r in rows:
                action, outcome = next(iter(table_from([r]).items()))
                rates.observe(Statement.from_dict(r["statement"]), action, outcome)
            starts[regime, seed] = (rows, pomdp_model, rates)

    summaries = []
    for cohort, rows in cohorts.items():
        targets = list({r["statement_id"]: Statement.from_dict(r["statement"]) for r in rows}.values())
        table = table_from(rows)
        for unit, budget in BUDGETS:
            for regime in regimes:
                for method in methods:
                    eps = []
                    for seed in seeds:
                        ordered = list(targets)
                        random.Random(seed).shuffle(ordered)
                        actions = list(ACTIONS)
                        random.Random(2000 + seed).shuffle(actions)
                        train_rows, pomdp_model, rates = starts[regime, seed]
                        if method == "jeffreys_beta_greedy":
                            p = PriorCalibratedToolPolicy(ordered, rates, seed, alpha0=0.5, beta0=0.5)
                        elif method == "sparse_beta_greedy":
                            p = PriorCalibratedToolPolicy(ordered, rates, seed, alpha0=0.5, beta0=1.5)
                        elif method == "sparse_beta_group_sweep":
                            p = PriorCalibratedToolPolicy(ordered, rates, seed, alpha0=0.5, beta0=1.5, group_size_tiebreak=True)
                        elif method == "coupled_tactic_truth":
                            p = CoupledTacticTruthPolicy(ordered, train_rows, seed)
                        elif method == "contextual_logistic":
                            p = OnlineLogisticContextualPolicy(ordered, train_rows, seed, ucb_w=0.0)
                        elif method == "contextual_logistic_ucb":
                            p = OnlineLogisticContextualPolicy(ordered, train_rows, seed, ucb_w=0.35)
                        elif method == "analytical_voi_pomdp":
                            p = AnalyticalVoIPOMDP(ordered, actions, pomdp_model, seed, training_rows=train_rows, mode="voi")
                        else:
                            p = AnalyticalVoIPOMDP(ordered, actions, pomdp_model, seed, training_rows=train_rows, mode="gittins")
                        res = run_episode(ordered, actions, ReplayBackend(table), p, budget, unit, setup)
                        eps.append(res)
                    summaries.append({
                        "cohort": cohort, "unit": unit, "budget": budget, "regime": regime, "policy": method,
                        "counts": [e["certified"] for e in eps],
                        "mean_certified": statistics.mean(e["certified"] for e in eps),
                        "mean_policy_s": statistics.mean(e["policy_s"] for e in eps),
                        "max_overrun_s": max(e["budget_overrun_s"] for e in eps),
                    })

    (OUT / "summary.json").write_text(json.dumps(summaries, indent=2) + "\n")

    for cohort in ("reused_validation", "development"):
        print(f"\n==================== {cohort.upper()} ====================")
        for unit, budget in (("attempts", 8), ("attempts", 12), ("seconds", 5)):
            print(f"\n--- {unit} = {budget} ---")
            print(f"{'Method':26s} | {'0 train':>8s} | {'8 train':>8s} | {'32 train':>8s} | {'plan_s(0/8/32)':>18s}")
            for m in methods:
                vals, ps = {}, {}
                for reg in ("none", "small", "all"):
                    s = next(x for x in summaries if x["cohort"] == cohort and x["unit"] == unit and x["budget"] == budget and x["regime"] == reg and x["policy"] == m)
                    vals[reg] = s["mean_certified"]
                    ps[reg] = s["mean_policy_s"]
                print(f"{m:26s} | {vals['none']:8.2f} | {vals['small']:8.2f} | {vals['all']:8.2f} | {ps['none']:.3f}/{ps['small']:.3f}/{ps['all']:.3f}")
    print(f"\nMax overrun across all episodes: {max(s['max_overrun_s'] for s in summaries):.6f} s")


if __name__ == "__main__":
    main()
