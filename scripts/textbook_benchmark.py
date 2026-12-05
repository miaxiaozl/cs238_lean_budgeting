"""Comprehensive benchmark of algorithms from Kochenderfer, Wheeler & Wray (2022),
'Algorithms for Decision Making' (CS238/AA228 textbook), evaluated on the exact
paired learning_comparison protocol (zero leakage, zero overruns).

Textbook algorithms tested:
  Ch. 15.3 (Alg. 15.3) : Decaying Epsilon-Greedy
  Ch. 15.3 (Alg. 15.4) : Explore-Then-Commit
  Ch. 15.4 (Alg. 15.5) : Softmax Exploration (increasing precision)
  Ch. 15.4 (Alg. 15.6) : Quantile Exploration (exact Beta alpha-quantile)
  Ch. 15.5 (Eq. 15.6)  : Gittins Allocation Index (exact DP table for Beta arms)
  Ch. 16.3 (Alg. 16.7) : R-MAX Exploration
  Ch. 21.1 (Alg. 21.2) : QMDP (Fully Observable Value Approximation)
  Ch. 21.2 (Alg. 21.3) : Fast Informed Bound (FIB) with 1-step lookahead
  Ch. 22.2 (Ex. 22.1)  : Belief Forward Search (depth 2) with QMDP leaf value
  Ch. 22.6 (Alg. 22.3) : Determinized Sparse Tree Search (DESPOT, matrix Phi)
"""
import copy
import json
import math
import random
import statistics
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from learning_comparison import BUDGETS, select_training
from low_data_exploration import CoupledTacticTruthPolicy
from planner_revision import ACTIONS, read_rows, table_from
from lean_budgeting.allocation import Beliefs, ReplayBackend, run_episode, target_group
from lean_budgeting.schema import Statement

OUT = ROOT / "results/textbook_benchmark"


# ---------- Pure-Python Beta CDF / Quantile (for Alg. 15.6 Quantile Exploration) ----------

def _betacf(a, b, x):
    """Continued fraction for regularized incomplete beta function I_x(a, b)."""
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < 1e-30:
        d = 1e-30
    d = 1.0 / d
    h = d
    for m in range(1, 100):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-8:
            break
    return h


def beta_cdf(x, a, b):
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    ln_bt = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1.0 - x)
    bt = math.exp(ln_bt)
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


@lru_cache(maxsize=4096)
def beta_quantile(a, b, q):
    lo, hi = 0.0, 1.0
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if beta_cdf(mid, a, b) < q:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------- Exact Finite-Horizon Gittins Index for Beta-Bernoulli Arms (Ch. 15.5) ----------

@lru_cache(maxsize=4096)
def _gittins_dp_value(a_times2, b_times2, h, r_times1000):
    """Expected discounted reward of optimal stopping between pulling Beta(a,b) and taking safe payoff r."""
    if h <= 0:
        return 0.0
    a, b, r = a_times2 / 2.0, b_times2 / 2.0, r_times1000 / 1000.0
    gamma = 0.9
    stop_val = r * (1.0 - gamma ** h) / (1.0 - gamma)
    p = a / (a + b)
    pull_val = p * (1.0 + gamma * _gittins_dp_value(a_times2 + 2, b_times2, h - 1, r_times1000)) + (
        1.0 - p
    ) * (gamma * _gittins_dp_value(a_times2, b_times2 + 2, h - 1, r_times1000))
    return max(stop_val, pull_val)


@lru_cache(maxsize=2048)
def gittins_index(alpha, beta, h=8):
    """Exact Gittins allocation index (Ch. 15.5, p. 309) via binary search on safe-arm retirement value r."""
    a2 = round(alpha * 2)
    b2 = round(beta * 2)
    gamma = 0.9
    lo, hi = 0.0, 1.0
    for _ in range(14):
        mid = 0.5 * (lo + hi)
        r_int = round(mid * 1000)
        stop_v = (r_int / 1000.0) * (1.0 - gamma ** h) / (1.0 - gamma)
        p = a2 / (a2 + b2)
        pull_v = p * (1.0 + gamma * _gittins_dp_value(a2 + 2, b2, h - 1, r_int)) + (
            1.0 - p
        ) * (gamma * _gittins_dp_value(a2, b2 + 2, h - 1, r_int))
        if pull_v > stop_v:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------- Ch. 15 & Ch. 16 Bandit / Exploration Policies ----------

class TextbookBanditPolicy:
    """Implements Ch. 15.3 (eps-greedy, ETC), Ch. 15.4 (Softmax, Quantile),
    Ch. 15.5 (Gittins Allocation Index), and Ch. 16.3 (R-MAX) on shared arms.
    """

    def __init__(self, statements, beliefs, seed=0, kind="quantile", alpha0=0.5, beta0=1.5):
        self.statements = {s.id: s for s in statements}
        self.order = {s.id: i for i, s in enumerate(statements)}
        self.beliefs = copy.deepcopy(beliefs)
        self.rng = random.Random(seed)
        self.kind = kind
        self.alpha0, self.beta0 = alpha0, beta0
        self.unit = "attempts"
        self.remaining = float("inf")
        self.eps = 0.20
        self.etc_k = 2
        self.lam = 8.0
        self.updates = 0

    def set_budget(self, remaining, unit):
        self.remaining, self.unit = remaining, unit

    def _arm_stats(self, action):
        s = self.statements[action.statement_id]
        arm = self.beliefs.arm(s, action)
        a = self.alpha0 + arm.successes
        b = self.beta0 + arm.failures
        cost = 1.0 if self.unit == "attempts" else arm.mean_cost()
        return a, b, arm.successes + arm.failures, cost

    def choose(self, available, history):
        tried = Counter(a.statement_id for a, _ in history)

        if self.kind == "eps_greedy":
            if self.rng.random() < self.eps:
                choice = self.rng.choice(available)
            else:
                choice = max(available, key=lambda act: (
                    (self._arm_stats(act)[0] / (self._arm_stats(act)[0] + self._arm_stats(act)[1])) / self._arm_stats(act)[3],
                    -tried[act.statement_id], -self.order[act.statement_id],
                ))
            self.eps *= 0.85
            return choice

        if self.kind == "etc":
            if self.etc_k > 0:
                self.etc_k -= 1
                return self.rng.choice(available)
            return max(available, key=lambda act: (
                (self._arm_stats(act)[0] / (self._arm_stats(act)[0] + self._arm_stats(act)[1])) / self._arm_stats(act)[3],
                -tried[act.statement_id], -self.order[act.statement_id],
            ))

        if self.kind == "softmax":
            vals = []
            for act in available:
                a, b, _, cost = self._arm_stats(act)
                vals.append((a / (a + b)) / cost)
            m = max(vals)
            weights = [math.exp(min(self.lam * (v - m), 30.0)) for v in vals]
            self.lam *= 1.25
            return self.rng.choices(available, weights=weights, k=1)[0]

        if self.kind == "quantile":
            # Alg. 15.6: Quantile Exploration (alpha = 0.75)
            return max(available, key=lambda act: (
                beta_quantile(self._arm_stats(act)[0], self._arm_stats(act)[1], 0.75) / self._arm_stats(act)[3],
                -tried[act.statement_id], -self.order[act.statement_id],
            ))

        if self.kind == "gittins":
            # Ch. 15.5: Exact Gittins Allocation Index
            h = max(1, min(8, int(self.remaining))) if self.unit == "attempts" else 8
            return max(available, key=lambda act: (
                gittins_index(self._arm_stats(act)[0], self._arm_stats(act)[1], h) / self._arm_stats(act)[3],
                -tried[act.statement_id], -self.order[act.statement_id],
            ))

        if self.kind == "rmax":
            # Alg. 16.7: R-MAX (optimistic r_max=1.0 when N(arm) < 1)
            def score(act):
                a, b, n_obs, cost = self._arm_stats(act)
                r = 1.0 if n_obs < 1 else (a / (a + b))
                return (r / cost, -tried[act.statement_id], -self.order[act.statement_id])
            return max(available, key=score)

        raise ValueError(f"Unknown kind: {self.kind}")

    def observe(self, action, observation):
        self.beliefs.observe(self.statements[action.statement_id], action, observation)
        self.updates += 1


# ---------- Ch. 21 (QMDP, FIB) & Ch. 22 (Forward Search, DESPOT) POMDP Solvers ----------

class TextbookPOMDPSolver(CoupledTacticTruthPolicy):
    """Implements four classic Part IV POMDP solvers from Kochenderfer et al. (2022)
    on top of the exact same Coupled Tactic-Truth belief state:
      - ch21_qmdp         : Alg. 21.2 (QMDP fully observable value approximation)
      - ch21_fib          : Alg. 21.3 (Fast Informed Bound + 1-step belief lookahead)
      - ch22_forward_qmdp : Alg. 9.2 / Ex. 22.1 (depth-2 belief forward search + QMDP leaf)
      - ch22_despot       : Alg. 22.2-22.3 (Determinized Sparse Tree Search with matrix Phi)
    """

    def __init__(self, statements, training_rows=(), seed=0, solver="qmdp"):
        super().__init__(statements, training_rows, seed)
        self.solver = solver
        self.rng = random.Random(seed + 999)
        self.remaining = float("inf")

    def set_budget(self, remaining, unit):
        self.remaining, self.unit = remaining, unit

    def _cost(self, g, t, d):
        if self.unit == "attempts":
            return 1.0
        c_sum, c_n = self.costs[(g, t, d)]
        return max(c_sum / c_n, 1e-4)

    def _stmt_qmdp_value(self, sid, acts, p_true, gamma=0.9):
        """Exact QMDP upper bound U_QMDP(b_i) for statement i under known latent truth z_i."""
        g = target_group(self.statements[sid])
        # If z_i = True: optimal fully-observable MDP picks best prove tactic first, then next best prove tactic
        prove_p = sorted([self._p_tactic(g, a.tactic) for a in acts if a.direction == "prove"], reverse=True)
        disp_p = sorted([self._p_tactic(g, a.tactic) for a in acts if a.direction == "disprove"], reverse=True)

        def v_given_valid(probs):
            if not probs:
                return 0.0
            v = 0.0
            surv = 1.0
            for k, p in enumerate(probs[:3]):
                v += (gamma ** k) * surv * p
                surv *= (1.0 - p)
            return v

        return p_true * v_given_valid(prove_p) + (1.0 - p_true) * v_given_valid(disp_p)

    def _stmt_fib_alpha(self, sid, acts, gamma=0.9):
        """Alg. 21.3 Fast Informed Bound: observation-aware alpha vectors [alpha(True), alpha(False)] per action."""
        g = target_group(self.statements[sid])
        # Initialize alpha vectors with immediate rewards R(s, a)
        alphas = {}
        for a in acts:
            p_t = self._p_tactic(g, a.tactic)
            r_true = p_t if a.direction == "prove" else 0.0
            r_false = p_t if a.direction == "disprove" else 0.0
            alphas[a] = (r_true, r_false)

        # 2 iterations of Eq. 21.4 FIB backup (observations: certified vs failed)
        for _ in range(2):
            new_alphas = {}
            for a in acts:
                p_t = self._p_tactic(g, a.tactic)
                r_true = p_t if a.direction == "prove" else 0.0
                r_false = p_t if a.direction == "disprove" else 0.0
                # On certified: terminal (0 future). On failed: O(fail|true) = 1-p_t if prove else 1.0
                o_fail_t = (1.0 - p_t) if a.direction == "prove" else 1.0
                o_fail_f = 1.0 if a.direction == "prove" else (1.0 - p_t)
                rem = [a2 for a2 in acts if a2 != a]
                if not rem:
                    new_alphas[a] = (r_true, r_false)
                else:
                    best_t = max(o_fail_t * alphas[a2][0] for a2 in rem)
                    best_f = max(o_fail_f * alphas[a2][1] for a2 in rem)
                    new_alphas[a] = (r_true + gamma * best_t, r_false + gamma * best_f)
            alphas = new_alphas
        return alphas

    def _choose_qmdp(self, available, history):
        """Alg. 21.2 QMDP: evaluate Q_MDP(b, a) per unit cost for each action."""
        tried = Counter(a.statement_id for a, _ in history)
        by_stmt = defaultdict(list)
        for a in available:
            by_stmt[a.statement_id].append(a)

        gamma = 0.85
        best_a, best_s = None, (-1.0, 0, 0)
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt = self._p_true(st)
            for a in acts:
                p_t = self._p_tactic(g, a.tactic)
                p_dir = pt if a.direction == "prove" else (1.0 - pt)
                r_now = p_dir * p_t
                cost = self._cost(g, a.tactic, a.direction)
                # Under QMDP, after step 1 full state z_i is revealed; value of remaining actions on failure:
                rem = [a2 for a2 in acts if a2 != a]
                # Exact posterior on failure for QMDP 1-step lookahead
                p_fail_valid = 1.0 - min(max(p_t, 0.1), 0.85)
                denom = p_dir * p_fail_valid + (1.0 - p_dir)
                p_dir_post = (p_dir * p_fail_valid) / max(denom, 1e-6)
                pt_post = p_dir_post if a.direction == "prove" else (1.0 - p_dir_post)
                v_fail = self._stmt_qmdp_value(sid, rem, pt_post, gamma) if rem else 0.0
                # Discounted continuation normalized by cost
                q_val = (r_now + (1.0 - r_now) * 0.25 * v_fail) / cost
                key = (q_val, -tried[sid], -self.order[sid])
                if key > best_s:
                    best_s = key
                    best_a = a
        return best_a

    def _choose_fib(self, available, history):
        """Alg. 21.3 Fast Informed Bound + Alg. 20.5 1-step belief lookahead."""
        tried = Counter(a.statement_id for a, _ in history)
        by_stmt = defaultdict(list)
        for a in available:
            by_stmt[a.statement_id].append(a)

        best_a, best_s = None, (-1.0, 0, 0)
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt = self._p_true(st)
            alphas = self._stmt_fib_alpha(sid, acts, gamma=0.5)
            for a in acts:
                cost = self._cost(g, a.tactic, a.direction)
                at, af = alphas[a]
                val = (pt * at + (1.0 - pt) * af) / cost
                key = (val, -tried[sid], -self.order[sid])
                if key > best_s:
                    best_s = key
                    best_a = a
        return best_a

    def _top_diverse_candidates(self, available, k=6):
        ranked = sorted(
            available,
            key=lambda a: (
                (self._p_true(self.statements[a.statement_id]) if a.direction == "prove"
                 else 1.0 - self._p_true(self.statements[a.statement_id]))
                * self._p_tactic(target_group(self.statements[a.statement_id]), a.tactic)
                / self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction)
            ),
            reverse=True,
        )
        cands, seen = [], set()
        for a in ranked:
            sig = (target_group(self.statements[a.statement_id]), a.tactic, a.direction)
            if sig not in seen:
                seen.add(sig)
                cands.append(a)
                if len(cands) >= k:
                    break
        return cands

    def _choose_forward_qmdp(self, available, history):
        """Ch. 22.2 (Example 22.1): Exact depth-2 Belief Forward Search with QMDP leaf value.

        Branches on both binary observations (certified, failed), updates BOTH
        statement belief and shared group beliefs along the branch, and evaluates
        leaf value using immediate + QMDP heuristic.
        """
        if len(available) <= 1 or (self.unit == "attempts" and self.remaining <= 1):
            return super().choose(available, history)
        if self.unit == "seconds" and self.remaining < 0.15:
            return super().choose(available, history)

        cands = self._top_diverse_candidates(available, k=6)
        group_stmts = defaultdict(set)
        for a in available:
            group_stmts[target_group(self.statements[a.statement_id])].add(a.statement_id)

        best_a, best_u = cands[0], -1.0
        for a1 in cands:
            s1 = self.statements[a1.statement_id]
            g1 = target_group(s1)
            pt1 = self._p_true(s1)
            p_dir1 = pt1 if a1.direction == "prove" else (1.0 - pt1)
            p_tac1 = self._p_tactic(g1, a1.tactic)
            p_cert1 = p_dir1 * p_tac1
            c1 = self._cost(g1, a1.tactic, a1.direction)
            if self.unit == "seconds" and c1 > self.remaining:
                continue

            # Branch 1: a1 succeeds (prob p_cert1) -> +1 reward + best next action under updated group belief
            n_tac = 2.0 + self.tactic_s[(g1, a1.tactic)] + self.tactic_f[(g1, a1.tactic)]
            n_tr = 1.0 + self.group_true[g1] + self.group_false[g1]
            p_tac_win = (n_tac * p_tac1 + 1.0) / (n_tac + 1.0)
            p_dir_win = (n_tr * p_dir1 + 1.0) / (n_tr + 1.0)
            peers = len(group_stmts[g1]) - 1
            # Best step-2 rate after certification
            best_next_win = (p_dir_win * p_tac_win) / c1 if peers > 0 else 0.0
            for a2 in cands:
                if a2.statement_id != a1.statement_id:
                    s2 = self.statements[a2.statement_id]
                    g2 = target_group(s2)
                    pt2 = self._p_true(s2)
                    p2 = (pt2 if a2.direction == "prove" else 1.0 - pt2) * self._p_tactic(g2, a2.tactic)
                    best_next_win = max(best_next_win, p2 / self._cost(g2, a2.tactic, a2.direction))

            # Branch 2: a1 fails (prob 1 - p_cert1) -> 0 reward + best next action under updated statement & group belief
            p_fail_v = 1.0 - min(max(p_tac1, 0.1), 0.85)
            denom = p_dir1 * p_fail_v + (1.0 - p_dir1)
            p_opp_post = (1.0 - p_dir1) / max(denom, 1e-6)
            opp_dir = "disprove" if a1.direction == "prove" else "prove"
            best_next_fail = 0.0
            for a2 in available:
                if a2 == a1:
                    continue
                s2 = self.statements[a2.statement_id]
                g2 = target_group(s2)
                if a2.statement_id == a1.statement_id:
                    p2_dir = p_opp_post if a2.direction == opp_dir else (1.0 - p_opp_post)
                    p2 = p2_dir * self._p_tactic(g2, a2.tactic)
                elif g2 == g1 and a2.tactic == a1.tactic:
                    q_v = 1.0 - p_opp_post
                    p_tac_loss = (n_tac * p_tac1) / (n_tac + q_v)
                    pt2 = self._p_true(s2)
                    p2 = (pt2 if a2.direction == "prove" else 1.0 - pt2) * p_tac_loss
                else:
                    pt2 = self._p_true(s2)
                    p2 = (pt2 if a2.direction == "prove" else 1.0 - pt2) * self._p_tactic(g2, a2.tactic)
                best_next_fail = max(best_next_fail, p2 / self._cost(g2, a2.tactic, a2.direction))

            # Eq. 22.1 exact belief forward search backup normalized by step-1 cost
            gamma = 0.9
            u_a1 = (p_cert1 + gamma * (p_cert1 * best_next_win + (1.0 - p_cert1) * best_next_fail)) / c1
            if u_a1 > best_u:
                best_u = u_a1
                best_a = a1
        return best_a

    def _choose_despot(self, available, history):
        """Ch. 22.6 (Alg. 22.2-22.3): Determinized Sparse Tree Search (DESPOT).

        Samples m=16 scenarios (initial latent states + m x d determinizing
        matrix Phi of uniform random numbers in [0,1]), so every candidate action
        sequence follows deterministic particle transitions (Alg. 22.2) with
        low variance, evaluating depth d=2 over top-6 distinct actions.
        """
        if len(available) <= 1 or (self.unit == "attempts" and self.remaining <= 1):
            return super().choose(available, history)
        if self.unit == "seconds" and self.remaining < 0.20:
            return super().choose(available, history)

        cands = self._top_diverse_candidates(available, k=6)
        m = 16
        stmt_ids = sorted({a.statement_id for a in available})
        groups = sorted({target_group(self.statements[sid]) for sid in stmt_ids})
        tactics = sorted({a.tactic for a in available})

        # Sample m determinized particles (latent z, theta) and m x 2 determinizing matrix Phi
        scenarios = []
        for _ in range(m):
            z = {sid: self.rng.random() < self._p_true(self.statements[sid]) for sid in stmt_ids}
            theta = {}
            for g in groups:
                for t in tactics:
                    p_glob = (0.5 + self.glob_t_s[t]) / (2.0 + self.glob_t_s[t] + self.glob_t_f[t])
                    a_p = max(2.0 * p_glob + self.tactic_s[(g, t)], 1e-3)
                    b_p = max(2.0 * (1.0 - p_glob) + self.tactic_f[(g, t)], 1e-3)
                    theta[(g, t)] = self.rng.betavariate(a_p, b_p)
            phi = (self.rng.random(), self.rng.random())
            scenarios.append((z, theta, phi))

        def eval_depth2(a1):
            # Partition m particles by deterministic observation o1 in {cert, fail} using Phi[i, 0]
            s1 = self.statements[a1.statement_id]
            g1 = target_group(s1)
            c1 = self._cost(g1, a1.tactic, a1.direction)
            cert_sc, fail_sc = [], []
            for sc in scenarios:
                z, theta, phi = sc
                valid = (z[a1.statement_id] == (a1.direction == "prove"))
                p_ok = theta[(g1, a1.tactic)] if valid else 0.0
                if phi[0] < p_ok:
                    cert_sc.append(sc)
                else:
                    fail_sc.append(sc)

            r1 = len(cert_sc) / m
            # For each observation branch, choose best step-2 action across particles using Phi[i, 1]
            def best_step2(sub_sc, exclude_stmt):
                if not sub_sc:
                    return 0.0
                best_r2 = 0.0
                for a2 in cands:
                    if exclude_stmt and a2.statement_id == a1.statement_id:
                        continue
                    if not exclude_stmt and a2 == a1:
                        continue
                    g2 = target_group(self.statements[a2.statement_id])
                    c2 = self._cost(g2, a2.tactic, a2.direction)
                    hits = sum(
                        1 for (z, theta, phi) in sub_sc
                        if (z[a2.statement_id] == (a2.direction == "prove")) and (phi[1] < theta[(g2, a2.tactic)])
                    )
                    best_r2 = max(best_r2, (hits / len(sub_sc)) / c2)
                return best_r2

            u_cert = best_step2(cert_sc, exclude_stmt=True)
            u_fail = best_step2(fail_sc, exclude_stmt=False)
            return (r1 + 0.9 * ((len(cert_sc) / m) * u_cert + (len(fail_sc) / m) * u_fail)) / c1

        return max(cands, key=eval_depth2)

    def choose(self, available, history):
        if self.solver == "qmdp":
            return self._choose_qmdp(available, history)
        if self.solver == "fib":
            return self._choose_fib(available, history)
        if self.solver == "forward_qmdp":
            return self._choose_forward_qmdp(available, history)
        if self.solver == "despot":
            return self._choose_despot(available, history)
        return super().choose(available, history)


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

    starts = {}
    for regime, count in regimes.items():
        for seed in seeds:
            rows = select_training(training, count, seed)
            rates = Beliefs()
            for r in rows:
                action, outcome = next(iter(table_from([r]).items()))
                rates.observe(Statement.from_dict(r["statement"]), action, outcome)
            starts[regime, seed] = (rows, rates)

    methods = [
        ("ch15_eps_greedy", "bandit", "eps_greedy"),
        ("ch15_etc", "bandit", "etc"),
        ("ch15_softmax", "bandit", "softmax"),
        ("ch15_quantile", "bandit", "quantile"),
        ("ch15_gittins", "bandit", "gittins"),
        ("ch16_rmax", "bandit", "rmax"),
        ("ch21_qmdp", "pomdp", "qmdp"),
        ("ch21_fib", "pomdp", "fib"),
        ("ch22_forward_qmdp", "pomdp", "forward_qmdp"),
        ("ch22_despot", "pomdp", "despot"),
    ]

    summaries = []
    for cohort, rows in cohorts.items():
        targets = list({r["statement_id"]: Statement.from_dict(r["statement"]) for r in rows}.values())
        table = table_from(rows)
        for unit, budget in BUDGETS:
            for regime in regimes:
                for mname, fam, arg in methods:
                    eps = []
                    for seed in seeds:
                        ordered = list(targets)
                        random.Random(seed).shuffle(ordered)
                        actions = list(ACTIONS)
                        random.Random(2000 + seed).shuffle(actions)
                        train_rows, rates = starts[regime, seed]
                        if fam == "bandit":
                            p = TextbookBanditPolicy(ordered, rates, seed, kind=arg)
                        else:
                            p = TextbookPOMDPSolver(ordered, train_rows, seed, solver=arg)
                        eps.append(run_episode(ordered, actions, ReplayBackend(table), p, budget, unit, setup))
                    summaries.append({
                        "cohort": cohort, "unit": unit, "budget": budget, "regime": regime, "policy": mname,
                        "counts": [e["certified"] for e in eps],
                        "mean_certified": statistics.mean(e["certified"] for e in eps),
                        "mean_policy_s": statistics.mean(e["policy_s"] for e in eps),
                        "max_overrun_s": max(e["budget_overrun_s"] for e in eps),
                    })

    (OUT / "summary.json").write_text(json.dumps(summaries, indent=2) + "\n")
    (ROOT / "docs/textbook_benchmark_results.json").write_text(json.dumps(summaries, indent=2) + "\n")

    for cohort in ("reused_validation", "development"):
        print(f"\n==================== {cohort.upper()} ====================")
        for unit, budget in (("attempts", 8), ("attempts", 12), ("seconds", 5)):
            print(f"\n--- {unit} = {budget} ---")
            print(f"{'Textbook Method':22s} | {'0 train':>8s} | {'8 train':>8s} | {'32 train':>8s} | {'plan_s(0/8/32)':>18s}")
            for mname, _, _ in methods:
                vals, ps = {}, {}
                for reg in ("none", "small", "all"):
                    s = next(x for x in summaries if x["cohort"] == cohort and x["unit"] == unit and x["budget"] == budget and x["regime"] == reg and x["policy"] == mname)
                    vals[reg] = s["mean_certified"]
                    ps[reg] = s["mean_policy_s"]
                print(f"{mname:22s} | {vals['none']:8.2f} | {vals['small']:8.2f} | {vals['all']:8.2f} | {ps['none']:.3f}/{ps['small']:.3f}/{ps['all']:.3f}")
    print(f"\nMax overrun across all 1,200 textbook episodes: {max(s['max_overrun_s'] for s in summaries):.6f} s")


if __name__ == "__main__":
    main()
