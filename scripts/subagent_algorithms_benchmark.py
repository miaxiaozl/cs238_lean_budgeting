"""Benchmark of 11 zero-leakage algorithms designed by the three specialist subagents:

Track A — Budgeted Bandits & Zuo-Zhu (ICLR 2026):
  1. zz_cost_elim       : Zuo-Zhu (arXiv:2506.12721) Cost-Aware Elimination + Tactic Transfer + Error Entropy
  2. coupled_ucb_bv1    : Coupled Cost-Normalized UCB-BV1 (Ding et al. / BwK)
  3. cost_gittins_voi   : Cost-Normalized Weitzman/Gittins Index with Finite-Horizon VoI Taper
  4. eb_ts_bwk          : Empirical-Bayes Shrinkage + Budgeted Thompson Sampling + Endgame Knapsack Switch

Track B — Hybrid BAMDP & Information-Directed Solvers (Kochenderfer Ch. 6.6, 15, 16.6, 21.1):
  5. bamdp_ids          : Cost-Normalized BAMDP Information-Directed Sampling (Russo & Van Roy)
  6. psrl_qmdp          : Posterior Sampling (Ch. 16.6) + Finite-Budget QMDP Leaf Packing (Ch. 21.1)
  7. gittins_2step_voi  : Brezzi-Lai Gittins + 2-Step Smith/Weitzman Renewal Ratio VoI

Track C — Fixed Cost-Normalized Ch. 21-22 POMDP Solvers (Multi-step Renewal Rate Q/C):
  8. cost_fib_renewal   : Cost-Normalized FIB (Ch. 21.2) with Coupled (alpha, kappa) Renewal Rate
  9. cost_forward_qmdp  : Cost-Aware Belief Forward Search + QMDP Leaf (Ch. 22.2) with Renewal Rate
 10. cost_despot        : Cost-Aware DESPOT (Ch. 22.6) with Multi-Step Expected Cost Normalization
 11. cost_perseus       : Cost-Aware Perseus / Randomized PBVI (Ch. 21.4) over Reachable Beliefs

Evaluated on the exact paired learning_comparison protocol (zero leakage, zero overruns).
"""
import json
import math
import random
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from learning_comparison import BUDGETS, select_training
from low_data_exploration import CoupledTacticTruthPolicy
from planner_revision import ACTIONS, read_rows, table_from
from lean_budgeting.allocation import ReplayBackend, run_episode, target_group
from lean_budgeting.schema import Statement

OUT = ROOT / "results/subagent_algorithms"


def binary_entropy(p):
    p = min(max(p, 1e-12), 1.0 - 1e-12)
    return -(p * math.log(p) + (1.0 - p) * math.log(1.0 - p))


def kl_bern(p, q):
    p = min(max(p, 1e-12), 1.0 - 1e-12)
    q = min(max(q, 1e-12), 1.0 - 1e-12)
    return p * math.log(p / q) + (1.0 - p) * math.log((1.0 - p) / (1.0 - q))


def brezzi_lai_psi(s):
    if s <= 0.2:
        return math.sqrt(0.5 * max(s, 1e-12))
    if s <= 1.0:
        return 0.49 - 0.11 / math.sqrt(s)
    if s <= 5.0:
        return 0.63 - 0.26 / math.sqrt(s)
    if s <= 15.0:
        return 0.77 - 0.58 / math.sqrt(s)
    inner = max(2.0 * math.log(s) - math.log(math.log(s)) - math.log(16.0 * math.pi), 1e-12)
    return math.sqrt(inner)


class BudgetedBanditV2(CoupledTacticTruthPolicy):
    def __init__(self, statements, training_rows=(), seed=0, variant="zz_cost_elim"):
        super().__init__(statements, training_rows, seed)
        self.variant = variant
        self.rng = random.Random(seed + 1337)
        self.remaining = float("inf")
        self.step = 0
        self.err_counts = defaultdict(Counter)
        self.cost_sq = defaultdict(lambda: [0.0025, 1])
        self.eb_prior_m = 2.0

        if training_rows:
            by_arm = defaultdict(lambda: [0, 0])
            for r in training_rows:
                st = Statement.from_dict(r["statement"])
                g = target_group(st)
                key = (g, r["settings"]["tactic"], r["direction"])
                if r["verification"]["status"] == "certified":
                    by_arm[key][0] += 1
                else:
                    by_arm[key][1] += 1
            tot_s = sum(v[0] for v in by_arm.values())
            tot_n = sum(v[0] + v[1] for v in by_arm.values())
            if tot_n > 0:
                mu = tot_s / tot_n
                rates = [v[0] / (v[0] + v[1]) for v in by_arm.values() if v[0] + v[1] > 0]
                v_emp = statistics.pvariance(rates) if len(rates) > 1 else 0.05
                v_bin = statistics.mean((mu * (1.0 - mu)) / (v[0] + v[1]) for v in by_arm.values() if v[0] + v[1] > 0)
                m_eb = (mu * (1.0 - mu)) / max(v_emp - v_bin, 1e-3) - 1.0
                self.eb_prior_m = min(max(m_eb, 2.0), 12.0)

        for r in training_rows:
            st = Statement.from_dict(r["statement"])
            g = target_group(st)
            c = max(float(r["verification"]["proof_s"]), 1e-4)
            rec = self.cost_sq[(g, r["settings"]["tactic"], r["direction"])]
            rec[0] += c * c
            rec[1] += 1

        self.stmt_tri = {s.id: [0.46, 0.46, 0.08] for s in statements}

    def set_budget(self, remaining, unit):
        self.remaining, self.unit = remaining, unit

    def _cost(self, g, t, d):
        if self.unit == "attempts":
            return 1.0
        c_sum, c_n = self.costs[(g, t, d)]
        return max(c_sum / c_n, 0.02)

    def _cost_std(self, g, t, d):
        c_sum, c_n = self.costs[(g, t, d)]
        mean_c = c_sum / c_n
        c2_sum, c2_n = self.cost_sq[(g, t, d)]
        var = max(c2_sum / c2_n - mean_c * mean_c, 1e-5)
        return math.sqrt(var)

    def _ab_tactic(self, g, t):
        p_glob = (0.5 + self.glob_t_s[t]) / (2.0 + self.glob_t_s[t] + self.glob_t_f[t])
        m = self.eb_prior_m if self.variant == "eb_ts_bwk" else 2.0
        a = max(m * p_glob + self.tactic_s[(g, t)], 0.1)
        b = max(m * (1.0 - p_glob) + self.tactic_f[(g, t)], 0.1)
        return a, b

    def _dir_belief(self, sid, direction):
        st = self.statements[sid]
        pt = self._p_true(st)
        tri = self.stmt_tri[sid]
        p_d = tri[0] if direction == "prove" else tri[1]
        p_g = pt if direction == "prove" else (1.0 - pt)
        return 0.5 * p_d + 0.5 * p_g

    def observe(self, action, observation):
        st = self.statements[action.statement_id]
        g = target_group(st)
        if observation.status != "certified":
            p_t = min(max(self._p_tactic(g, action.tactic), 0.05), 0.90)
            tri = self.stmt_tri[action.statement_id]
            idx = 0 if action.direction == "prove" else 1
            tri[idx] *= (1.0 - p_t)
            tot = sum(tri)
            if tot > 1e-12:
                self.stmt_tri[action.statement_id] = [x / tot for x in tri]
            cat = getattr(observation, "error_category", None) or getattr(observation, "category", None) or observation.status
            self.err_counts[action.statement_id][str(cat)] += 1

        c = max(float(observation.cost_s), 1e-4)
        rec = self.cost_sq[(g, action.tactic, action.direction)]
        rec[0] += c * c
        rec[1] += 1

        super().observe(action, observation)
        self.step += 1

    def choose(self, available, history):
        tried_by_stmt = Counter(a.statement_id for a, _ in history)
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available

        if self.variant == "zz_cost_elim":
            n_max = 2 if self.unit == "attempts" else 5
            elig = [a for a in feas if tried_by_stmt[a.statement_id] < n_max] or feas
            lam_p, lam_x, beta_h = 0.35, 0.50, 0.20

            def shannon_h(sid):
                cnts = self.err_counts[sid]
                tot = sum(cnts.values())
                if tot <= 1:
                    return 0.0
                return -sum((c / tot) * math.log(c / tot) for c in cnts.values() if c > 0)

            def score(a):
                st = self.statements[a.statement_id]
                g = target_group(st)
                alpha, beta = self._ab_tactic(g, a.tactic)
                n_a = alpha + beta
                p_hat = alpha / n_a
                c = self._cost(g, a.tactic, a.direction)
                t_ucb = (p_hat + lam_p / math.sqrt(n_a + 1.0)) / c
                n_i = tried_by_stmt[a.statement_id]
                s_bonus = 1.0 + beta_h * shannon_h(a.statement_id) + lam_x / math.sqrt(n_i + 1.0)
                b_d = self._dir_belief(a.statement_id, a.direction)
                return (b_d * t_ucb * s_bonus, -n_i, -self.order[a.statement_id])

            return max(elig, key=score)

        if self.variant == "coupled_ucb_bv1":
            log_t = math.log(self.step + 2.0)
            beta_p = 0.35
            beta_c = 0.0 if self.unit == "attempts" else 0.15

            def score(a):
                st = self.statements[a.statement_id]
                g = target_group(st)
                alpha, beta = self._ab_tactic(g, a.tactic)
                n_a = alpha + beta
                rad = math.sqrt(log_t / (n_a + 1.0))
                ucb_p = min(1.0, (alpha / n_a) + beta_p * rad)
                c = self._cost(g, a.tactic, a.direction)
                lcb_c = 1.0 if self.unit == "attempts" else max(0.02, c - beta_c * rad)
                b_d = self._dir_belief(a.statement_id, a.direction)
                return (b_d * ucb_p / lcb_c, -tried_by_stmt[a.statement_id], -self.order[a.statement_id])

            return max(feas, key=score)

        if self.variant == "cost_gittins_voi":
            rem_targets = Counter()
            for a in feas:
                g = target_group(self.statements[a.statement_id])
                rem_targets[(g, a.tactic)] += 1
            eta = 0.40

            def score(a):
                st = self.statements[a.statement_id]
                g = target_group(st)
                alpha, beta = self._ab_tactic(g, a.tactic)
                tot = alpha + beta
                mean_p = alpha / tot
                std_p = math.sqrt((alpha * beta) / (tot * tot * (tot + 1.0)))
                c = self._cost(g, a.tactic, a.direction)
                h_eff = min(max(0.0, rem_targets[(g, a.tactic)] - 1.0), max(0.0, self.remaining / c - 1.0))
                voi = eta * std_p * math.sqrt(h_eff)
                q_ia = self._dir_belief(a.statement_id, a.direction) * mean_p
                return ((q_ia + voi) / c, -tried_by_stmt[a.statement_id], -self.order[a.statement_id])

            return max(feas, key=score)

        if self.variant == "eb_ts_bwk":
            tactic_draw = {}
            for a in feas:
                g = target_group(self.statements[a.statement_id])
                key = (g, a.tactic, a.direction)
                if key not in tactic_draw:
                    alpha, beta = self._ab_tactic(g, a.tactic)
                    p_tilde = self.rng.betavariate(alpha, beta)
                    c = self._cost(g, a.tactic, a.direction)
                    if self.unit == "attempts" or self.remaining <= 2.0 * c:
                        tactic_draw[key] = p_tilde
                    else:
                        c_n = self.costs[key][1]
                        se_c = self._cost_std(g, a.tactic, a.direction) / math.sqrt(c_n + 1.0)
                        c_tilde = max(0.02, c + self.rng.gauss(0.0, 1.0) * se_c)
                        tactic_draw[key] = p_tilde / c_tilde

            def score(a):
                g = target_group(self.statements[a.statement_id])
                val = tactic_draw[(g, a.tactic, a.direction)]
                b_d = self._dir_belief(a.statement_id, a.direction)
                return (b_d * val, -tried_by_stmt[a.statement_id], -self.order[a.statement_id])

            return max(feas, key=score)

        raise ValueError(self.variant)


class HybridBAMDPSolver(CoupledTacticTruthPolicy):
    def __init__(self, statements, training_rows=(), seed=0, variant="psrl_qmdp"):
        super().__init__(statements, training_rows, seed)
        self.variant = variant
        self.rng = random.Random(seed + 4242)
        self.remaining = float("inf")
        self.psrl_theta = {}

    def set_budget(self, remaining, unit):
        self.remaining, self.unit = remaining, unit

    def _cost(self, g, t, d):
        if self.unit == "attempts":
            return 1.0
        c_sum, c_n = self.costs[(g, t, d)]
        return max(c_sum / c_n, 0.02)

    def _ab(self, g, t):
        p_glob = (0.5 + self.glob_t_s[t]) / (2.0 + self.glob_t_s[t] + self.glob_t_f[t])
        a = max(2.0 * p_glob + self.tactic_s[(g, t)], 0.1)
        b = max(2.0 * (1.0 - p_glob) + self.tactic_f[(g, t)], 0.1)
        return a, b

    def _post_truth_fail(self, pt, p_tac, direction):
        p_fail_v = 1.0 - min(max(p_tac, 0.05), 0.90)
        if direction == "prove":
            denom = max(pt * p_fail_v + (1.0 - pt), 1e-12)
            pt_next = (pt * p_fail_v) / denom
            resp = pt_next
        else:
            denom = max(pt + (1.0 - pt) * p_fail_v, 1e-12)
            pt_next = pt / denom
            resp = 1.0 - pt_next
        return pt_next, resp

    def observe(self, action, observation):
        super().observe(action, observation)
        self.psrl_theta.clear()

    def _choose_bamdp_ids(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available
        by_sig = {}
        tried = Counter(a.statement_id for a, _ in history)
        for a in feas:
            st = self.statements[a.statement_id]
            g = target_group(st)
            pt = self._p_true(st)
            q_a = pt if a.direction == "prove" else (1.0 - pt)
            sig = (g, a.tactic, a.direction)
            rank = (q_a, -tried[a.statement_id], -self.order[a.statement_id])
            if sig not in by_sig or rank > by_sig[sig][0]:
                by_sig[sig] = (rank, a)
        cands = [v[1] for v in by_sig.values()]

        K = 24
        gt_keys = sorted({(target_group(self.statements[a.statement_id]), a.tactic) for a in cands})
        samples = [{gt: self.rng.betavariate(*self._ab(*gt)) for gt in gt_keys} for _ in range(K)]

        best_idx, rho_stars = [], []
        for th in samples:
            best_j, best_r = 0, -1.0
            for j, a in enumerate(cands):
                st = self.statements[a.statement_id]
                g = target_group(st)
                pt = self._p_true(st)
                q_a = pt if a.direction == "prove" else (1.0 - pt)
                r = (q_a * th[(g, a.tactic)]) / self._cost(g, a.tactic, a.direction)
                if r > best_r:
                    best_r, best_j = r, j
            best_idx.append(best_j)
            rho_stars.append(best_r)
        rho_star_mean = sum(rho_stars) / K

        best_a, best_ratio = cands[0], float("inf")
        eta_z, eps = 0.5, 1e-9
        for a in cands:
            st = self.statements[a.statement_id]
            g = target_group(st)
            pt = self._p_true(st)
            q_a = pt if a.direction == "prove" else (1.0 - pt)
            al, be = self._ab(g, a.tactic)
            mu_a = al / (al + be)
            c_a = self._cost(g, a.tactic, a.direction)
            p_bar = q_a * mu_a
            delta = max(0.0, rho_star_mean - p_bar / c_a)

            g_theta = 0.0
            groups_k = defaultdict(list)
            for k, bj in enumerate(best_idx):
                groups_k[bj].append(k)
            for ks in groups_k.values():
                w_star = len(ks) / K
                p_cond = q_a * (sum(samples[k][(g, a.tactic)] for k in ks) / len(ks))
                g_theta += w_star * kl_bern(p_cond, p_bar)

            pt_fail, _ = self._post_truth_fail(pt, mu_a, a.direction)
            g_z = max(0.0, binary_entropy(pt) - (1.0 - p_bar) * binary_entropy(pt_fail))
            lam = max(0.0, 1.0 - c_a / max(self.remaining, 1e-9))
            info_rate = lam * (g_theta + eta_z * g_z) / c_a
            ratio = (delta * delta) / (info_rate + eps)
            if ratio < best_ratio:
                best_ratio, best_a = ratio, a
        return best_a

    def _choose_psrl_qmdp(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available

        if not self.psrl_theta:
            for a in feas:
                gt = (target_group(self.statements[a.statement_id]), a.tactic)
                if gt not in self.psrl_theta:
                    self.psrl_theta[gt] = self.rng.betavariate(*self._ab(*gt))

        by_stmt = defaultdict(list)
        for a in feas:
            by_stmt[a.statement_id].append(a)
        tried = Counter(a.statement_id for a, _ in history)

        def pack_v_mdp(acts_dir, rem_b, exclude_a):
            if rem_b <= 1e-9:
                return 0.0
            scored = []
            for a2 in acts_dir:
                if a2 == exclude_a:
                    continue
                g2 = target_group(self.statements[a2.statement_id])
                c2 = self._cost(g2, a2.tactic, a2.direction)
                if c2 <= rem_b + 1e-9:
                    th2 = min(max(self.psrl_theta[(g2, a2.tactic)], 1e-6), 1.0 - 1e-6)
                    scored.append((-math.log(1.0 - th2) / c2, c2, th2))
            scored.sort(reverse=True)
            fail_p, r = 1.0, rem_b
            for _, c2, th2 in scored:
                if c2 <= r + 1e-9:
                    fail_p *= (1.0 - th2)
                    r -= c2
            return 1.0 - fail_p

        best_a, best_key = feas[0], (-1.0, 0, 0)
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt = self._p_true(st)
            provers = [x for x in acts if x.direction == "prove"]
            disprovers = [x for x in acts if x.direction == "disprove"]
            for a in acts:
                th = self.psrl_theta[(g, a.tactic)]
                c_a = self._cost(g, a.tactic, a.direction)
                q_a = pt if a.direction == "prove" else (1.0 - pt)
                p_solve = q_a * th
                pt_fail, _ = self._post_truth_fail(pt, th, a.direction)
                rem = max(0.0, self.remaining - c_a)
                loc_rem = min(rem, 2.0 if self.unit == "attempts" else min(rem, 0.8))
                v1 = pack_v_mdp(provers, loc_rem, a)
                v0 = pack_v_mdp(disprovers, loc_rem, a)
                exp_rew = p_solve + (1.0 - p_solve) * (pt_fail * v1 + (1.0 - pt_fail) * v0)
                exp_cost = c_a + (1.0 - p_solve) * min(loc_rem, c_a)
                key = (exp_rew / max(exp_cost, 1e-6), -tried[sid], -self.order[sid])
                if key > best_key:
                    best_key, best_a = key, a
        return best_a

    def _choose_gittins_2step_voi(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available
        tried = Counter(a.statement_id for a, _ in history)

        def g_index(al, be, c_a, rem_b):
            n = al + be
            mu = al / n
            sd = math.sqrt((al * be) / (n * n * (n + 1.0)))
            gamma = min(max(1.0 - c_a / (rem_b + c_a), 0.05), 0.995)
            s = 1.0 / max(n * math.log(1.0 / gamma), 1e-9)
            return mu, min(max(mu + 0.5 * sd * brezzi_lai_psi(s), 0.0), 1.0)

        by_stmt = defaultdict(list)
        for a in feas:
            by_stmt[a.statement_id].append(a)

        best_a, best_key = feas[0], (-1.0, 0, 0)
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt = self._p_true(st)
            for a in acts:
                al, be = self._ab(g, a.tactic)
                c1 = self._cost(g, a.tactic, a.direction)
                mu1, g1 = g_index(al, be, c1, self.remaining)
                q1 = pt if a.direction == "prove" else (1.0 - pt)
                p1_opt, p1_mean = q1 * g1, q1 * mu1
                score_a = p1_opt / c1
                rem = self.remaining - c1
                if rem > 1e-6:
                    pt_fail, resp = self._post_truth_fail(pt, mu1, a.direction)
                    for a2 in acts:
                        if a2 == a:
                            continue
                        c2 = self._cost(g, a2.tactic, a2.direction)
                        if c2 > rem + 1e-9:
                            continue
                        al2, be2 = self._ab(g, a2.tactic)
                        if a2.tactic == a.tactic:
                            be2 += resp
                        _, g2 = g_index(al2, be2, c2, rem)
                        q2 = pt_fail if a2.direction == "prove" else (1.0 - pt_fail)
                        exp_rew = p1_opt + (1.0 - p1_mean) * (q2 * g2)
                        exp_cost = c1 + (1.0 - p1_mean) * c2
                        score_a = max(score_a, exp_rew / exp_cost)
                key = (score_a, -tried[sid], -self.order[sid])
                if key > best_key:
                    best_key, best_a = key, a
        return best_a

    def choose(self, available, history):
        if self.variant == "bamdp_ids":
            return self._choose_bamdp_ids(available, history)
        if self.variant == "psrl_qmdp":
            return self._choose_psrl_qmdp(available, history)
        if self.variant == "gittins_2step_voi":
            return self._choose_gittins_2step_voi(available, history)
        raise ValueError(self.variant)


class CostAwarePOMDPSolver(CoupledTacticTruthPolicy):
    def __init__(self, statements, training_rows=(), seed=0, solver="cost_fib_renewal"):
        super().__init__(statements, training_rows, seed)
        self.solver = solver
        self.rng = random.Random(seed + 7777)
        self.remaining = float("inf")

    def set_budget(self, remaining, unit):
        self.remaining, self.unit = remaining, unit

    def _cost(self, g, t, d):
        if self.unit == "attempts":
            return 1.0
        c_sum, c_n = self.costs[(g, t, d)]
        return max(c_sum / c_n, 0.02)

    def _choose_cost_fib_renewal(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available
        tried = Counter(a.statement_id for a, _ in history)
        by_stmt = defaultdict(list)
        for a in feas:
            by_stmt[a.statement_id].append(a)

        best_a, best_key = feas[0], (-1.0, 0, 0)
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt = self._p_true(st)
            alphas, kappas = {}, {}
            for a in acts:
                p_t = self._p_tactic(g, a.tactic)
                c_a = self._cost(g, a.tactic, a.direction)
                alphas[a] = (p_t if a.direction == "prove" else 0.0, p_t if a.direction == "disprove" else 0.0)
                kappas[a] = (c_a, c_a)

            mean_c = sum(self._cost(g, a.tactic, a.direction) for a in acts) / max(len(acts), 1)
            lam = -math.log(0.92) / max(mean_c, 1e-4)
            for _ in range(2):
                new_a, new_k = {}, {}
                for a in acts:
                    p_t = self._p_tactic(g, a.tactic)
                    c_a = self._cost(g, a.tactic, a.direction)
                    gam = math.exp(-lam * c_a)
                    rt = p_t if a.direction == "prove" else 0.0
                    rf = p_t if a.direction == "disprove" else 0.0
                    oft = (1.0 - p_t) if a.direction == "prove" else 1.0
                    off = 1.0 if a.direction == "prove" else (1.0 - p_t)
                    rem = [a2 for a2 in acts if a2 != a]
                    if not rem:
                        new_a[a], new_k[a] = (rt, rf), (c_a, c_a)
                    else:
                        bt = max(rem, key=lambda a2: alphas[a2][0] / max(kappas[a2][0], 1e-6))
                        bf = max(rem, key=lambda a2: alphas[a2][1] / max(kappas[a2][1], 1e-6))
                        at_next = max(0.0, oft * alphas[bt][0])
                        kt_next = (oft * kappas[bt][0]) if at_next > 0 else 0.0
                        af_next = max(0.0, off * alphas[bf][1])
                        kf_next = (off * kappas[bf][1]) if af_next > 0 else 0.0
                        new_a[a] = (rt + gam * at_next, rf + gam * af_next)
                        new_k[a] = (c_a + gam * kt_next, c_a + gam * kf_next)
                alphas, kappas = new_a, new_k

            for a in acts:
                exp_r = pt * alphas[a][0] + (1.0 - pt) * alphas[a][1]
                exp_c = pt * kappas[a][0] + (1.0 - pt) * kappas[a][1]
                key = (exp_r / max(exp_c, 1e-6), -tried[sid], -self.order[sid])
                if key > best_key:
                    best_key, best_a = key, a
        return best_a

    def _top_diverse_candidates(self, feas, k=6):
        ranked = sorted(
            feas,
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

    def _choose_cost_forward_qmdp(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available
        if len(feas) <= 1 or (self.unit == "attempts" and self.remaining <= 1):
            return super().choose(feas, history)

        cands = self._top_diverse_candidates(feas, k=6)
        group_stmts = defaultdict(set)
        for a in feas:
            group_stmts[target_group(self.statements[a.statement_id])].add(a.statement_id)

        best_a, best_rate = cands[0], -1.0
        for a1 in cands:
            s1 = self.statements[a1.statement_id]
            g1 = target_group(s1)
            pt1 = self._p_true(s1)
            p_dir1 = pt1 if a1.direction == "prove" else (1.0 - pt1)
            p_tac1 = self._p_tactic(g1, a1.tactic)
            p_cert1 = p_dir1 * p_tac1
            c1 = self._cost(g1, a1.tactic, a1.direction)
            rem = self.remaining - c1
            best_a1_rate = p_cert1 / c1
            if rem <= 1e-6:
                if best_a1_rate > best_rate:
                    best_rate, best_a = best_a1_rate, a1
                continue

            n_tac = 2.0 + self.tactic_s[(g1, a1.tactic)] + self.tactic_f[(g1, a1.tactic)]
            n_tr = 1.0 + self.group_true[g1] + self.group_false[g1]
            p_tac_win = (n_tac * p_tac1 + 1.0) / (n_tac + 1.0)
            p_dir_win = (n_tr * p_dir1 + 1.0) / (n_tr + 1.0)
            peers = len(group_stmts[g1]) - 1
            win_r2, win_c2 = (p_dir_win * p_tac_win, c1) if (peers > 0 and c1 <= rem + 1e-9) else (0.0, 0.0)
            best_win_ratio = (win_r2 / win_c2) if win_c2 > 0 else -1.0
            for a2 in cands:
                if a2.statement_id != a1.statement_id:
                    s2 = self.statements[a2.statement_id]
                    g2 = target_group(s2)
                    c2 = self._cost(g2, a2.tactic, a2.direction)
                    if c2 <= rem + 1e-9:
                        pt2 = self._p_true(s2)
                        p2 = (pt2 if a2.direction == "prove" else 1.0 - pt2) * self._p_tactic(g2, a2.tactic)
                        if p2 / c2 > best_win_ratio:
                            best_win_ratio, win_r2, win_c2 = p2 / c2, p2, c2

            p_fail_v = 1.0 - min(max(p_tac1, 0.1), 0.85)
            denom = p_dir1 * p_fail_v + (1.0 - p_dir1)
            p_opp_post = (1.0 - p_dir1) / max(denom, 1e-6)
            opp_dir = "disprove" if a1.direction == "prove" else "prove"
            fail_r2, fail_c2, best_fail_ratio = 0.0, 0.0, -1.0
            for a2 in feas:
                if a2 == a1:
                    continue
                s2 = self.statements[a2.statement_id]
                g2 = target_group(s2)
                c2 = self._cost(g2, a2.tactic, a2.direction)
                if c2 > rem + 1e-9:
                    continue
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
                if p2 / c2 > best_fail_ratio:
                    best_fail_ratio, fail_r2, fail_c2 = p2 / c2, p2, c2

            exp_r = p_cert1 + p_cert1 * win_r2 + (1.0 - p_cert1) * fail_r2
            exp_c = c1 + p_cert1 * win_c2 + (1.0 - p_cert1) * fail_c2
            rate_2step = max(best_a1_rate, exp_r / max(exp_c, 1e-6))
            if rate_2step > best_rate:
                best_rate, best_a = rate_2step, a1
        return best_a

    def _choose_cost_despot(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available
        if len(feas) <= 1 or (self.unit == "attempts" and self.remaining <= 1):
            return super().choose(feas, history)

        cands = self._top_diverse_candidates(feas, k=6)
        m = 20
        stmt_ids = sorted({a.statement_id for a in feas})
        groups = sorted({target_group(self.statements[sid]) for sid in stmt_ids})
        tactics = sorted({a.tactic for a in feas})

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
            scenarios.append((z, theta, (self.rng.random(), self.rng.random())))

        def eval_despot(a1):
            g1 = target_group(self.statements[a1.statement_id])
            c1 = self._cost(g1, a1.tactic, a1.direction)
            rem = self.remaining - c1
            cert_sc, fail_sc = [], []
            for sc in scenarios:
                z, theta, phi = sc
                valid = (z[a1.statement_id] == (a1.direction == "prove"))
                p_ok = theta[(g1, a1.tactic)] if valid else 0.0
                (cert_sc if phi[0] < p_ok else fail_sc).append(sc)

            r1 = len(cert_sc) / m
            if rem <= 1e-6:
                return r1 / c1

            def best_step2_rc(sub_sc, exclude_stmt):
                if not sub_sc:
                    return 0.0, 0.0
                best_ratio, best_r, best_c = -1.0, 0.0, 0.0
                for a2 in cands:
                    if (exclude_stmt and a2.statement_id == a1.statement_id) or (not exclude_stmt and a2 == a1):
                        continue
                    g2 = target_group(self.statements[a2.statement_id])
                    c2 = self._cost(g2, a2.tactic, a2.direction)
                    if c2 > rem + 1e-9:
                        continue
                    hits = sum(
                        1 for (z, theta, phi) in sub_sc
                        if (z[a2.statement_id] == (a2.direction == "prove")) and (phi[1] < theta[(g2, a2.tactic)])
                    )
                    r2 = hits / len(sub_sc)
                    if r2 / c2 > best_ratio:
                        best_ratio, best_r, best_c = r2 / c2, r2, c2
                return best_r, best_c

            r2_c, c2_c = best_step2_rc(cert_sc, True)
            r2_f, c2_f = best_step2_rc(fail_sc, False)
            exp_r = r1 + (len(cert_sc) / m) * r2_c + (len(fail_sc) / m) * r2_f
            exp_c = c1 + (len(cert_sc) / m) * c2_c + (len(fail_sc) / m) * c2_f
            return max(r1 / c1, exp_r / max(exp_c, 1e-6))

        return max(cands, key=eval_despot)

    def _choose_cost_perseus(self, available, history):
        feas = [
            a for a in available
            if self.unit == "attempts" or self._cost(target_group(self.statements[a.statement_id]), a.tactic, a.direction) <= self.remaining + 1e-9
        ] or available
        tried = Counter(a.statement_id for a, _ in history)
        by_stmt = defaultdict(list)
        for a in feas:
            by_stmt[a.statement_id].append(a)

        stmt_rates = []
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt = self._p_true(st)
            best_r, best_c = 0.0, 1.0
            for a in acts:
                p = (pt if a.direction == "prove" else 1.0 - pt) * self._p_tactic(g, a.tactic)
                c = self._cost(g, a.tactic, a.direction)
                if p / c > best_r:
                    best_r, best_c = p / c, c
            stmt_rates.append((best_r, best_c))
        stmt_rates.sort(reverse=True)
        cum_c, mu = 0.0, 0.0
        for r, c in stmt_rates:
            cum_c += c
            if cum_c >= self.remaining:
                mu = 0.6 * r
                break

        best_a, best_key = feas[0], (-1e9, 0, 0)
        for sid, acts in by_stmt.items():
            st = self.statements[sid]
            g = target_group(st)
            pt0 = self._p_true(st)
            belief_pts = [pt0]
            for a in acts:
                p_t = min(max(self._p_tactic(g, a.tactic), 0.05), 0.90)
                if a.direction == "prove":
                    d = max(pt0 * (1.0 - p_t) + (1.0 - pt0), 1e-9)
                    belief_pts.append((pt0 * (1.0 - p_t)) / d)
                else:
                    d = max(pt0 + (1.0 - pt0) * (1.0 - p_t), 1e-9)
                    belief_pts.append(pt0 / d)

            gamma_set = [(0.0, 0.0)]
            for a in acts:
                p_t = self._p_tactic(g, a.tactic)
                c_a = self._cost(g, a.tactic, a.direction)
                gamma_set.append(((p_t if a.direction == "prove" else 0.0) - mu * c_a,
                                  (p_t if a.direction == "disprove" else 0.0) - mu * c_a))

            for _ in range(3):
                v_curr = [max(b * al[0] + (1.0 - b) * al[1] for al in gamma_set) for b in belief_pts]
                unimp = list(range(len(belief_pts)))
                new_gamma = [(0.0, 0.0)]
                while unimp:
                    idx = unimp.pop(0)
                    b = belief_pts[idx]
                    best_vec, best_val = (0.0, 0.0), 0.0
                    for a in acts:
                        p_t = self._p_tactic(g, a.tactic)
                        c_a = self._cost(g, a.tactic, a.direction)
                        oft = (1.0 - p_t) if a.direction == "prove" else 1.0
                        off = 1.0 if a.direction == "prove" else (1.0 - p_t)
                        best_next = max(gamma_set, key=lambda al: b * oft * al[0] + (1.0 - b) * off * al[1])
                        rt = (p_t if a.direction == "prove" else 0.0) - mu * c_a + 0.9 * oft * best_next[0]
                        rf = (p_t if a.direction == "disprove" else 0.0) - mu * c_a + 0.9 * off * best_next[1]
                        val = b * rt + (1.0 - b) * rf
                        if val > best_val:
                            best_val, best_vec = val, (rt, rf)
                    if best_val < v_curr[idx] - 1e-9:
                        best_vec = max(gamma_set, key=lambda al: b * al[0] + (1.0 - b) * al[1])
                    new_gamma.append(best_vec)
                    unimp = [j for j in unimp if (belief_pts[j] * best_vec[0] + (1.0 - belief_pts[j]) * best_vec[1]) < v_curr[j] - 1e-9]
                gamma_set = new_gamma

            for a in acts:
                p_t = self._p_tactic(g, a.tactic)
                c_a = self._cost(g, a.tactic, a.direction)
                oft = (1.0 - p_t) if a.direction == "prove" else 1.0
                off = 1.0 if a.direction == "prove" else (1.0 - p_t)
                next_v = max(pt0 * oft * al[0] + (1.0 - pt0) * off * al[1] for al in gamma_set)
                r_now = (pt0 if a.direction == "prove" else 1.0 - pt0) * p_t
                key = (r_now - mu * c_a + 0.9 * next_v, r_now / c_a, -tried[sid], -self.order[sid])
                if key > best_key:
                    best_key, best_a = key, a
        return best_a

    def choose(self, available, history):
        if self.solver == "cost_fib_renewal":
            return self._choose_cost_fib_renewal(available, history)
        if self.solver == "cost_forward_qmdp":
            return self._choose_cost_forward_qmdp(available, history)
        if self.solver == "cost_despot":
            return self._choose_cost_despot(available, history)
        if self.solver == "cost_perseus":
            return self._choose_cost_perseus(available, history)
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
    starts = {(reg, s): select_training(training, cnt, s) for reg, cnt in regimes.items() for s in seeds}

    methods = [
        ("zz_cost_elim", "bandit", "zz_cost_elim"),
        ("coupled_ucb_bv1", "bandit", "coupled_ucb_bv1"),
        ("cost_gittins_voi", "bandit", "cost_gittins_voi"),
        ("eb_ts_bwk", "bandit", "eb_ts_bwk"),
        ("bamdp_ids", "hybrid", "bamdp_ids"),
        ("psrl_qmdp", "hybrid", "psrl_qmdp"),
        ("gittins_2step_voi", "hybrid", "gittins_2step_voi"),
        ("cost_fib_renewal", "pomdp", "cost_fib_renewal"),
        ("cost_forward_qmdp", "pomdp", "cost_forward_qmdp"),
        ("cost_despot", "pomdp", "cost_despot"),
        ("cost_perseus", "pomdp", "cost_perseus"),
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
                        train_rows = starts[regime, seed]
                        if fam == "bandit":
                            p = BudgetedBanditV2(ordered, train_rows, seed, variant=arg)
                        elif fam == "hybrid":
                            p = HybridBAMDPSolver(ordered, train_rows, seed, variant=arg)
                        else:
                            p = CostAwarePOMDPSolver(ordered, train_rows, seed, solver=arg)
                        eps.append(run_episode(ordered, actions, ReplayBackend(table), p, budget, unit, setup))
                    summaries.append({
                        "cohort": cohort, "unit": unit, "budget": budget, "regime": regime, "policy": mname,
                        "counts": [e["certified"] for e in eps],
                        "mean_certified": statistics.mean(e["certified"] for e in eps),
                        "mean_policy_s": statistics.mean(e["policy_s"] for e in eps),
                        "max_overrun_s": max(e["budget_overrun_s"] for e in eps),
                    })

    (OUT / "summary.json").write_text(json.dumps(summaries, indent=2) + "\n")
    (ROOT / "docs/subagent_algorithms_results.json").write_text(json.dumps(summaries, indent=2) + "\n")

    for cohort in ("reused_validation", "development"):
        print(f"\n==================== {cohort.upper()} ====================")
        for unit, budget in (("attempts", 8), ("attempts", 12), ("seconds", 5)):
            print(f"\n--- {unit} = {budget} ---")
            print(f"{'Subagent Method':20s} | {'0 train':>8s} | {'8 train':>8s} | {'32 train':>8s} | {'plan_s(0/8/32)':>18s}")
            for mname, _, _ in methods:
                vals, ps = {}, {}
                for reg in ("none", "small", "all"):
                    s = next(x for x in summaries if x["cohort"] == cohort and x["unit"] == unit and x["budget"] == budget and x["regime"] == reg and x["policy"] == mname)
                    vals[reg] = s["mean_certified"]
                    ps[reg] = s["mean_policy_s"]
                print(f"{mname:20s} | {vals['none']:8.2f} | {vals['small']:8.2f} | {vals['all']:8.2f} | {ps['none']:.3f}/{ps['small']:.3f}/{ps['all']:.3f}")
    print(f"\nMax overrun across all {len(summaries) * 5} episodes: {max(s['max_overrun_s'] for s in summaries):.6f} s")


if __name__ == "__main__":
    main()
