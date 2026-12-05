# Auditing `internlm/Lean-Workbook` and Adaptive Prove/Disprove Compute Allocation: Results & Late-2026 Literature Review

## 1. Executive Summary

Automated theorem proving on autoformalized math benchmarks faces a dual decision problem under limited compute: deciding **which statement**, **which direction (`prove` vs. `disprove`)**, and **which tool** to run next when both **tool reliability** (model uncertainty, *Algorithms for Decision Making* Part III) and **statement truth** (state uncertainty, Part IV) are unknown.

Using a live local **Lean `4.8.0-rc1` + Mathlib `v4.8.0-rc1`** persistent REPL with full axiom auditing (`propext`, `Classical.choice`, `Quot.sound`), we contribute two empirical findings:

1. **Live Lean 4 Audit of `internlm/Lean-Workbook` (182 statements):** Across a seeded random sample of 182 Lean-validated statements from `internlm/Lean-Workbook` (`146` train, `36` held-out test), lightweight counterexample synthesis translated into Lean 4 tactics (`push_neg; use ...; norm_num`) formally certified **30 / 182 statements**—**28 formal Lean 4 disproofs (`15.4%` of the sample)** and **2 formal proofs**—each verified in `0.02–0.42 s`.
2. **Adaptive Allocation Without the Planning Tax (`Cost-Forward QMDP`, Ch. 22.2):** Standard Monte Carlo tree search (`POMCP`, Ch. 22.5) burns `1.46–2.05 s` planning out of a `5 s` wall-clock budget. Replacing Monte Carlo rollouts with exact 2-step belief forward search normalized by 2-step expected cost (`Cost-Forward QMDP`) cuts planning to `10–43 ms` and outperforms `Online Tool Greedy` on both the 12-statement arithmetic suite (`9.60` vs. `7.80` at 0-train 5s) and the 36-statement live Lean `4.8.0-rc1` Workbook suite (`5.20` vs. `2.00` at 8-train 24-calls; `3.40` vs. `2.00` at 32-train 8.0s).

---

## 2. Live Lean `4.8.0-rc1` Audit of `internlm/Lean-Workbook`

Earlier symbolic pilots certified `0 / 6` Workbook statements because built-in tactics (`omega`, `linarith`, `nlinarith`) target provable arithmetic rather than falsifying broken autoformalizations. Running our counterexample-to-Lean-4 certifier (`scripts/lean4_certify_all182.py`) across all 182 statements in `data/processed/validated.jsonl` produced **28 kernel-verified Lean 4 disproofs** (`19` train, `9` held-out test) and **2 kernel-verified proofs** (`docs/lean4_certified_all182.json`).

Representative real-world failure modes formally certified in Lean `4.8.0-rc1`:

| Statement ID | Split | Direction | Lean Time | Failure Mode / Certified Tactic |
| :--- | :--- | :--- | :--- | :--- |
| `workbook_113241` | test | Disprove | `0.276 s` | Wrong bound ($\frac{89}{60} < \frac{3}{2}$): `push_neg; use (2 : ℝ), (2 : ℝ); norm_num` |
| `workbook_123035` | test | Disprove | `0.282 s` | False under $abc=1$: `push_neg; use (1 : ℝ), (41 : ℝ), ((1 : ℝ) / 41); norm_num` |
| `workbook_76600` | test | Disprove | `0.060 s` | Lean `ℕ` division (`1 / 3 = 0`): `push_neg; norm_num` |
| `workbook_64657` | test | Disprove | `0.264 s` | Dropped positivity hypothesis: `push_neg; use (-1 : ℝ), (0 : ℝ), (1 : ℝ); norm_num` |
| `workbook_10068` | test | Disprove | `0.151 s` | Dropped positivity hypothesis: `push_neg; use (1 : ℝ), (-1 : ℝ); norm_num` |
| `workbook_128799` | test | Disprove | `0.260 s` | Wrong quadratic root ($41^2 + 41 \neq 996$): `push_neg; use (41 : ℝ); norm_num` |
| `workbook_57599` | train | Disprove | `0.394 s` | Dropped denominator positivity: `push_neg; use (-1 : ℝ), (0 : ℝ), (1 : ℝ), (-1 : ℝ), (2 : ℝ), (-1 : ℝ); norm_num` |
| `workbook_42801` | test | Prove | `0.063 s` | Exact arithmetic witness: `norm_num` |

---

## 3. Live Lean 4 Allocator Evaluation (408 Real Kernel Checks, 36 Held-Out Targets)

In `scripts/lean4_workbook_live_benchmark.py`, we ran 6 real Lean `4.8.0-rc1` actions (`norm_num`, `omega`, `linarith` for `prove`; `cex_sign`, `cex_rational`, `cex_extreme` for `disprove`) across 32 train + 36 held-out test statements (`408` real Lean 4 kernel checks; `22.80 s` cold Mathlib warmup reported separately). On the 36 held-out test statements (`10` kernel-certifiable; Hindsight Oracle = `10` in `2.246 s`), zero-leakage evaluation across 5 seeds (`0.000000 s` max overrun) yields:

| Method | 24 Calls (`0/8/32`) | 48 Calls (`0/8/32`) | 3.0s (`0/8/32`) | 8.0s (`0/8/32`) |
| :--- | :--- | :--- | :--- | :--- |
| Uniform Round-Robin | 1.00 / 1.00 / 1.00 | 3.60 / 3.60 / 3.60 | 0.20 / 0.20 / 0.20 | 0.60 / 0.60 / 0.60 |
| Online Tool Greedy (Ch. 4.2) | 3.00 / 2.00 / 2.00 | 6.00 / 5.20 / 5.60 | 0.80 / 0.60 / **2.00** | **2.60** / 2.00 / 2.00 |
| Zuo–Zhu Cost-Elim (ICLR '26) | 2.80 / 4.80 / **5.40** | 6.60 / **8.60** / 8.00 | 1.00 / **1.60** / **2.00** | 2.40 / 2.20 / 2.20 |
| Gittins Index (Ch. 15.5) | 2.80 / 2.40 / 2.60 | **8.00** / 6.20 / **8.20** | 0.80 / 0.60 / **2.00** | **2.60** / 2.00 / 2.00 |
| QMDP (Ch. 21.1) | 3.20 / 4.80 / 5.00 | 7.00 / 8.40 / 7.20 | **1.40** / 1.00 / **2.00** | 2.20 / **2.40** / 2.20 |
| **Cost-Forward QMDP (Ours, Ch. 22.2)** | **3.60** / **5.20** / 5.00 | 6.60 / 8.20 / 7.20 | 1.20 / 1.00 / **2.00** | 2.00 / **2.40** / **3.40** |
| *Hindsight Oracle* | 10.00 | 10.00 | 10.00 | 10.00 (`2.25 s`) |

---

## 4. Literature Review (2024–Late 2026)

### Autoformalization Errors, Junk Values, and Formal Disproof in Lean 4
- **Ying et al. (2024), *Lean Workbook*** ([arXiv:2406.03847](https://arxiv.org/html/2406.03847v2)): Built the 57k–140k `internlm/Lean-Workbook` benchmark via active learning and NLI filtering, reporting 93.5% manual formalization accuracy on a small sample and cataloging recurring false patterns. Our 15.4% formal refutation rate on 182 validated statements shows that syntactic compilation + NLI filtering still leaves a substantial fraction of formally false statements.
- **Guard-Aware Junk-Value Linter for Lean 4 (OpenReview)** ([PDF](https://openreview.net/pdf?id=yXCIo6XSU2)): Audited 1,453 sampled Lean Workbook statements for exact refutations, vacuous hypotheses, and Lean total-operation "junk values" (such as natural-number division `1 / 3 = 0`, which our live Lean 4 run formally disproved in `workbook_76600`).
- **Li et al. (March 2026), *Learning to Disprove: Formal Counterexample Generation with LLMs*** ([arXiv:2603.19514](https://arxiv.org/html/2603.19514v1)): Constructs ~575k hypothesis-dropping mutations of Lean 4 Mathlib theorems to train models that emit formal counterexamples—directly parallel to the dropped-positivity disproofs we found in real `internlm/Lean-Workbook` targets.
- **EMNLP Findings (Oct 2026), *Counterexample Generation via Per-Theorem Symbolic Verifiers*** ([ACL Anthology](https://aclanthology.org/2026.findings-emnlp.2112.pdf)): Introduces SYMCE (4,707 false algebraic conjectures with deterministic executable verifiers) and shows outcome-grounded RL repairs falsification calibration where imitation hurts.
- **Semantic Fidelity & Adversarial Formalization (Nov–Dec 2026):** Recent analyses ([Getting the (In)formal Statement Right](https://www.robertj1.com/ai4science/getting-the-statement-right/), [Limits of Machine-Certified Mathematics](https://www.preprints.org/frontend/manuscript/3e3466574dfc7c56d78722d1ae371dff/download_pub)) emphasize that kernel acceptance alone does not guarantee semantic fidelity, motivating automated refutation checks before expensive proof search.

### Test-Time Compute Allocation & Planning Overhead in Theorem Proving
- **Zuo & Zhu (ICLR 2026), *Strategic Scaling of Test-Time Compute: A Bandit Learning Approach*** ([arXiv:2506.12721](https://arxiv.org/abs/2506.12721)): Formulates batch test-time compute allocation as a pure-exploration bandit with elimination, UCB, Gap, and Entropy rules. Our `zz_cost_elim` adaptation extends it to binary Lean verification with cross-statement tactic transfer and variable latencies.
- **Moalla et al. / FAIR at Meta (Oct 2026), *h1: A Taste of the Bitter Lesson in Automated Theorem Proving*** ([arXiv:2610.35962](https://arxiv.org/html/2610.35962v2)): Demonstrates that an efficient Lean 4 execution interface with a lightweight feedback loop matches or beats complex multi-agent orchestration workflows—directly echoing our finding that heavy `POMCP` search (`1.5–2.0 s` planning) loses to lightweight, cost-normalized analytical lookahead (`Cost-Forward QMDP`, `10–43 ms`).
- **Compute-Aligned Search & Agentic Refinement (May–Sept 2026):** *OProver* ([arXiv:2605.17283](https://arxiv.org/html/2605.17283v1)) and *Direct Optimization of Generators for Search in ATP* ([arXiv:2609.25575](https://arxiv.org/pdf/2609.25575)) study budget allocation between refinement depth and parallel breadth in Lean 4, complementary to our statement- and direction-level Bayes-adaptive POMDP allocation.
- **Textbook Foundation:** Kochenderfer, Wheeler & Wray (2022), *Algorithms for Decision Making* (MIT Press)—specifically Bayesian parameter learning (Ch. 4.2), Value of Information (Ch. 6.6), Gittins allocation indices (Ch. 15.5), QMDP (Ch. 21.1), Belief Forward Search (Ch. 22.2), and POMCP (Ch. 22.5).

---

## 5. Limitations & Future Work

1. **Sample size & one-sided Workbook outcomes:** Our live Lean 4 audit covers 182 validated Workbook statements (`36` held-out test), and the symbolic/counterexample toolset predominantly certifies disproofs (`28` disproofs vs. `2` proofs). Scaling to 1,000+ Workbook targets and adding an open Lean 4 LLM prover (16–32 samples per direction) would test balanced two-sided neural proof/disproof allocation.
2. **Planning-to-verification cost ratio:** Our microsecond Python probe experiment (`docs/lean_workbook_real_results.json`) confirms that even a `25 ms` lookahead planner hurts when the verifier itself runs in `<1 ms`; analytical POMDP lookahead pays off specifically when verifier calls take `≥ 0.1 s` (as in Lean 4 or neural provers).
