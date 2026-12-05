# A development-trained lemma scorer for greedy and POMCP

## Primary result

Greedy finished the ten-premise set sooner on all six paired seeds. It also finished sooner on every seed after subtracting startup time. Both methods verified the same 29 distinct implications across the experiment. They returned identical target sets in 59 of 60 pairs. One POMCP process spent 17.68 s in startup, beyond its 15-second budget, and attempted nothing on a premise where greedy verified eight targets. The five seeds without that event already favored greedy at identical coverage. [Complete results](summary.json) · [Timing by seed and premise](heldout_timing.png)

| Paired seed | Greedy seconds | POMCP seconds | Greedy certificates | POMCP certificates |
|---|---:|---:|---:|---:|
| 38901 | 36.16 | 54.38 | 29 | 29 |
| 39217 | 40.51 | 57.22 | 29 | 29 |
| 40609 | 45.19 | 55.38 | 29 | 29 |
| 42043 | 48.45 | 61.87 | 29 | 29 |
| 43691 | 66.49 | 69.38 | 29 | 29 |
| 45121 | 65.23 | 80.16 | 29 | 21 |
| **Total** | **302.03** | **378.39** | **174** | **166** |

Excluding the entire pair affected by the startup timeout leaves 59 pairs with identical target coverage. Greedy took 293.54 s and POMCP took 360.67 s. In a separate repeat of the affected pair with the same seed and reversed execution order, POMCP proved all eight targets in 12.71 s. Greedy spent 15.77 s in startup and attempted nothing. The timeout switched policies, indicating that the single-seed coverage difference was sensitive to process startup. The primary table uses the original runs. [Diagnostic repeat](startup_repeat/)

Scorer inference took about 6 ms per premise. Across the 60 runs per policy, greedy spent 0.40 s choosing actions and POMCP spent 73.85 s. After subtracting each episode's own startup, total return times were 80.42 s and 145.39 s. These totals include time trying to resolve the five all-false groups. The ETP release identifies 30 true implications among the 80; one true implication remained beyond both policies. Only three premises offered a mathematically valid route through any of the proposed candidates.

### Where planning did help

On premise 3361, POMCP beat greedy on four of six seeds under the stricter timing check, completing the same eight targets sooner with and without startup. On seeds 40609 and 42043, both policies received the same top-ranked lemma, Equation 337. POMCP committed on decision one and proved seven targets through it. Greedy waited until decision 11, by which point it had completed two targets. On seed 42043, POMCP returned all eight in 5.05 s and greedy took 10.30 s. The saving after subtracting startup was 5.06 s. On another premise, 294, POMCP met the strict win criterion once, bringing its total to five individual wins on positive-yield groups. [POMCP decisions on Equation 3361](runs/p28_r3_pomcp_scored_option.json) · [Matched greedy run](runs/p28_r3_greedy_scored_option.json)

### Which lemma was right?

Only three of the ten premises had a proposed lemma that the worker could use for two or more targets. The trained scorer ranked the independently measured best lemma first on one of those three. The proposal generator's original order got two of three. POMCP attempted an option early in 30 of its 60 runs; five early options produced at least two targets, two used the audited best lemma, and one of those also beat greedy under the strict timing check. All five came from tree search. Greedy made zero qualifying early commitments but used options to prove multiple targets before its first target certificate in 12 runs. Its first action on every run was a cheap two-element counterexample attempt. Decision number and elapsed time consequently describe different costs.

| Premise | Trained scorer's first lemma | Best of three by measured yield, then time | Direct versus best option, targets | Direct versus best option, median seconds |
|---|---:|---:|---:|---:|
| 3605 | 352 | 41 | 8 versus 8 | 4.853 versus 0.770 |
| 3361 | 337 | 44 | 4 versus 8 | 1.188 versus 2.952 |
| 294 | 5 | 5 | 8 versus 8 | 0.362 versus 0.550 |

On premise 294 and seed 43691, POMCP selected Equation 5 first and verified all eight targets in 4.949 s. Greedy used the same lemma at decision nine and returned in 5.434 s. After startup, the comparison was 0.506 s versus 0.732 s. This is the one run that combined an early choice of the audited best lemma with a strict live win. In the independent sweep, direct proof was cheaper than Equation 5 for that premise. On premise 3605, all three lemma sweeps beat direct proof on median, but neither early POMCP commitment there beat its paired greedy run with and without startup. The measured best among candidate lemmas, the cheaper route than direct proof, and the faster live policy are three distinct comparisons. [Equation 294 POMCP](runs/p29_r4_pomcp_scored_option.json) · [Matched greedy](runs/p29_r4_greedy_scored_option.json) · [All candidate timings](summary.json)

## Held-out question

Both controllers can attempt a shared lemma and then use it across the remaining targets. Does a cheap learned score let POMCP choose a time-saving lemma within the first two decisions and return the same checked results sooner than greedy? Six prespecified seeds are run on every held-out premise, including the ones where the policies find nothing. An early success requires at least seven unfinished targets at the time of the choice and at least two targets certified by that option. [Frozen protocol and seeds](design.json)

The draw uses 24 development premises and ten held-out premises, each with eight requested conclusions and three automatically generated candidate lemmas. All 306 endpoint laws are distinct and exclude every endpoint and candidate from the four preceding ETP experiments. Candidate lemmas may recur between groups. We use the existing finite-model and syntax-based sampler, with seed 2381209. Each premise has a checked model with two distinct elements. Four targets favor related expressions and four are sampled from the remaining compatible laws. Every target holds in every two-element model of its premise. This prevents the existing two-element disproof worker from resolving the false targets. [Split and sampler](study.py) · [Equational Theories Project](https://teorth.github.io/equational_theories/)

## What the scorer learns

The development worker attempted 840 proof edges and 192 disproofs. The training records include both successes and failures. The development-only extract of the ETP implication graph supplies truth labels for the training endpoints and candidates. A logistic model predicts whether an implication is true. A second logistic model predicts whether the bounded worker can prove it conditional on truth. The product estimates the probability of a checked proof. A ridge regression predicts log runtime conditional on a successful or failed attempt and combines the two predictions into an expected time. We estimated the incremental cost of checking a composition from paired verifier calls on development problems. No held-out proof, timing or published answer is used to fit or select the models. [Development data](dev/) · [Frozen scorer](model/scorer.json)

Features include term sizes, variable patterns, shared syntax neighbors, the role of the implication in the group, candidate support across the targets, and small finite-model comparisons. The finite-model features use the 16 two-element operations and a fixed bank of three-element operations comprising affine operations modulo three and seeded random tables. The small tables can witness an impossible implication, which lowers the corresponding predicted truth probability. Model IDs and published answers are absent from the input features. At deployment, each episode computes the three-element features from its equations. This cost is on the live clock.

The first syntax-and-two-element logistic model produced a mean squared probability error (Brier score) of 0.308 on unseen development premises, versus 0.263 for a constant probability. We then compared three strengths of logistic regularization and a shallow tree ensemble with the additional three-element features. Each of four validation folds holds out entire premises. We selected the model by its chosen route's yield per second as a fraction of the best candidate rate, breaking ties with the mean Brier score across direct, premise-to-lemma and lemma-to-target edges. Development route rates combine measured edge times and the estimated composition cost. Of 24 development premises, 15 had a candidate with positive yield. On those 15, the selected logistic model achieved 88.8% of the best rate, the proposal generator's first candidate achieved 92.2%, and uniform random selection averaged 64.3%. Its role-balanced Brier score was 0.202 versus 0.272 for role-specific constant probabilities. All 24 development groups are used for the final fit. The separate held-out audit times complete routes directly. [Initial validation](fit/validation.json) · [Model selection](model/validation.json) · [Features and fitting](learn.py)

## Paired online evaluation

The scored greedy and POMCP policies receive identical candidate scores, primitive action probabilities, cost estimates, and proof menus. We check equality of their initial scores for every pair. Greedy ranks immediate expected target certificates per second, including the chance that the premise-to-lemma step fails. POMCP uses those same estimates in its fallbacks, rollouts and sampled transitions. Learned truth priors initialize its midpoint beliefs. An offset on the original difficulty grid matches each learned conditional hit rate. The worker, option execution, UCT controller, 45 ms decision cap and 0.55 s simulated lookahead come from the preceding experiment. Every new certificate is checked in Lean. [Shared scorer integration](run_scored.py) · [Inherited option implementation](../etp_options/options.py)

The primary evaluation comprises 60 pairs across ten premises and six fixed seeds. Two additional unscored option-enabled controls run on the first two seeds of every premise, bringing the total to 160 live episodes. Controller order reverses within each two-seed block and panel order is shuffled for each seed. One fresh Lean process is launched per policy episode. Total return time includes candidate generation, startup, model initialization, scorer inference, planning, failed attempts, checking composed proofs, and the work done after the final certificate while pursuing unresolved targets. The common catalogue index, pretrained weights and Python imports are loaded once. Training, logging and process shutdown are outside the 15-second clock. Both return time and time through shutdown are saved. For a stricter individual win, POMCP must return a superset of greedy's nonempty certificates and finish the shared certificate set sooner, both including and excluding startup. The per-seed totals include zero-yield premises. Repeated seeds are independent controller trials on ten shared mathematical premises. [Live traces and Lean proofs](runs/)

## Independent test of the lemma choice

After all live runs, the audit unlocks the published test labels. On each premise, it executes direct proof of all eight targets and all three full lemma-first routes in clean environments, with three order-rotated measurements of each. A failed first step is charged and aborts that route. All successful steps and compositions are checked. We call a candidate the best lemma when it certifies the most targets and is fastest among candidates at that yield, using median measured time. At least two certified targets are required. A time-saving candidate must also cover the direct sweep's entire target set in less time, with at least two certificates. The direct reference here is a fixed proof sweep. The live greedy policy can make a different choice. [Independent sweeps](audit/) · [Scoring and paired statistics](analyze_scored.py) · [Independent Lean replay](verification.json)

As a supplementary check for a lemma that proves only part of the group, the audit also tries direct proof on each still-unresolved target after stopping the option timer. The combined time and target set are recorded separately. This measures the cost of a strategy that can finish leftover targets directly, including when the shared lemma failed.

An independent Lean replay accepted all 160 saved live episodes and the file of premise witnesses. It checked the reported axiom dependencies of 1,981 declarations. [Replay and file hashes](verification.json)

## Unscored controls

On the two seeds that included all four arms, every method produced 58 target certificates. After subtracting startup, the scorer changed total time from 24.62 s to 20.37 s for greedy and from 47.55 s to 48.01 s for POMCP. Scored and unscored POMCP each produced multiple targets with an early option in one of those 20 runs. Neither greedy arm did so within its first two decisions. One unscored greedy episode on a zero-yield premise spent 22.02 s in startup, exceeding its deadline before a worker call. This contributed to its cold-clock total of 97.22 s versus 76.67 s for scored greedy. These controls cover the first two seeds; the primary scored comparison uses all six.

## Reproduction

Use the repository's Lean 4.8.0-rc1 installation and project Python environment with NumPy and scikit-learn. Run from the repository root. Completed development panels, individual live runs, and audit repetitions are checkpointed. The runner verifies hashes on resume. To collect new timings, use a separate copy with fresh generated output directories.

```bash
curl -fsSL https://teorth.github.io/equational_theories/raw_data/general_implications_closure.json.gz -o /tmp/cs238_etp_closure.json.gz
python experiments/etp_scorer/study.py design
python experiments/etp_scorer/study.py dev /tmp/cs238_etp_closure.json.gz
python experiments/etp_scorer/scoring.py
python experiments/etp_scorer/learn.py
python experiments/etp_scorer/run_scored.py smoke
python experiments/etp_scorer/run_scored.py runs
python experiments/etp_scorer/route_audit.py /tmp/cs238_etp_closure.json.gz
python experiments/etp_scorer/analyze_scored.py
python experiments/etp_scorer/plot_scored.py
python experiments/etp_scorer/verify_lean.py
python experiments/etp_scorer/repeat_startup.py
```
