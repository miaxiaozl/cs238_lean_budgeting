# Final held-out ETP evaluation

## Results for the paper

Greedy finished all three seeds sooner. Across 40 held-out premises, eight uniformly drawn targets per premise, and three paired seeds, POMCP took an additional 1.54 seconds per batch on average (paired 95% interval 0.61 to 2.61 seconds). POMCP verified 83.3% of repeated target requests and greedy verified 82.3%. The difference was +1.04 percentage points (95% interval −3.1 to +5.2). Both reached the same 274 distinct implications out of 320 across the three seeds. This workload supports a time advantage for greedy and leaves the direction of the coverage difference uncertain. [LaTeX results table](results_table.tex) · [Paired effects by premise](paired_outcomes.png) · [Full numerical results](summary.json)

| Paired seed | Greedy time (s) | POMCP time (s) | Greedy verified / 320 | POMCP verified / 320 |
|---|---:|---:|---:|---:|
| 38901 | 126.86 | 192.50 | 274 | 274 |
| 39217 | 202.77 | 280.75 | 274 | 266 |
| 40609 | 276.98 | 318.22 | 242 | 260 |
| **All seeds** | **606.62** | **791.46** | **790 / 960** | **800 / 960** |

Across the three seeds, both policies proved 76 of the 118 true implications and certified counterexamples for 198 of the 202 false implications. The other 46 targets remained unresolved. Independent Lean replay accepted all 240 saved episodes and checked 2,921 declarations.

POMCP produced 205 target certificates by composing proofs through a lemma, versus 175 for greedy, counting repeats. It spent 110.88 seconds choosing actions, compared with 0.42 seconds for greedy. After subtracting each episode's setup time, POMCP still took 1.55 additional seconds per batch (95% interval 1.18 to 1.97). Six episodes exhausted the budget during startup, four for greedy and two for POMCP. These accounted for six of the seven pairs that returned different sets. In the seventh, POMCP had 1.2 seconds left after setup and resolved one target to greedy's seven. All are included above. [Raw traces and Lean certificates](runs/) · [Independent Lean verification](verification.json)

## Sampling and comparison

The evaluation sampled from the pinned catalogue of 4,694 ETP laws. Excluding every law previously used as a premise, target or candidate lemma in the five ETP experiments left 3,918 eligible laws. A single seeded uniform draw without replacement provided 40 premises followed by 320 targets. In draw order, each premise received eight targets. The draw used no implication labels, worker outcomes, difficulty filter or syntactic preference. A problem stayed in the evaluation regardless of the candidates the frozen generator offered. As in the preceding experiment, the generator could reuse a familiar intermediate law and excluded the new endpoints from its candidate pool. [Frozen draw, seeds, run order and analysis rules](design.json) · [Dataset and policy hashes](manifest.json)

Each controller saw the same eight targets and the same learned probabilities, costs and lemma choices. The frozen scorer was trained on the earlier 24 development premises. The stronger proof worker, counterexample finder, common option to prove a lemma and use it on multiple targets, and existing midpoint POMCP search settings were the ones used in the preceding held-out experiment. All frozen inputs were checked against its original run manifest before execution. [Previous study](../etp_scorer/README.md) · [Runner](evaluation.py)

Each premise was tested under three paired seeds. Each seed randomized the premise order, with both policies running serially and adjacently on a premise. Each policy went first on exactly 20 premises per seed, and order reversed on successive seeds for a given premise. Each episode started a fresh Lean process. Its 15-second budget included candidate generation, Lean startup, inference, policy decisions, proof search, verification and composition. Return time includes any overrun while the last call finishes. Only certificates completed within budget count. The catalogue index, imports and common development calibration were initialized before the clock. Logging and shutdown are outside the primary clock. Raw traces also record time through shutdown.

## Endpoints and uncertainty

The two primary outcomes were total cold return time and the number of requested targets verified before the deadline. A Lean proof of implication and a Lean-verified counterexample each resolve one target. An intermediate lemma alone earns no credit. Each policy faced 960 target requests across seeds, corresponding to 320 distinct implications. Every scheduled episode, including any timeout or empty result, contributes to both totals.

For each of the 40 premises we first computed the POMCP-minus-greedy difference on each matched seed and averaged the three differences. The paired 95% percentile bootstrap interval resamples 40 whole premises with replacement 100,000 times using seed 2381211. This keeps all eight targets, three seeds and two controllers together. The intervals estimate the average difference for fresh batches from this sampling scheme, conditional on these seeds and this machine. Descriptive totals refer to the observed workload. [Analysis and independent audit](analysis.py)

## Reproduction

Timings were collected serially on arm64 macOS 26.5.1 with Python 3.12.15, NumPy 2.5.3 and scikit-learn 1.9.1.

Use the project's CS238 Python environment and repository-local Lean 4.8.0-rc1 installation. Run from the repository root. The analysis expects the archived ETP closure used in the development study, SHA-256 `9024d100d20f50de76e27461f91f16de24903bc747f2a14542e7ade05d2d4bb5`. The draw and worker never read that file. [ETP project and public data](https://teorth.github.io/equational_theories/)

```bash
export PYTHONHASHSEED=238
python experiments/etp_final/evaluation.py design
python experiments/etp_final/evaluation.py smoke
python experiments/etp_final/evaluation.py run
python experiments/etp_final/analysis.py /private/tmp/cs238_etp_public_closure.json.gz
python experiments/etp_final/figure_table.py
```

The smoke phase checks both policies and resumes their checkpoints on an earlier development premise. The timed runner records each episode's proof source first and atomically saves its trace and proof hash. Running it again validates completed episodes and resumes at the next unfinished one. The analysis independently reconstructs credit from the trace, checks all certified verdicts against the published closure, compares the initial scores within matched pairs, and replays the saved Lean declarations with their axiom checks.
