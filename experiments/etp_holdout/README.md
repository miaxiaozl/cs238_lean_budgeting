# Can the midpoint planner find a useful lemma on held-out ETP problems?

The midpoint POMCP selected an automatically proposed intermediate law and Lean used it to certify three requested implications in one run. Greedy reached the same final target count earlier in all 16 paired episodes. A target-only reward and a simulator that models proof reuse did not improve the outcome.

| Live warm budget | Greedy | Midpoint POMCP | POMCP with target reward and reuse |
|---|---:|---:|---:|
| 1 second | 68 | 27 | 30 |
| 3 seconds | 71 | 65 | 65 |
| 8 seconds | 74 | 74 | 72 |

Counts sum over 96 opportunities per policy. There are 48 distinct target implications, divided into eight panels of six and run twice. Each episode has one eight-second horizon. Earlier columns are the certificates already returned at those timestamps. Elapsed time includes policy initialization, search, proof and counterexample attempts, checks by the Lean kernel, checking composed proofs, and belief updates. Using a preloaded common panel excludes reading the dataset, proposing candidates, fitting the model, starting Lean and declaring the laws. In the recorded run zero checks crossed the eight-second deadline. Timings are specific to this machine and the bounded workers.

![Cumulative verified target counts](certificates_vs_time.png)

## What the planner found

In panel 4, repetition 1, midpoint POMCP first established that Equation 4016 implies Equation 393. It then proved that 393 implies 3665, which allowed Lean to certify that 4016 implies 3665 by composition. It subsequently used 393 for the targets 2999 → 3665 and 4016 → 4506. These were tree-search choices. The trace records no greedy fallback on the steps that supplied these certificates. Greedy finished all six targets directly in 0.16 s. Midpoint POMCP finished all six in 1.46 s.

Across all paired episodes, the median time to reach each panel's final greedy target count was 0.24 s for greedy and 2.27 s for midpoint POMCP. Both reached the same count in every episode. The target-reward version matched greedy later in 14 episodes and finished one target short in the other two. Midpoint POMCP spent 1.66 s per episode choosing actions on average, compared with 0.0023 s for greedy. Midpoint POMCP fell back to greedy on 2 of 305 decisions. The target-reward version fell back on 19 of 289. [Proofs for the example](runs/p4_r1_midpoint.lean) · [Corresponding search decisions](runs/p4_r1_midpoint.json) · [Matched greedy episode](runs/p4_r1_greedy.json) · [Aggregate metrics](summary.json)

## Independent opportunity audit

The published general-magma graph classified 23 of the 48 targets as true and 25 as false. Of the 23 true targets, 22 had a mathematically valid two-step route through at least one of the two proposed intermediate laws on their panel. The exhaustive worker audit could prove both steps for six targets, all in panel 4. Each of these six also had a direct proof with the same worker. Direct proof and disproof covered 37 distinct targets overall, including 15 proofs and 22 disproofs. All direct and composed verdicts agreed with the published graph. Eleven targets remained unresolved with this menu. A route that duplicates a direct certificate can still save time, although the observed reuse episode took longer. [Published labels used for grading](audit/published.json) · [Panel-by-panel worker audit](audit/) · [Upstream graph and status](https://teorth.github.io/equational_theories/dashboard/)

## Held-out design

The input is the 4,694-line catalogue at upstream revision `8328d7670ca8db44e00e33bd0e484853d8409bdf`. Each equation is a universally quantified identity for a binary operation. The line number is its ETP law ID. The catalogue, license and SHA-256 are included here. An endpoint needed at least two operation symbols across the equation. A fixed seed drew two source laws and three destination laws per panel, then used all six source–destination pairs. Four development panels and eight evaluation panels have mutually disjoint endpoint IDs. Half of each split used shuffled laws and half drew endpoints with the same expression-tree shape. This is a structured pilot distribution. It does not estimate performance on uniform independent draws from the 22 million ETP implications. [Pinned law catalogue](https://github.com/teorth/equational_theories/blob/8328d7670ca8db44e00e33bd0e484853d8409bdf/data/equations.txt) · [Frozen panels](design.json)

The candidate generator takes each endpoint equation, deletes a binary operation by replacing it with either child, or identifies two variables. It maps one-edit results to catalogue IDs modulo variable renaming and exchanging the sides of an equality. It ranks by how many endpoints produced each law, then by size and ID. The top two eligible laws become candidate intermediate laws. All panel endpoints and the reflexive law are excluded from the candidate pool. Intermediate IDs can recur between panels. POMCP chooses which proposed implications to try. It does not generate arbitrary Lean statements. Neither candidates nor targets were screened on published truth, solver outcome or runtime. The separately downloaded answer graph was used only by the audit. [Sampler](panel.py) · [Frozen model, code and input hashes](runs/manifest.json)

## Proof engine and policy comparison

Each policy has 22 actions per panel: six direct proof attempts, six direct disproof attempts, and ten proof attempts connecting the two sources through the two candidate laws to the three destinations. The proof worker does bidirectional equational rewriting with the premise as its only axiom, with at most 220 discovered terms and a bound on intermediate term size. It renders a derivation built from the premise, symmetry, transitivity and congruence. The disproof worker enumerates the 16 Boolean binary operations and submits any counterexample to Lean. Search failure leaves the implication unresolved. Both completed steps of a positive path trigger automatic Lean verification of the composed target. All policies have the same composition rule. Each episode branches from the same declarations in a clean Lean environment and gets only the results of its own attempts. [Workers](workers.py) · [Live evaluator](evaluate.py)

The frozen model was fitted with the midpoint fitter on 88 separate development attempts. All arms share its fitted truth/difficulty priors, tool success estimates, feedback and runtime distributions. Candidate order and tie-breaking seeds are paired. Policy order is reversed on the second pass of each panel. These are timing and policy repetitions on the same mathematical panels.

- **Greedy** ranks expected immediate target certificates, including one-step consequences, per estimated second.
- **Midpoint POMCP** imports and invokes the original class with its defaults, including 256 simulations maximum, depth six, deadline, fallback and stopping rules. Its internal simulator gives a reward for every successful search, even on an auxiliary statement, and treats statements independently. The live evaluator credits only verified targets. Its reuse example shows the planner selected a useful intermediate. Anticipating the value of that reuse is a separate claim.
- **POMCP with target reward and reuse** inherits the same root-sampled UCT search. Its transition rewards only requested targets, simulates two-step proof composition, removes resolved actions, and reserves an estimated cost for checking each new consequence. The model uses development proof times as a proxy for this cost and adjusts sampled truths to respect the supported implication paths. Its rollout and fallback use the same immediate target scoring rule as greedy. [Policy adapters](policies.py) · [Original midpoint search](../../src/lean_budgeting/pomcp.py)

## Reproduction

Use the repository's existing local Lean toolchain and REPL. Commands below assume the shell is at the repository root. The saved episode manifests check code and data hashes, and the evaluator skips completed episodes. Each completed episode has a JSON trace and a standalone Lean proof file. To generate fresh timings, copy the experiment into a clean checkout with the same local toolchain and omit the saved dev, smoke, runs and audit directories.

```bash
python3 experiments/etp_holdout/panel.py
python3 experiments/etp_holdout/train.py
python3 experiments/etp_holdout/evaluate.py --smoke
python3 experiments/etp_holdout/evaluate.py
curl -fsSL https://teorth.github.io/equational_theories/raw_data/general_implications_closure.json.gz -o /tmp/cs238_etp_closure.json.gz
python3 experiments/etp_holdout/audit.py /tmp/cs238_etp_closure.json.gz
python3 experiments/etp_holdout/summarize.py
python3 experiments/etp_holdout/plot.py
```

The plot requires Matplotlib. The audit records the SHA-256 of the dashboard download separately from the pinned law catalogue. The `audit` directory includes the published labels for all offered edges, the results of every available direct and auxiliary worker call, and all available two-step certificates for the sampled targets.
