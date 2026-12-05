# Stronger equational proof search on fresh ETP implications

## Held-out result

The stronger worker could prove both links through an automatically proposed lemma for 12 of the 48 targets. The original worker could do this for six on the same draw. Published ETP answers show that 12 was the maximum possible with the proposed lemmas. During live search, midpoint POMCP actually used a lemma to certify eight distinct targets. Greedy still reached the same final count earlier in all 16 paired runs.

| Policy with the stronger worker | Certificates by 1 s | By 3 s | By 8 s | Median time to final count |
|---|---:|---:|---:|---:|
| Greedy | 87 | 91 | 92 | 0.36 s |
| Midpoint POMCP | 28 | 89 | 92 | 2.30 s |
| POMCP with a reward for reuse | 39 | 88 | 92 | 2.17 s |

The counts include both passes over the 48 targets. Each policy certified the same 46 distinct targets within eight seconds of starting its panel. These included proofs of all 17 true implications and counterexamples for 29 of the 31 false ones. The last column takes a median across the 16 runs, measuring when each policy reached greedy's final count for that panel. The original worker certified 42 distinct targets. Its greedy policy earned 84 certificates across both passes and each POMCP variant earned 83. [All counts and timings](summary.json) · [Timing figure](heldout_results.png)

**Why the lemmas did little for elapsed time.** All 12 targets with viable routes had a premise that forces every pair of elements to be equal. The stronger worker derived that fact inside a direct proof, which immediately settled the target equation. Across the 20 viable target–lemma pairs, zero two-step routes beat direct proof on median elapsed time over three paired repetitions. For a typical individual comparison, about 99% of elapsed time was spent waiting for Lean to check the generated code, on both the direct and the two-step routes. The extra check mattered more than the saved search. Midpoint POMCP also spent a mean 1.53 seconds per episode choosing actions, compared with 0.0013 seconds for greedy. [Example direct proofs](runs/p6_r0_strong_greedy.lean) · [Example POMCP proofs](runs/p6_r0_strong_midpoint.lean)

**Could a lemma pay for itself across targets?** Seven eligible groups shared proof steps. One initially looked faster on median, when Equation 2 was used for three conclusions from Equation 3169. We reran all seven groups with ten more paired timings each and balanced the order. That candidate won three of ten pairs, with a median paired cost of 18 ms extra. Across the seven groups, the route through a lemma won six of 70 pairs. Direct proof had the lower median paired cost in every group. Groups share some targets, so these repetitions measure timing variability on this sample. [Initial three-target comparison](audit/p6_batch_2.json) · [Ten-pair confirmation](batch_confirmation.json) · [Per-pair measurements](batch_confirmation/)

Lean independently rechecked the saved code from all 96 live episodes in separate namespaces, with 778 axiom inspections and zero errors or occurrences of `sorryAx`. Published answers were consulted after the live comparison. These results apply to this candidate generator, worker, small panels and machine.

## Experiment

The question is whether a better proof worker makes automatically proposed intermediate laws worth pursuing under a shared time budget. The primary endpoint is target certificates completed within eight warm seconds. The second comparison is time to reach greedy's final count within each paired episode. A separate paired experiment measures the price of proving both links, including composition in Lean. These three measurements address coverage, policy performance, and the cost of an already identified route.

The frozen seed was 2381206. All 60 endpoint laws in the preceding experiment, plus its auxiliary law IDs, were ineligible as endpoints. All four new development panels and eight new test panels have mutually exclusive endpoints. Each panel has two premises, three conclusions and six requested implications. Four test panels share an expression-tree shape and four use shuffled equations. Intermediates are allowed to recur. The same text-only procedure as before proposes two intermediate laws per panel. It edits an endpoint by deleting one operation or identifying variables, then ranks matches to the pinned ETP catalogue by endpoint support, size and ID. The published answer graph is read only by a separate audit after all live runs. [Split and sampling rule](design.json) · [Pinned equation catalogue](https://github.com/teorth/equational_theories/blob/8328d7670ca8db44e00e33bd0e484853d8409bdf/data/equations.txt)

## Proof workers

The original worker searches both directions from the sides of a goal equality using explicit rewrites. Its search is bounded at 220 terms. The stronger worker adds bounded ground instantiation and congruence closure. It can derive consequences of equating subexpressions inside a larger expression. It first checks whether the source law entails that any two elements are equal. Otherwise it tries bounded superposition, which overlaps two instances of law patterns to derive new equations, then congruence closure on the goal itself. It uses the original rewrite search as a fallback. Congruence closure considers up to 512 distinct substitutions per invocation. Superposition generates up to 12 new rules per round for two rounds. Both workers have the same two-element counterexample search. A positive or negative result counts only after Lean checks the proof and its axiom dependencies. There is no cross-action cache of proof searches. [Stronger worker](worker.py) · [Equational inference](completion.py) · [Original worker](../etp_holdout/workers.py)

## Matched policies and timing

For each worker, 88 development attempts fitted the midpoint truth, difficulty and cost estimates. Greedy and both POMCP variants get the same fitted model and actions within that worker comparison. Greedy ranks immediate expected target certificates including newly usable two-step paths, per second. Midpoint POMCP uses the unchanged search implementation and defaults. Its internal reward credits a successful auxiliary proof and its model treats statements independently. The reuse-aware variant keeps the UCT search but models two-step composition and credits requested targets. All policies get the same rewards in the live evaluator: a unique target proved or disproved earns one. An unscored lemma can earn target credit when it completes a path. [Live evaluator](../etp_holdout/evaluate.py) · [Reuse-aware policies](../etp_holdout/policies.py)

Each test panel was run twice for each of the six worker–policy combinations. A seeded shuffle set the six-way run order and the second pass reversed it. The action order was shared within each pair. Each episode started at the same clean panel environment. Warm clocks include policy initialization, decisions, failed and successful searches, Lean checks, any induced target proofs, and belief updates. Shared setup, candidate generation, training and offline auditing are outside the deployment budget. An action that overruns the deadline gets no credit. The 96 live episodes represent 48 distinct targets, with two passes over each panel per policy/worker combination. Timings are for this machine and tool menu.

## Diagnostic route timings

Once evaluation finished, the grader used the published general implication graph to check signs. It then tried every available proof, disproof and intermediate action with each worker and verified the certificates. For every target–hub pair the stronger worker could complete, it ran three paired timing repetitions from the same clean panel state. The direct arm searched for and verified the single target. The other arm searched for and verified the source-to-hub implication and the hub-to-target implication and checked their composition. Order alternated within cases. When one hub served multiple directly reachable targets, an additional batch comparison paid for each distinct leg once and checked every requested composition. Policies never saw these measurement tables. These comparisons use known viable routes and exclude planner time. They measure the potential benefit if the route has already been chosen. Costs across batches can overlap in their targets. [Audit and timing code](posthoc.py)

## Reproduction

Run these commands in the repository root with the project's installed Lean 4.8.0-rc1 toolchain and REPL. Each completed episode is independently checkpointed, and the manifest checks input, code and training-log hashes on resume. Use a fresh copy of the experiment without its generated output directories for new timings. The earlier ETP experiment supplies the catalogue and shared evaluator.

```bash
python3 experiments/etp_stronger/design.py
python3 experiments/etp_stronger/bench.py dev
python3 experiments/etp_stronger/bench.py smoke
python3 experiments/etp_stronger/bench.py test
curl -fsSL https://teorth.github.io/equational_theories/raw_data/general_implications_closure.json.gz -o /tmp/cs238_etp_closure.json.gz
python3 experiments/etp_stronger/posthoc.py /tmp/cs238_etp_closure.json.gz
python3 experiments/etp_stronger/confirm.py
python3 experiments/etp_stronger/results.py
python3 experiments/etp_stronger/plot.py
```

The development-only first version of the stronger worker is recorded in `development_v1`. Adding superposition preserved its 30 direct development proofs out of 64 offered positive implications. The original worker proved 26. The final stronger worker was fixed before the fresh evaluation. These are development counts over requested and auxiliary implications combined.
