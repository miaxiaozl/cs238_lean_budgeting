# Can planning pay for a shared lemma under a nontrivial premise?

## Result

Midpoint POMCP chose lemmas that Lean used to prove five distinct held-out targets. Greedy nevertheless returned sooner in every one of the 16 paired runs. It matched or exceeded midpoint's yield in each run, including the four pairs in which both policies completed all eight targets. Midpoint tied greedy's target set in 15 pairs. In the remaining pair it returned two of greedy's four certificates. [Run-level results](summary.json) · [Timing figure](results.png)

| Policy | Target certificates, summed over two passes | Distinct targets certified | Distinct targets proved through a lemma | Median seconds to return | Total seconds over 16 runs |
|---|---:|---:|---:|---:|---:|
| Greedy | 42 | 21 | 2 | 4.00 | 77.8 |
| Midpoint POMCP | 40 | 21 | 5 | 8.58 | 146.1 |
| POMCP with a reuse reward | 40 | 21 | 2 | 8.03 | 140.4 |

The ETP release classifies 21 of the 64 targets as true and 43 as false. All three policies eventually covered every true implication across the two passes. The finite-model screen excluded every counterexample this worker's disproof action could find. Four of the eight groups contained only false implications, so they contributed zero certificates for every policy. On the eight paired runs where greedy did produce a certificate, midpoint reached its final count later in seven and fell short in one. No panel qualified for the predeclared confirmation of a midpoint win.

### A lemma found too late for reuse

The midpoint search chose Equation 46, which says all products are equal. Equation 3851 implies this law even on a domain that admits distinct elements. The worker could then prove all eight conclusions from Equation 46. In the initial six paired measurements, direct proofs had a median time of 1.145 s and the shared route took 0.645 s, charging for both steps and all eight compositions. The route won all six pairs. During the live run, midpoint proved several conclusions from Equation 46 early, then proved two of those same targets directly before establishing the premise-to-lemma link. By the time it proved 3851 → 46, seven targets were already finished. Only 4329 received credit through the lemma. Both links used tree-search decisions. Midpoint finished this group in 7.41 s and greedy finished the paired run in 3.03 s. [Live decisions](runs/p6_r1_midpoint.json) · [Paired greedy run](runs/p6_r1_greedy.json) · [Initial eight-target route timings](audit/p6_hub46_348-3628-3779-3846-3852-4329-4404-4544.json)

In a follow-up after the audit, we selected the largest median paired saving among the lemmas a policy had actually used. This selected Equation 46. With all eight targets, the route won ten of ten new timing pairs. Median time fell from 0.562 s direct to 0.305 s via the lemma. With just target 4329, the one midpoint actually solved through that lemma, the same route lost all ten pairs and took 0.069 s versus 0.042 s direct. The different absolute times between measurement rounds make the within-pair comparisons important. These repeats measure the same mathematical group. [Follow-up timings](route_confirmation.json) · [Individual pairs](route_confirmation/)

Across the experiment, the median time spent choosing actions per group was 4.01 s for midpoint and 0.009 s for greedy. With 43 available actions at the start of each panel, midpoint fell back to its myopic choice on 213 of 612 proof or disproof decisions because it had not explored all root actions within its per-decision time allowance. The worker could prove both links for 20 of the 21 true targets through at least one of the three offered lemmas. There were 41 viable target–lemma combinations. Removing startup time from the seven positive-yield comparisons where midpoint matched greedy's set still left midpoint later in all seven. An independent Lean replay checked the saved code for all 48 live episodes and all 12 premise witnesses, with 414 axiom inspections. [Replay verification](verification.json)

### What Equation 246 bought

Midpoint POMCP proved Equation 246 from Equation 2425, then reused it to prove Equations 2385 and 2430. Direct proof attempts on both targets exhausted the worker's search. Its greedy fallback chose the shared premise-to-lemma action and tree search chose both downstream actions. The greedy baseline discovered the same lemma on both passes. On the second pass, greedy had verified both targets by 6.71 seconds and midpoint by 13.32 seconds, including startup and all earlier failed attempts. On the first pass, greedy also produced both certificates and midpoint produced neither. Both policies tried the direct proofs before completing the shared route on the second pass. [Greedy decisions](runs/p10_r1_greedy.json) · [Midpoint decisions](runs/p10_r1_midpoint.json) · [Checked midpoint proofs](runs/p10_r1_midpoint.lean)

## Held-out design

Each of eight test groups asks for eight ETP implications from a single premise. Four separate groups supplied the development attempts. All 108 endpoint laws are unique across these groups and exclude every endpoint and intermediate law used in the two earlier ETP experiments. An intermediate law may recur between groups. Each premise holds on a specific two-element multiplication table. Lean checks the table and the distinction between its two elements in the saved witness file. [Frozen split and endpoints](design.json) · [Lean witnesses](witnesses.lean)

The draw uses the pinned 4,694-equation catalogue and seed 2381207. The finite-model screen keeps a target only when every two-element operation satisfying the premise also satisfies the target. This necessary condition rules out easy Boolean counterexamples. A surviving implication can still be false in a larger algebra. Four targets per premise have the most shared syntactic neighbors, with seeded tie breaking. The other four come from the remaining compatible targets in shuffled order. The three candidate lemmas are drawn independently of published implication answers and worker results. They come from removing an operation or identifying two variables in an endpoint. The rank favors candidates that have a syntactic connection to several conclusions and pass the finite-model checks for both steps. No candidate is supplied with a proof. [Sampling and candidate selection](shared_set.py) · [Equational Theories Project](https://teorth.github.io/equational_theories/)

## Timed comparison

The stronger worker, target-counting greedy baseline, original midpoint POMCP, and POMCP variant that rewards two-step reuse are the implementations from the preceding experiment. The same 172 attempts on four separate development groups fit the model for all three policies. A successful action has to return Lean code the verifier accepts. A composed target counts only after Lean checks both implications and the composition. Each policy uses the same action menu, ordering seed, cutoff and candidate proposals. The order of policies is shuffled within a panel and reversed on its second pass. Each panel is an independent sampling unit for interpretation of the repetitions. [Worker](../etp_stronger/worker.py) · [Policy and verifier calls](../etp_holdout/evaluate.py) · [Runner](trial.py)

The 15-second clock starts before computing the panel's three candidate lemmas from the common catalogue index, creating the worker environment, launching a fresh Lean process, and declaring the laws. It includes planning, all proof and disproof attempts, verification, proof composition and belief updates. We report the time to return the final result separately from the time the last certificate arrived, since policies may keep trying unresolved targets. Solver training, sampling the dataset, building the reusable catalogue index, disk logging, and shutting down the completed episode's process are outside the clock. The runner also records time through shutdown. Cold-start figures are specific to this machine. An unfinished target earns no credit, including when a search crosses the deadline.

The primary checks are earlier return at equal or higher yield and earlier time to the same number of certificates. We also compare the actual target sets and count complete eight-target groups. A zero-certificate greedy episode has no positive yield to match. If midpoint POMCP uses a lemma in an apparent win, the frozen confirmation rule repeats the group with four fresh seeds and a midpoint arm restricted to direct actions.

## Route audit

After all online runs, the audit consults the published general-magma implication graph. It checks every successful claim, then tries every permitted action in a clean environment. For each viable lemma, the audit compares solving the reachable targets directly with proving the shared premise-to-lemma step once, proving each lemma-to-target step, and checking every composition. The audit also times any smaller set a live policy actually solved through the same lemma. Each comparison has six paired measurements, with alternating execution order and shuffled cases within each repetition. An incomplete direct proof is reported separately from any timing comparison. These timings give the value of a known route before paying to discover it. Repeated timings and overlapping sets of targets are dependent. [Audit code](check_routes.py) · [Per-route measurements](audit/)

## Reproduction

Use the project's Python environment and the installed Lean 4.8.0-rc1 verifier. Run from the repository root. Each completed episode and each completed audit timing pair is checkpointed. The runner checks the frozen source and calibration hashes before resuming. For fresh timing measurements, use a separate copy of the experiment with fresh output directories.

```bash
python experiments/etp_shared/shared_set.py
python experiments/etp_shared/trial.py dev
python experiments/etp_shared/trial.py smoke
python experiments/etp_shared/trial.py runs
python experiments/etp_shared/trial.py confirm
curl -fsSL https://teorth.github.io/equational_theories/raw_data/general_implications_closure.json.gz -o /tmp/cs238_etp_closure.json.gz
python experiments/etp_shared/check_routes.py /tmp/cs238_etp_closure.json.gz
python experiments/etp_shared/score.py
python experiments/etp_shared/repeat_costs.py
python experiments/etp_shared/figure.py
python experiments/etp_shared/verify.py
```
