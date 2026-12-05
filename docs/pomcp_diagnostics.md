# Fixed-model POMCP losing-decision and search-effort audit — 2026-11-15

Historical measurements below use the original uncapped planner. The subsequent
[deadline/applicability revision](planner_revision.md) fixes budget enforcement
in replay and reports a new controlled comparison; it preserves these results.

## Main finding

Increasing simulations alone did not improve this pilot. With eight tool calls,
POMCP certified 4.2, 3.4, and 4.0 statements on average at 256, 1,024, and 4,096
simulations per decision. Both frozen cost-aware and statement-belief greedy
baselines certified 5.0. Mean planning time per episode increased from 3.40 to
47.62 seconds. These are five paired seeds on eight related handcrafted targets,
not a broad theorem-proving or independent timing benchmark.

The audit found concrete missed opportunities and an important budget bug:
coarse tool predictions, routing to unsuccessful tools/directions, abandonment
of still-solvable targets, and fixed-size searches running past their nominal
time allowance. The sweep does not fully separate model mismatch from the fixed
horizon/rollout approximation, but it does not support simply increasing search.

## Controlled comparison

The trained generative model, initial beliefs, data, action set, six-decision
horizon, UCT constant 1, failure-category observations, rollout rule, stopping
rules, and execution controller were held fixed. No candidate cap was used.
Only simulations per decision changed. Beliefs still update within an episode
after the selected action's observation; freezing fitted model parameters does
not mean freezing those posterior beliefs.

The exact eight-call decision traces at 256 simulations reproduced the prior
pilot for all five seeds. Source/data hashes and a canonical parameter checksum
are recorded in `results/pomcp_diagnostics/manifest.json`. Each job checks that
fitted parameters remained unchanged. Jobs were run serially in an interleaved
order to reduce timing-order bias. No new Lean or model API calls were made.

| Simulations per decision | Mean certified /8 | SD across seeds | Mean planning wall time per episode | Mean planning CPU time |
|---|---:|---:|---:|---:|
| 256 | 4.2 | 0.75 | 3.40 s | 2.98 s |
| 1,024 | 3.4 | 0.49 | 11.41 s | 10.75 s |
| 4,096 | 4.0 | 0.89 | 47.62 s | 41.20 s |

Baseline planning time was about 0.00037 seconds for frozen cost-aware and
0.00110 seconds for belief greedy; both certified 5.0. CPU time rising alongside
wall time shows substantial computation, rather than merely waiting for tools.
Absolute timings are machine/run-specific and differ from the earlier pilot.

Paired certificate counts, seed order 0 through 4:

```text
256:    5, 4, 3, 4, 5
1,024:  4, 3, 3, 3, 4
4,096:  4, 5, 3, 3, 5
baseline: 5, 5, 5, 5, 5
```

Relative to 256, 4,096 improved one seed, worsened two, and tied two. The small
sample does not establish a general degradation from more search, but there is
no observed improvement to justify approximately 14x the planning wall time.

## How predictions are made

POMCP samples possible truth and conditional difficulty values from the current
posterior for each statement. Tool-specific log-odds offsets turn those sampled
propensities into success probabilities. It draws a success/failure, a failure
category, and a cost using training-fitted distributions. It then updates the
simulated belief and considers subsequent choices. These are model-generated
forecasts, not new Lean attempts or additional evidence. More simulations reduce
search sampling noise within that model; they do not teach it missing mathematics.

A concrete blind spot is `pomdp_test_06`:

```lean
∀ n : ℕ, (4 * n + 3) % 4 = 3
```

| Proving tool | Initial predicted success | Recorded outcome | Training-estimated mean cost |
|---|---:|---|---:|
| norm_num | 34.2% | failed | 0.040 s |
| omega | 44.4% | certified | 0.026 s |
| linarith | 44.4% | failed | 0.191 s |
| nlinarith | 44.4% | failed | 0.222 s |

The model uses broad Nat/Real and quantified/closed groups. It does not encode
modular arithmetic, so it cannot distinguish the three equal-probability tools
for this example. A single action outcome does not statistically refute a 44.4%
probability; the relevant limitation is inability to rank the tool that actually
worked in this case. Cost-aware greedy benefits from omega's lower fitted cost.
In the call-budget search, each attempt costs one, so that time advantage is not
part of the planner's call-count objective. The shared-difficulty assumption can
also spread pessimism from an unsuitable tactic to other tactics on that target;
this needs a separate model ablation before attributing the entire gap to it.

## Losing decisions

All decision audits happen after the episode. The hidden outcome table is never
passed to the planner. Audits reconstruct the same observable belief/history,
compare the same-history greedy action, and then look up actual alternatives.
Root visit counts, estimated future reward, immediate success predictions, and
posterior summaries are retained. Skipping an immediately successful alternative
is not automatically an error: information gathering can sacrifice immediate
reward. The episode-level losses/gains show whether those sacrifices paid off.

Examples from the original 256-simulation eight-call runs:

- **Seed 2:** the baseline certified five targets; POMCP certified three. POMCP
  abandoned `pomdp_test_00`, `(13 : Nat) * 7 = 91`, without attempting it, even
  though the baseline's `omega/prove` call certified it. POMCP also used
  `nlinarith/prove` unsuccessfully on the modular statement above, whose
  `omega/prove` result was a certificate.
- **Seed 1:** POMCP spent calls on disproof attempts for true statements and
  left a baseline-solvable target unattempted, finishing with four certificates
  versus five. It gained a different target, so individual misses were not
  treated as the net loss directly.
- **At 1,024, seed 1:** POMCP abandoned the false closed arithmetic statement
  after an unsuccessful proof attempt, with a successful disproof action still
  available. More search did not remove this behavior.
- **At 4,096, seed 2:** POMCP again abandoned the unattempted simple multiplication
  statement and finished with three versus the baseline's five.

Across five eight-call episodes, counting statement/episode events:

| Simulations | Misses versus frozen baseline | Different targets gained | Net certificate deficit | Abandonments with a remaining logged certificate |
|---|---:|---:|---:|---:|
| 256 | 12 | 8 | 4 | 2 |
| 1,024 | 15 | 7 | 8 | 2 |
| 4,096 | 12 | 7 | 5 | 4 |

At 256, the 12 missed events comprised five never-attempted targets, six targets
receiving unsuccessful tool/direction choices, and one abandoned target. At
4,096 those counts were three, six, and three. The final column above includes
all solvable abandonments, including targets the baseline did not itself reach.
These categories identify opportunities, not a causal decomposition of net loss.

## Timing and budget-enforcement problem

The controller deducts elapsed planning time **after** `choose()` returns. POMCP
does not check a wall-clock deadline inside its simulation loop. Consequently,
a fixed-size search can exceed the remaining budget before any tool is dispatched.
The controller clamps its recorded spent budget, but this does not undo the actual
planning overrun. The planner/controller were deliberately left unchanged for
this diagnostic comparison.

| Nominal checking + planning allowance | Simulations | Mean certified | Mean planning wall time | Mean actual planning/tool overrun |
|---|---:|---:|---:|---:|
| 5 s | 256 | 1.4 | 4.38 s | 0.06 s |
| 5 s | 1,024 | 0.2 | 6.10 s | 1.26 s |
| 5 s | 4,096 | 0.0 | 11.06 s | 6.06 s |
| 15 s | 256 | 6.6 | 8.61 s | 0.00 s |
| 15 s | 1,024 | 1.2 | 15.75 s | 1.49 s |
| 15 s | 4,096 | 0.6 | 24.49 s | 9.66 s |

The frozen and belief-greedy baselines certified all seven reachable targets under
both allowances. Every 4,096-simulation five-second episode exhausted its allowance
while thinking and executed zero tool calls. Under the 15-second allowance, it
executed one call per episode on average. Maximum overrun was 13.98 seconds.
Thus these columns are **nominal-budget replays, not strict-deadline benchmarks**.
This is separate from the earlier Lean library-loading timeout; no Lean process
was involved in this sweep. Times include recorded warm verification costs plus
newly measured planning wall time, not end-to-end live proof execution.

## What to change next

1. Enforce a planning deadline inside search, returning the best current action
   while reserving time for a tool call. This is needed before calling a seconds
   budget a hard end-to-end budget.
2. Improve tool applicability/difficulty features and gather more training data
   (for example, distinguish modular from linear arithmetic). Revisit whether a
   failure of one tactic should lower confidence in every other tactic so much.
3. Audit abandonment and test horizon/rollout changes separately. More simulations
   left these approximations fixed, so the sweep cannot prove the model alone
   caused every bad choice. Do not tune all of them against these same eight
   statements and then call that a held-out improvement.
4. Keep both strong greedy baselines. After calibration, test larger, fresh
   statement sets and genuinely informative proof-generation actions.

## Evidence, reproduction, and limits

```bash
PYTHONPATH=src python3 scripts/pomcp_diagnostics.py
PYTHONPATH=src python3 scripts/summarize_pomcp_diagnostics.py
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

Use the existing `cs238` conda environment. The sweep requires saved training and
POMDP pilot logs, runs 45 serial jobs, and resumes completed jobs only when the
configuration fingerprint matches. An interleaved deterministic schedule reduces
run-order timing bias. The same five seeds mean the same initial ordering and RNG
seed; later simulated worlds diverge as different search efforts consume random
draws and choose different actions.

Files:

- `docs/pomcp_diagnostics_results.json`: aggregate metrics, paired counts, loss
  classifications, and the model-prediction example, kept in the repository.
- `results/pomcp_diagnostics/manifest.json`: model/data/source checksums and fixed settings.
- `results/pomcp_diagnostics/jobs/*.json`: all 45 episodes, per-decision CPU/wall
  clocks, root values/visits, same-history alternatives, and losses/gains.
- `results/pomcp_diagnostics/prediction_audit.json`: initial model forecasts and
  post-hoc real outcomes for all 64 available test actions.
- `results/pomcp_diagnostics/search_effort.png` and `nominal_time_budgets.png`: plots.

All 48 Python tests passed, including diagnostic checks for parameter invariance,
overrun accounting, censored costs, and missed-versus-gained target accounting.
No new mathematical outcomes, training data, or API calls were generated. The
[recorded logs](../results/pomcp_diagnostics/) are included in the repository. The
Workbook cohort was not re-swept because
its existing action table has no certificates under any policy; this study targets
the controlled-set performance gap. Five seeds, one outcome/cost per deterministic
action, and a narrow related statement set limit generalization. This is evidence
against increasing simulations alone as a fix here, not a general rejection of
POMCP or proof-search planning.
