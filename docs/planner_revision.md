# Deadline and tool-applicability revision — 2026-11-15

The planning-budget bug is fixed in the tested replay setting. Better tool
estimates improve prediction scores and some development results, but the revised
POMCP policy still loses to the fixed greedy baseline on the fresh validation
set. This is useful negative evidence: correcting the budget and one model blind
spot does not by itself make lookahead worthwhile.

## What changed

`POMCPPolicy.choose` now checks a wall-clock deadline inside recursive search,
rollouts, and action enumeration. The default search allowance is at most 100 ms
per decision. With a seconds budget, it is also at most 10% of the remaining
budget, and leaves time for the quick greedy action's empirical 80th-percentile
training cost plus a 2 ms guard. Incomplete simulation paths are not backed up.
When search has not explored every root tool action, or all sampled values are
zero, the policy uses its belief-greedy fallback. A zero sampled reward is no
longer treated as a sufficient reason to stop.

The controller charges actual choice and belief-update time. It reports overruns
instead of clamping away excess thinking time, and never starts another tool
after thinking has exhausted the budget. This is a cooperative Python deadline,
not a hard real-time guarantee: indivisible operations and operating-system
scheduling can still cause overshoot. All 160 seconds-budget episodes in this
comparison reported zero episode overrun. A regression test deliberately uses a
slow policy and verifies that an overrun is exposed and no tool is executed.

Tool applicability now uses observable syntax: remainders, polynomial arithmetic,
special functions, and a residual linear/other class, in addition to the existing
type and quantified/closed grouping. Success counts come only from training
certificates, conditional on the correct direction. Sparse feature cells shrink
toward coarse estimates with four pseudo-observations. There is no hard-coded
instruction to choose a particular tool. The failure-likelihood cache now also
distinguishes effective tool offsets, so one feature family cannot contaminate
another's belief update.

Additional training exposed another estimator problem: two targets remained
unresolved, causing the old fitter to discard all known truth information and
reset the truth prior to 0.5. The revision retains the 30 certified labels out of
32 training targets (21 true, 9 false). The two unknown labels imply smoothed
finite-training prevalence bounds of [0.6471, 0.7059]; their midpoint, 0.6765,
initializes truth beliefs. These are identification bounds, not statistical
credible intervals or a population guarantee. Unknown labels are never assigned
individual truth values and remain excluded from conditional success fitting.

## Data and controls

We collected 224 new real Lean tool results: 16 additional training targets and
12 fresh validation targets, each with four tools in both directions. There were
54 certified action outcomes, 170 failed outcomes, and no timeouts. Statements,
actions, limits, and intended audit labels were declared before collection.
Intended labels were used to audit certificates, not to fit unresolved truths.

All methods use the same extended training set: 32 targets and 256 logged action
outcomes. The coarse and feature POMDP models differ only in the applicability
feature layer; they share costs, feedback fitting, and truth initialization.
The fixed greedy baseline is trained on the same logs. The old eight test targets
are explicitly a development set, since earlier decisions were inspected there.
The 12 fresh targets are related arithmetic examples with different expressions
and constants; they are not a family-disjoint or broad Workbook evaluation.

The final comparison contains 320 serial replay episodes: five seeds, two
cohorts, four budgets, and eight policies. Outcomes and warm checking durations
are fixed from real Lean logs; real policy time is added to seconds budgets.
The POMCP simulator sees only its training-fitted model and current beliefs,
never the future validation outcome table. Model parameters were frozen for the
final sweep. The first development-only sweep was stopped to fix the partial-
label prior before any fresh-validation episode; its partial summary is archived
under `results/planner_revision/summary_before_prevalence_fix.partial.json`.
No parameter changes followed fresh validation results. No model API calls were
made.

## Fresh validation results

Entries are mean distinct statements certified across seeds 0–4. At most 11 of
the 12 targets are solvable with the logged tools; the remaining target,
`∀ x : ℝ, 0 ≤ x * (x - 2) + 1`, received no certificate in either direction.

| Policy | 8 calls | 12 calls | 5 seconds | 15 seconds |
|---|---:|---:|---:|---:|
| Uniform | 1.0 | 2.0 | 5.4 | 11.0 |
| Fixed greedy, success per estimated cost | **8.0** | **11.0** | **11.0** | 11.0 |
| Belief greedy, coarse model | 6.4 | 7.0 | **11.0** | 11.0 |
| Belief greedy, feature model | 6.4 | 7.0 | **11.0** | 11.0 |
| POMCP coarse, cap 256 | 5.2 | 8.4 | 8.2 | 11.0 |
| POMCP feature, cap 256 | 6.0 | 7.0 | 8.2 | 11.0 |
| POMCP feature, cap 1,024 | 6.0 | 8.0 | 8.2 | 11.0 |
| POMCP feature, cap 4,096 | 5.8 | 7.4 | 8.6 | 11.0 |

These are simulation **caps**, not completed search counts. The deadline often
interrupts search. Exact traces can change with machine load because the number
of simulations completed before the deadline changes.

| Feature POMCP simulation cap | Planning/update time per 8-call episode | Mean completed simulations per decision | Greedy fallback share |
|---|---:|---:|---:|
| 256 | 0.827 s | 87.0 | 59.5% |
| 1,024 | 0.864 s | 99.9 | 58.1% |
| 4,096 | 0.864 s | 100.3 | 58.1% |

The fixed greedy baseline used about 0.0006 seconds per eight-call episode.
Feature POMCP used 1.73–1.77 seconds thinking in a five-second episode, leaving
less time to check proofs. The deadline prevents runaway search, but increasing
the simulation cap does not provide proportionally more computation. This
hybrid policy often acts through its greedy fallback, so its successes cannot be
credited entirely to lookahead.

In development, feature POMCP reached 5.6/8 at eight calls for all three caps,
versus 4.8 for revised coarse POMCP and 5.0 for the fixed baseline. That advantage
did not transfer to fresh validation. The historical 47.62-second figure for
4,096 simulations came from full uncapped search and the original model; the
new shorter time is achieved by doing less search, not by computing the same
4,096 simulations faster.

## Did the estimates improve?

For the previously identified blind spot `∀ n : ℕ, (4*n+3)%4=3`, the initial
unconditional predictions are now:

| Proving tool | Original 16-target model | Coarse, 32 targets | Feature, same 32 targets | Logged outcome |
|---|---:|---:|---:|---|
| norm_num | 34.2% | 31.0% | 33.3% | failed |
| omega | 44.4% | 56.4% | **60.7%** | certified |
| linarith | 44.4% | 35.6% | **23.6%** | failed |
| nlinarith | 44.4% | 35.6% | **23.6%** | failed |

Added training helps on its own; the feature layer further separates the tools.
On all 96 fresh validation action outcomes, initial-prediction mean squared
probability error (Brier score, lower is better) falls from 0.1724 for coarse32
to 0.1637 for feature32; log loss falls from 0.5103 to 0.4888. This descriptive
check has only 12 correlated targets and one outcome per tool/direction. It does
not establish calibration on a larger population. Improved predictions also did
not consistently improve final certificate counts.

## Remaining losing decisions and next work

POMCP still makes unhelpful direction choices and abandonments. In fresh seed 0
at eight calls, feature POMCP tried to prove `7*8=55`, failed, then disproved it;
the fixed baseline disproved it directly. POMCP also abandoned the solvable
linear statement `∀ x : ℝ, x ≤ -2 → 3*x ≤ -6`. Its result was seven certificates
versus the baseline's eight. The shared truth prior and finite-horizon search
remain imperfect, even after tool applicability improves.

The next experiment should test a much larger, separately held-out collection
with both true and false statements, and measure whether statement-specific
truth predictions improve direction choices. Another controlled ablation should
test candidate pruning/tree reuse and restricted abandonment, to reduce the
large root action space and repeated search. These are proposals, not changes
already validated. More simulations alone remain unsupported by this pilot.

## Reproduction and evidence

```bash
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/planner_revision.py --collect-only
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/planner_revision.py --evaluate-only
/opt/miniconda3/envs/cs238/bin/python scripts/summarize_planner_revision.py
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python -m unittest discover -s tests -q
```

The aggregate [results JSON](planner_revision_results.json) contains every cohort/
budget/method summary, counts by seed, prediction scores, model settings, and
source/data SHA-256 hashes. The detailed evidence is in
`results/planner_revision/{attempts.jsonl,collection_manifest.json,evaluation_config.json,episodes.json,summary.json}`.
Original source snapshots are preserved in `results/planner_revision/previous_source/`.

Timing excludes shared setup: the new collection's measured initial Lean/import
startup was **79.07 seconds**, recorded separately. Thus a five-second result is
a warm checking-plus-policy budget, not five seconds from a cold launch. Live
seconds-budget enforcement remains unsupported; the live backend accepts call
budgets only. Validation finished with **56 passing tests**, including deadline,
honest overrun accounting, feature fitting, feature-specific likelihood caching,
and partially observed truth-prior regressions.
