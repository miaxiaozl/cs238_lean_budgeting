# Search-action comparison — 2026-11-15

The later [combined-variant comparison](search_combined.md) adds expansion without
abandonment and reruns the full set with the same saved model and deadlines.
The historical measurements below are preserved.

## Controlled design

This experiment compares three planner variants against the same uniform,
fixed cost-aware greedy, and statement-belief greedy baselines:

1. **Current:** full action set, including abandonment.
2. **No abandonment:** same planner with only abandonment removed; stop remains.
3. **Gradual expansion:** retains abandonment and stop, but initially admits two
   tool actions, the highest-scoring prove and disprove choices. The number grows
   as `ceil(2*sqrt(node_visits+1))`, capped by available tool actions. Other tool
   choices enter in belief-score order. Every history node widens independently.
   Greedy rollouts still use the full action set. No sampled hidden truth enters
   the action ranking.

The expansion variant intentionally retains abandonment. This isolates widening
from removing abandonment, rather than changing both at once. A combination of
the two modifications is not evaluated here. The two direction anchors preserve
the ability to try either proof direction within the initial shortlist.

All planners share the exact previous 32-target, feature-based model, six-step
search horizon, exploration constant 1, simulation cap 256, and planning limits:
100 ms per decision, at most 10% of remaining seconds budget, with a predicted
tool-cost reserve. Every variant uses the same greedy fallback conditions.
Widening applies those conditions to admitted tool actions. This changes the
frequency of falling back as part of the widening treatment, rather than holding
fallback frequency fixed.

The script verifies SHA-256 hashes of model code and training/outcome logs against
the preceding experiment, checks fitted metadata, snapshots the fitted model,
and verifies it is unchanged after evaluation. No model, data, or widening
parameter was tuned during this comparison. Parameters were set before running.

There are 240 serial episodes: two cohorts, four budgets (8/12 calls and 5/15
seconds), six methods, and five paired seeds (0–4). Target order is paired across
methods, with method execution order shuffled reproducibly within each seed to
reduce timing-order bias. Equal seed does not imply identical future random
draws after variants diverge; this is not a common-random-world experiment.

The cohorts reuse the original eight development statements and the previously
evaluated twelve validation statements. **Neither is a new holdout in this run.**
Certificate ceilings with the recorded tools are respectively 7 and 11. Seconds
measure recorded warm Lean checking cost plus actual policy time, excluding the
79.07-second shared cold startup. These are replay measurements, not live
end-to-end deadlines. Machine load can change completed simulations and choices.

## Results

Neither modification beats the strongest baseline. Removing abandonment yields
small, inconsistent improvements. This gradual-expansion variant performs worse
on the reused twelve-statement validation cohort, including at 15 seconds.

Mean distinct statements certified over five seeds on the reused validation set:

| Policy | 8 calls | 12 calls | 5 seconds | 15 seconds |
|---|---:|---:|---:|---:|
| Uniform | 1.0 | 2.0 | 5.4 | 11.0 |
| Fixed cost-aware greedy | **8.0** | **11.0** | **11.0** | **11.0** |
| Statement-belief greedy | 6.4 | 7.0 | **11.0** | **11.0** |
| Current POMCP | 6.4 | 7.4 | 8.4 | **11.0** |
| POMCP without abandonment | 6.4 | 7.8 | 8.6 | **11.0** |
| POMCP with gradual expansion | 5.0 | 6.4 | 7.0 | 9.6 |

No-abandonment versus current at eight calls won two seeds, tied one, and lost
two. At twelve calls it won two, tied two, and lost one. At five seconds it won
one and tied four. This is not evidence of a robust planning improvement.
Gradual expansion lost four seeds and tied one at both eight calls and five
seconds; at fifteen seconds it lost all five. No uncertainty claim about a wider
population is justified by five runs on these same related arithmetic examples.

The reused development cohort shows a similar absence of a clear winner:

| Policy | 8 calls | 12 calls | 5 seconds | 15 seconds |
|---|---:|---:|---:|---:|
| Uniform | 1.0 | 2.0 | 6.0 | 7.0 |
| Fixed cost-aware greedy | 5.0 | 7.0 | 7.0 | 7.0 |
| Statement-belief greedy | 5.0 | 7.0 | 7.0 | 7.0 |
| Current POMCP | 5.6 | 6.2 | 6.8 | 7.0 |
| Without abandonment | 5.2 | 6.8 | 7.0 | 7.0 |
| Gradual expansion | 5.4 | 6.6 | 6.2 | 6.4 |

## What the recorded decisions show

On the reused validation cohort, eight-call episodes had:

| Planner | Policy time/episode | Completed simulations/decision | Admitted tool choices/decision | Greedy fallback share | Wrong-direction calls/episode | Solvable targets abandoned/episode |
|---|---:|---:|---:|---:|---:|---:|
| Current | 0.866 s | 79.2 | 66.5 | 63.6% | 1.2 | 0.6 |
| Without abandonment | 0.794 s | 71.0 | 68.9 | 67.5% | 0.6 | 0.0 |
| Gradual expansion | 1.048 s | 66.9 | 14.5 | 16.3% | 1.6 | 1.8 |

The fixed baseline took about 0.0009 seconds per eight-call episode; belief
greedy took about 0.0027 seconds. All 120 seconds-budget episodes reported zero
overrun. The model snapshot remained byte-identical throughout evaluation.

Expansion substantially reduces the admitted tool choices and fallback rate.
However, more reliance on search did not improve actions: direction errors and
solvable abandonments both increased at eight calls. It also made more control
decisions, so the same per-decision time allowance can produce greater total
policy time. This does not contradict holding the deadline policy fixed.

In validation seed 1 at eight calls, gradual expansion certified only three
statements. It abandoned five solvable targets, tried disproving the true linear
inequality `revision_validation_07`, and tried proving false closed statements
`revision_validation_11` and `revision_validation_08`. It never fell back to
greedy. Current POMCP certified seven in that seed and used the greedy fallback
for seven of its eight choices.

This is evidence that the current safety fallback contributes substantially to
performance. It does not prove that fallback frequency alone causes the whole
gap: widening also changes the admitted alternatives, simulation allocation,
and downstream trajectories. All abandon actions remain available even when
few tool actions are admitted, another limitation of this particular widening
design. We did not test alternative schedules or tune away this negative result.

## Implications

Removing abandonment is a reasonable simplification of this action model, but
does not resolve its performance gap. Do not adopt this widening schedule as a
performance improvement. Defaults remain unchanged after the comparison.

The next controlled tests could combine widening with no abandonment and compare
that against each alone, or require stronger evidence before search overrides
the greedy action. Those are untested proposals. A stronger comparison should
also include an attempt-budget greedy baseline that ranks success probability
without dividing by time: the existing fixed baseline intentionally remains the
historical success-per-cost rule even under call budgets. A separately collected
holdout would then be needed to assess generalization beyond the examples we
have repeatedly inspected.

Timing-sensitive current-POMCP scores differ slightly from the preceding run
(e.g., 6.4 versus 6.0 at eight calls) because deadlines change how many simulations
finish. With the clock limit disabled, the updated default planner matched the
saved pre-experiment planner's selected action and full root visit/value
statistics for a five-seed deterministic check. Model and data hashes also match
the preceding experiment. Thus changes in timed results should not be interpreted
as changes in the trained model.

## Evidence and reproduction

```bash
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python -m unittest discover -s tests -q
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/search_ablation.py
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/summarize_search_ablation.py
```

The benchmark refuses to overwrite a completed experiment. Preserve or relocate
the existing `results/search_ablation/` before a separate rerun. Baselines and
previous experiments are unchanged; default planner options retain full-action
search with abandonment. New variants are selected explicitly.

The [aggregate JSON](search_ablation_results.json) contains per-seed results,
paired differences, planning time, completed simulations, admitted-action counts,
fallback rates, direction errors, abandonments, and model/source hashes. Local
`results/search_ablation/episodes.json` preserves full search and belief traces;
`model.pkl` is the recorded model snapshot, and `previous_source/pomcp.py` preserves
the pre-experiment planner.

All 60 tests passed, including new checks that disabling abandonment preserves
other actions, expansion produces nested growing sets with both directions,
rollouts remain unchanged, and default full-action behavior is preserved.

Direction errors are counted only on observed attempts where some logged action
certified the statement or its negation. An abandoned-solvable statement has an
available certificate somewhere in the fixed outcome table. Those diagnostic
labels are used after evaluation and never supplied to the policy.
