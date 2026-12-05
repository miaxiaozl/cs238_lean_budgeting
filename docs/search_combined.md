# Combined gradual expansion and no abandonment — 2026-11-16

## Design

This run adds the combined variant to the preceding search-action comparison.
All four POMCP variants and all three baselines are rerun together; earlier
scores are not substituted into the comparison.

- **Current:** full tool-action set, abandonment and stopping available.
- **No abandonment:** full tool-action set and stopping available.
- **Gradual expansion:** progressively admits tool actions, with abandonment and
  stopping available.
- **Combined:** the identical gradual-expansion schedule, with abandonment
  disabled and stopping still available.
- **Baselines:** uniform, fixed cost-aware greedy, and statement-belief greedy.

The expansion schedule begins with two tool choices, preserving the highest
belief-score prove and disprove choices, then grows as
`ceil(2*sqrt(node_visits+1))`, capped at the number of available actions. It
operates independently at each history node. Greedy rollouts and fallback
conditions are unchanged. All variants use a simulation cap of 256, a six-step
search horizon, exploration constant 1, and a 100 ms per-decision planning limit.
In seconds mode, planning is further limited to 10% of remaining budget and
reserves a predicted tool duration. Identical limits do not imply identical
actual computation or total episode planning time.

The run uses the previous experiment's saved feature-based model, trained on
32 statements (256 action outcomes). The saved snapshot's file hash is verified,
its parameters are checked against a fresh fit from the unchanged training logs,
and planner/model/controller source hashes are checked against the preceding
experiment. A snapshot is saved again and checked for byte equality at the end.
Beliefs update within episodes, but fitted model parameters are not changed.

An initial preflight stopped before any episode because fresh-fit pickle bytes
were not identical across processes. Dictionary insertion order can change
serialization without changing parameter values. The experiment now checks a
canonical parameter hash and loads the verified old snapshot directly. This
was an integrity-check correction, not a model change; no results preceded it.

There are 280 serial episodes: seven methods, two cohorts, four budgets (8 and
12 calls; 5 and 15 seconds), and five seeds (0–4). Target order is paired across
methods, and method execution order is reproducibly shuffled within each seed.
Different policies consume random draws differently after their choices diverge;
this is not a common-random-world comparison. No schedule or model parameter is
tuned during the run.

The same eight development and twelve previously evaluated validation statements
are reused, with certificate ceilings 7 and 11. Neither cohort is a fresh holdout.
Replay uses real logged Lean outcomes and warm checking durations plus actual
policy time. The separate 79.07-second cold Lean startup is excluded. This is
not live end-to-end deadline validation. No new Lean or model API calls are made.

## Results

Combining the changes does not produce a consistent advantage over current POMCP
or close the gap to the fixed greedy baseline. It prevents widening's permanent
abandonments, recovering its long-budget certificate ceiling, but wrong-direction
and unsuccessful tool attempts still consume calls.

Mean distinct statements certified across five seeds on the reused twelve-target
validation cohort (11 reachable with the logged tools):

| Method | 8 calls | 12 calls | 5 seconds | 15 seconds |
|---|---:|---:|---:|---:|
| Uniform | 1.0 | 2.0 | 5.4 | 11.0 |
| Fixed cost-aware greedy | **8.0** | **11.0** | **11.0** | **11.0** |
| Statement-belief greedy | 6.4 | 7.0 | **11.0** | **11.0** |
| Current POMCP | 6.0 | 8.2 | 8.4 | **11.0** |
| No abandonment | 6.2 | 7.8 | 8.6 | **11.0** |
| Gradual expansion | 4.8 | 7.6 | 8.4 | 8.8 |
| Combined | 5.6 | 7.2 | 8.6 | **11.0** |

Combined versus current, paired wins/ties/losses over five seeds:

| Budget | Combined counts, seeds 0–4 | Current counts, seeds 0–4 | Wins / ties / losses |
|---|---|---|---|
| 8 calls | 6, 6, 3, 6, 7 | 5, 6, 6, 6, 7 | 1 / 3 / 1 |
| 12 calls | 8, 8, 6, 7, 7 | 9, 7, 9, 8, 8 | 1 / 0 / 4 |
| 5 seconds | 9, 10, 7, 8, 9 | 9, 9, 8, 8, 8 | 2 / 2 / 1 |
| 15 seconds | 11, 11, 11, 11, 11 | 11, 11, 11, 11, 11 | 0 / 5 / 0 |

The five-second difference is only one additional certificate summed over all
five seeds, and is not persuasive evidence of a general improvement. Compared
with no-abandonment alone, combined is lower at both call budgets and ties its
mean at both seconds budgets. Compared with expansion alone, it gains at eight
calls and both seconds budgets, but is lower at twelve calls. No parameters were
retuned in response to these outcomes.

The reused eight-target development cohort (seven reachable) is also mixed:

| Method | 8 calls | 12 calls | 5 seconds | 15 seconds |
|---|---:|---:|---:|---:|
| Uniform | 1.0 | 2.0 | 6.0 | 7.0 |
| Fixed cost-aware greedy | 5.0 | 7.0 | 7.0 | 7.0 |
| Statement-belief greedy | 5.0 | 7.0 | 7.0 | 7.0 |
| Current POMCP | 5.0 | 6.6 | 7.0 | 7.0 |
| No abandonment | 5.2 | 6.4 | 7.0 | 7.0 |
| Gradual expansion | 4.8 | 6.2 | 6.6 | 6.8 |
| Combined | 4.6 | 6.4 | 7.0 | 7.0 |

## Planning time and remaining mistakes

Reused validation eight-call episodes:

| Planner | Policy time per episode | Completed simulations per decision | Admitted tool choices per decision | Greedy fallback share | Wrong-direction calls per episode | Solvable statements abandoned per episode |
|---|---:|---:|---:|---:|---:|---:|
| Current | 0.819 s | 62.6 | 69.0 | 70.7% | 1.2 | 0.2 |
| No abandonment | 0.802 s | 58.6 | 69.8 | 72.5% | 0.8 | 0.0 |
| Expansion | 0.974 s | 62.8 | 14.8 | 27.1% | 1.4 | 1.4 |
| Combined | 0.801 s | 57.4 | 13.5 | 30.0% | 1.6 | 0.0 |

The combined variant reduces admitted actions and prevents abandonments, but
still makes more wrong-direction attempts than current POMCP at eight calls.
It also relies less on the stronger greedy fallback. These observations support
remaining model/search mismatch as a concern; they do not isolate a single cause
of the full performance gap.

In seed 2 at eight calls, combined certified three statements versus current's
six. It tried proving three false closed statements (`revision_validation_08`,
`10`, and `09`), and used two calls on the unresolved shifted-square inequality
`revision_validation_04`. Thus eliminating abandonment did not prevent wasting
the call budget. The unresolved statement is excluded from the wrong-direction
diagnostic; its failure alone is not a truth label.

At five seconds, mean total policy time was 1.803 s for current POMCP, 1.771 s
without abandonment, 1.724 s with expansion, and 1.691 s for combined. The fixed
baseline used about 0.0014 s and belief greedy 0.0193 s. At fifteen seconds,
combined used 2.740 s of policy time versus current's 3.024 s. All **140** timed
episodes reported zero overrun, and the saved model remained unchanged.

The policy-time advantage at five seconds is small and does not remove the large
gap to inexpensive greedy decisions. Completed simulation counts are far below
the cap in short-budget episodes; cap 256 does not mean 256 simulations actually
finished. The current planner's scores differ from prior timed runs because
machine load and deadline interruption alter completed simulations, even when
the model and seeds are identical. Only contemporaneous results are compared
in the tables above.

## Decision

Do not switch defaults to combined on the strength of these results. It repairs
the expansion-only variant's irreversible abandonments but has no consistent
certificate advantage over current POMCP or no-abandonment alone. The fixed
baseline remains the strongest practical choice on these examples.

A next controlled experiment could require stronger search evidence before
overriding greedy, with full decision traces to distinguish biased predictions
from noisy action values. Larger independently held-out examples and better
statement-specific truth estimates remain necessary before claiming broader
benefit. Those changes are proposals, not results from this run.

## Evidence and reproduction

```bash
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/search_ablation.py --include-combined --output-dir results/search_combined
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/summarize_search_ablation.py --output-dir results/search_combined
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python -m unittest discover -s tests -q
```

The runner refuses to overwrite partial or completed episodes; a separate rerun
requires a new output directory. [Aggregate results](search_combined_results.json)
include per-seed counts, paired differences against current POMCP, action-error
diagnostics, planning time, simulations, and fallback rates. Detailed local
evidence is in `results/search_combined/{manifest.json,model.pkl,episodes.json,summary.json}`.
Episode logs preserve full root-search statistics and belief updates. All previous
experiment outputs remain intact. Default planner behavior is unchanged.

Direction-error diagnostics use only targets with a certificate somewhere in the
fixed outcome table and count only observed attempts; unresolved truth is excluded.
An abandoned-solvable target has a certificate in that same table. These audit
labels are never given to the policy.

Validation finished with **63 passing tests**, compilation checks, and
`git diff --check`. New tests exercise the combined action set and actual
shortlist search, and verify that parameter integrity checks ignore dictionary
insertion order. The experiment itself asserts the combined variant never
abandons a statement and that both variant switches were active in every search.
