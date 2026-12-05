# Offline data and online adaptation comparison — 2026-11-16

## Questions and matched controls

The experiment asks whether online adaptation helps with no prior tool logs,
eight training statements, or all 32 training statements. It includes matched
controls so that updating estimates can be separated from changing the model
or the action-selection algorithm.

| Policy | Starting model | What updates during evaluation | Action selection |
|---|---|---|---|
| Uniform | No learned ranking | No estimates | Fixed round-robin |
| Tool-rate frozen greedy | Success counts and mean costs per type/shape, tool, direction | Nothing | Greedy |
| Tool-rate online greedy | Exactly the same initialization as tool-rate frozen | Chosen arm's success/failure counts and runtime, shared across its group | Same greedy rule |
| Tool-rate Thompson | Exactly the same initialization as tool-rate frozen | Same shared-arm updates as online greedy | Samples success probability; uses mean runtime |
| Statement-model frozen greedy | Training-fitted latent truth/difficulty model | Nothing | Greedy |
| Statement-model updating greedy | Exactly the same initialization as statement-model frozen | Truth/difficulty beliefs for the attempted statement | Same greedy rule |
| POMCP | Same latent model and beliefs as the two statement-model policies | Same statement-specific updates | Multi-step simulation search |

The primary test of shared online learning is **tool online greedy minus tool
frozen greedy**. Thompson versus online greedy tests the additional effect of
randomized choices. Statement updating minus statement frozen isolates filtering
about the attempted statement. POMCP versus statement updating tests the effect
of lookahead. POMCP does not learn shared tool-model parameters online in this
experiment; all-zero-data POMCP still keeps its generic tool model fixed.

Every method is allowed the same raw logs within a paired block. Different model
families encode different assumptions, so cross-family contrasts are not pure
learning ablations. Only the matched frozen/updating pairs have identical
numerical initial estimates. Uniform ignores the available training data.

## Information and budget controls

- **None:** zero training targets and zero calibration attempts outside the
  deployment budget.
- **Small:** eight whole targets sampled uniformly from the 32 training targets
  with `Random(1000+seed)`, without looking at their outcome labels. Each selected
  target contributes all eight recorded tool/direction attempts (64 attempts).
- **All:** all 32 training targets, 256 attempts.

Five seeds (0–4) give five small training subsets. All methods use the same subset
within a seed; sampling, target-order, and planner variability are not separately
estimated in this small study. Training and evaluation target IDs are disjoint.
No train/test reassignment or additional model tuning occurs.

Zero data does not mean zero assumptions. Tool-rate policies use Beta(1,1)
success priors and one 50 ms mean-cost pseudo-observation for every unseen arm.
The statement model uses truth probability 0.5 and a uniform conditional-success
grid, giving initial unconditional action success 0.25; its unseen cost is 50 ms.
These are generic hand-set priors, not measured knowledge about any tool. The
two model families therefore differ even in the zero-data condition.

Call-budget policies rank success probability; seconds-budget policies rank
success per estimated mean duration. This corrects the earlier historical fixed
baseline's use of success/time even under call budgets. Accordingly, this is a
new matched comparator, not an exact rerun of that historical baseline.

All methods receive the same target and tool/direction order within a seed.
Tool/direction order is shuffled with `Random(2000+seed)` to reduce reliance on a
particular hand-set cold-start tie order. POMCP's prior-ordered expansion and
greedy ties use this same action order. Jobs across methods and data regimes are
interleaved in a reproducible shuffled order. All online knowledge resets between
episodes; only observations revealed during that episode can change its policy.

There are 840 serial replay episodes: three data levels, seven methods, two
cohorts, four budgets (8/12 calls and 5/15 seconds), and five seeds. POMCP uses the
current default action structure with abandonment, cap 256 simulations, depth 6,
100 ms per-decision maximum, at most 10% of remaining seconds budget, and the
previous predicted tool-time reserve. All choice and update time is charged in
seconds mode. Call budgets charge every observed attempt equally and report
policy time separately. Budget-cutoff outcomes are hidden and never update an
online learner.

Deployment budgets are equal **within** a data regime. Historical data is not
free: small uses 64 attempts and 9.24–15.03 seconds of recorded warm checking
(11.85 seconds mean); all uses 256 attempts and 46.44 seconds. These offline costs
are reported separately and are not subtracted from deployment budgets. They
exclude startup, statement validation, data processing, and model fitting. This
design estimates the value of already acquired experience; it does not establish
which regime is best at a fixed total training-plus-deployment cost. A cold-start
online agent gets no uncharged calibration phase.

The existing eight development and twelve reused validation statements have
reachable-certificate ceilings of 7 and 11. Neither cohort is a fresh holdout.
In particular, the validation set's four closed arithmetic statements are false,
while its seven certified quantified statements are true. This regularity can
help group-level online learners as well as pretrained policies; it is a reason
to limit conclusions, not evidence of broad theorem-proving generalization.

Replay uses recorded real Lean outcomes and warm checking durations plus actual
policy time. The 79.07-second cold Lean startup is excluded and reported as shared
setup. No new Lean or model API calls are made. Prior results remain intact.

## Results

**Shared online learning helps most clearly when no offline data is available.**
With substantial training data its incremental benefit largely disappears on
these examples. Statement-specific filtering sometimes helps, but current POMCP
does not consistently improve on updating greedy and spends substantial budget
on planning. These are separate findings: a positive learning result is not
evidence that tree search or randomized exploration is necessary.

Reused validation cohort, mean certified statements out of 12 (11 reachable),
with **12 tool calls**:

| Method | No offline data | 8 training statements | All 32 |
|---|---:|---:|---:|
| Uniform | 2.8 | 2.8 | 2.8 |
| Tool-rate frozen greedy | 2.8 | 8.0 | 10.6 |
| Tool-rate online greedy | **5.0** | **9.2** | **10.8** |
| Tool-rate Thompson | 2.6 | 8.0 | 10.4 |
| Statement-model frozen greedy | 4.0 | 4.2 | 7.0 |
| Statement-model updating greedy | 4.2 | 6.0 | 7.8 |
| POMCP | 4.2 | 6.4 | 7.6 |

The matched online tool-rate improvement is +2.2 certificates with no data
(wins/ties/losses: 5/0/0), +1.2 with small data (2/3/0), and +0.2 with all data
(1/4/0). These differences keep initialization and action scoring fixed while
enabling updates from selected observations. With a call budget, mean runtime
does not enter scoring, so the gains specifically arise through learned success
rates and the resulting action sequences, not improved runtime estimates.

With a **five-second warm checking-plus-policy budget**:

| Method | No offline data | 8 training statements | All 32 |
|---|---:|---:|---:|
| Uniform | 5.2 | 5.2 | 5.2 |
| Tool-rate frozen greedy | 5.2 | **10.6** | **11.0** |
| Tool-rate online greedy | **7.8** | 10.4 | **11.0** |
| Tool-rate Thompson | 6.4 | 8.6 | **11.0** |
| Statement-model frozen greedy | 6.4 | 7.8 | 8.0 |
| Statement-model updating greedy | 6.6 | 7.8 | **11.0** |
| POMCP | 4.0 | 6.8 | 7.0 |

With no data, online tool-rate greedy improves by +2.6 certificates over its
frozen counterpart (3 wins, 2 ties, no losses). However, it loses 0.2 on average
with small data and ties at the ceiling with all data. Both success-rate and
runtime learning affect this seconds-budget contrast; their separate effects
have not been isolated.

Statement-specific filtering has its own benefit in some conditions: with all
training data at five seconds it raises certificates from 8 to 11 in every seed.
With small data at twelve calls it increases the mean from 4.2 to 6.0, winning
four seeds and losing one. It does not improve the mean in every setting: at
eight calls with all data it drops from 7.0 to 6.4. Updating under an imperfect
model can worsen decisions.

Thompson sampling is not consistently better than online greedy. At twelve
calls it scores lower in every data regime on reused validation. On development
with no data and eight calls, it scores 2.8 versus online greedy's 2.2, illustrating
the dependence on the panel and budget. We therefore have evidence for online
learning, but not a general benefit from this randomized exploration strategy.

Current POMCP keeps shared tool-model parameters frozen, including in the
zero-data regime. Its zero-data result is a test of statement-level filtering and
planning from a generic model, not a test of a planner that learns tool abilities
across statements. Compared with statement-updating greedy at twelve calls, its
means are equal with no data, +0.4 with small data, and -0.2 with all data. At five
seconds it loses in every regime. Mean POMCP policy times there are 1.464, 2.047,
and 1.760 seconds respectively, versus roughly 0.001 seconds for online tool-rate
greedy. This overhead is included in the five-second budget.

At fifteen seconds, all non-POMCP methods reach all 11 reachable validation
statements in every data regime. POMCP reaches 10.8 with no data and 11.0 with
small/all data. The long-budget comparison is consequently saturated.

On development with no data and eight calls, frozen tool-rate greedy scores 0.6,
online greedy 2.2, and Thompson 2.8. With all data frozen and online greedy both
score 6.0. At five seconds, zero-data online greedy reaches the ceiling of 7.0
versus frozen's 6.4; both reach 7.0 with small/all training. Full results for both
cohorts, all budgets, paired contrasts, and planning times are in the
[complete tables](learning_comparison_tables.md).

## Interpretation and limits

The earlier fixed baseline was strong partly because it had already learned
useful statistics offline. The cold-start matched control demonstrates that
collecting and using outcomes during execution can repay its cost on these
examples. More offline experience reduces the room for such gains.

This does not justify assuming arbitrary exploration will help: online greedy
learns from actions it already regards as promising, while Thompson deliberately
randomizes estimates. Nor does the result establish a POMCP advantage. A planner
that explicitly learns shared tool-model parameters remains future work.

The group-level regularity of this small reused dataset, chosen 50 ms initial
runtime assumption, and five seeds limit generalization. Small-set sampling and
policy randomness are paired but not separately replicated. No significance test
or population confidence claim is made. Statements should next be selected
independently, with true and false examples within each type/shape group, and
evaluated under multiple prior-cost assumptions. Those follow-ups are proposals,
not additional results from this run.

No comparison here ranks data regimes at an equal total lifetime compute cost:
all-data performance used 256 offline checks before deployment. That distinction
must remain visible in any report about the benefit of training.

## Reproduction and evidence

```bash
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/learning_comparison.py
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python scripts/summarize_learning_comparison.py
PYTHONPATH=src /opt/miniconda3/envs/cs238/bin/python -m unittest discover -s tests -q
```

The runner refuses to overwrite an existing episode log. Preserve the prior
`results/learning_comparison/` before rerunning. The aggregate
[results JSON](learning_comparison_results.json) includes all 168 summaries,
paired contrasts, subset IDs, fit metadata, offline costs, and source/data hashes.
Local `results/learning_comparison/episodes.jsonl` records every decision, search
trace, and statement-belief update. `manifest.json` is saved before evaluation.
Policies receive only selected outcomes; the future replay table and offline
truth labels are never passed to them. Parameter immutability checks prevent
online evidence from leaking into another policy's initialization.

Verification: **68 tests passed**, including equal initialization of matched
controls, shared online updates without mutation of training estimates, call-
versus-time scoring, generic zero-data priors, and censored outcomes not updating
the learner. The post-run audit verified 840 unique episodes, identical initial
model signatures per paired block, charged online updates, and source/data hashes.
All **420 timed episodes** reported zero budget overrun. Compilation and
`git diff --check` passed. Existing planner defaults and previous results remain
unchanged; the new comparison policies are in `src/lean_budgeting/learning.py`.
