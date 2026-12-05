# POMDP truth/difficulty model and planning pilot — 2026-11-15

## Outcome

The project now has a statement-specific Bayesian belief model and a root-sampled
POMCP planner, not just group-level tool statistics. It includes prove/disprove
actions, uncertain action costs, verified-certification reward, explicit stopping
and abandonment, and optional use of Lean failure categories. The implementation
is all Python; existing Lean workers supply actual observations.

The small real-Lean test does not demonstrate a planning advantage. At eight tool
calls, POMCP with error feedback averaged 4.2/8 targets certified, compared with
5.0 for both the frozen cost-aware and statement-belief greedy policies. A
separate synthetic information-value case confirms genuine lookahead behavior:
POMCP succeeded in 20/20 cases versus 10/20 for greedy. This synthetic result is
a software/model sanity check, not a mathematical proving benchmark result.

## Model and correspondence to the proposal

For every statement i the fixed hidden state is:

- truth z_i (true or false);
- a proof success propensity theta_i_prove, conditional on the statement being true;
- a disproof success propensity theta_i_disprove, conditional on it being false.

Each direction starts with a Beta-shaped prior approximated on 21 midpoint grid
values in (0,1). The implementation keeps two truth-hypothesis branches with
separate conditional difficulty weights, rather than collapsing uncertainty to a
single global tool rate. Every statement has its own posterior. Updating one
statement does not silently change the beliefs of other statements.

Tool ability is a training-fitted shift to the propensity's log-odds. Given a
valid direction, a tool succeeds with probability
`logistic(logit(theta) + tool_offset)`. In the wrong direction success probability
is zero. Truth and difficulty remain fixed within a simulated world; attempts
are conditionally stochastic. The real symbolic tools are deterministic, so
identical statement/tool/direction actions are not repeated in this pilot.

The observable state includes remaining budget, available/untried actions,
resolved targets, and abandoned targets. The reward is +1 per newly certified
statement. Resolved targets are removed. Abandonment removes the target's actions
without claiming anything about its truth. Stop terminates the episode. Costs
are drawn from empirical training-only duration samples; the remaining budget
decreases by the simulated cost. A budget cutoff reveals no full outcome.

### Bayesian update

Let q be the prior probability that the attempted direction is valid. On each
grid point j, let w_j be its conditional difficulty weight and L_j the likelihood
of the observed outcome under that valid direction. Let L_wrong be the likelihood
under the opposite truth hypothesis. Then:

```text
E_valid = sum_j w_j * L_j
q_new = q * E_valid / (q * E_valid + (1-q) * L_wrong)
w_new_j = w_j * L_j / E_valid
```

For a certificate, `L_j = success_probability_j` and `L_wrong = 0`.
For an unsuccessful attempt without structured feedback,
`L_j = 1-success_probability_j` and `L_wrong = 1`.
With feedback, multiply each failure likelihood by its learned error-category
likelihood, conditional on direction validity and a coarse difficulty bin.
Costs are independent of truth/difficulty in this first model, so their observed
values update the remaining budget but provide no extra truth evidence.

A proof failure can reduce both the probability of truth and the estimated
proof propensity conditional on truth. It is never a false label. Two opposite
direction failures can restore a balanced truth belief while making both
directions look harder. Only a real certificate marks a target resolved.

The filter is exact for the specified finite-grid model; the grid approximates
the proposed continuous Beta priors. Unit tests compare it with explicit joint
enumeration, including structured feedback. This is not a claim that these
probabilities are calibrated to real theorem difficulty.

### Training calibration

Only the original 128 training-action logs from 16 handwritten training targets
are used to fit priors, tool offsets, costs, and failure likelihoods. All 16 have
Lean-certified truth labels (10 true, 6 false). With Beta(1,1) smoothing, the shared
truth prior is 11/18 = 0.6111. If training labels are incomplete, the implementation
keeps a neutral truth prior instead of treating resolved-only prevalence as
representative. Unresolved truth is never guessed for conditional model fitting.

Difficulty priors have concentration 2 with a training-smoothed directional mean.
Tool offsets use smoothed conditional success rates relative to the group mean.
Failure categories use add-one smoothing. The difficulty category used during
feedback calibration is a coarse proxy from the target's observed valid-direction
success fraction. This calibration is intentionally small and provisional.
Numeric open-goal counts are not modeled yet.

## Planner

`src/lean_budgeting/pomcp.py` implements history-tree Monte Carlo search with UCT
selection and root sampling, following the structure of
[Silver and Veness, Monte-Carlo Planning in Large POMDPs (2010)](https://proceedings.neurips.cc/paper/2010/hash/edfbe1afcf9246bb0d40eb4d8027d90f-Abstract.html).
Instead of particle-filtering the real observations, it uses the exact finite-grid
filter above, then samples latent worlds from that posterior for planning.

At each real decision, the planner:

1. Samples a possible truth and two difficulty propensities for each statement.
2. Simulates action/outcome histories under the remaining budget. The sampled
   hidden state stays fixed within that simulation.
3. Updates simulated beliefs from each observation. Rollout action choices use
   those beliefs, never the sampled hidden truth directly.
4. Backs up future certification rewards through observation branches.
5. Selects the most-visited root action, then starts a fresh search at the next
   real observation. No test outcome table is passed into planning.

The pilot uses 256 simulations per decision, six-decision lookahead, UCT constant
1, and no candidate cap. Cost observations are grouped into log-scale bins for
history branching. This is bounded approximate planning, not an exact optimal
solution over the entire remaining budget. A finite search can abandon or stop
too early; these decisions and root values are logged. Planning computation is
charged to the seconds-budget comparisons, although the search's internal model
does not forecast the runtime of future planning itself.

## Tests and experiments

### Synthetic value-of-information test

There is one abstract hidden binary claim. A probe costs 1 and has essentially
zero immediate success probability, but its failure category reveals which of
two finishing actions is valid. Each finish costs 2. At a nominal resource budget
of 3, probe-then-finish has value 1; greedy finishing immediately has value 0.5.
The root-choice unit test checks this distinction directly. The 20-case episode
test uses a 3.5-second modeled allowance to accommodate actual Python decision
overhead as well as the synthetic costs. Half the hidden claims are true.

Result: POMCP 20/20, greedy 10/20. The probe was not supplied as an action with a
hand-coded information reward; the only reward was eventual certification.
Evidence: `results/pomdp_pilot/information_value_demo.json`.

### Fresh real Lean collection

Eight new handwritten targets and two additional Workbook targets were selected
before evaluation. The handwritten set still contains related elementary
arithmetic families; it is not a semantic-family-disjoint generalization test.
The Workbook targets are `workbook_4265` and `workbook_117827`, the next two test
entries after the prior pilot's four targets. They were not used in training.

The four symbolic tactics (`norm_num`, `omega`, `linarith`, `nlinarith`) were each
run in both directions with a five-second cap. All 80 actual actions completed:
15 accepted certificates and 65 failures, with no timeouts. These are action
counts. Seven of the eight handwritten targets are reachable with the logged
portfolio; neither Workbook target was certified.

Five common ordering/sampling seeds were used for replay. Means are across these
five replays, not five independent collections. Results for the handwritten set:

| Policy | 8 tool calls | 5 checking/planning seconds | 15 checking/planning seconds |
|---|---:|---:|---:|
| Uniform | 1.0 | 6.0 | 7.0 |
| Frozen cost-aware | 5.0 | 7.0 | 7.0 |
| Statement-belief greedy | 5.0 | 7.0 | 7.0 |
| Statement-belief Thompson | 4.8 | 7.0 | 7.0 |
| POMCP, pass/fail observations | 4.0 | 4.2 | 6.6 |
| POMCP, error-category observations | 4.2 | 4.0 | 6.6 |

All methods certified 0/2 Workbook statements at all tested budgets. The seconds
columns replay recorded warm verification durations plus measured policy-choice
wall time. They are not repeated end-to-end live wall-clock trials. Shared library
setup of 30.98 seconds is additional and equal for all policies. At the 5-second
budget, feedback POMCP spent about 3.30 seconds choosing actions; the baseline's
choice overhead was negligible. This is an important cost, not a free planner.

The structured-feedback increment is not established by this small comparison.
POMCP did not outperform the simpler baselines. Approximate search, provisional
model calibration, cheap deterministic tools, and limited informative feedback
are all relevant limitations; these results do not isolate a single cause.

**Subsequent diagnostic correction:** fixed-size searches do not enforce a
wall-clock deadline internally and can overrun the time allowance before returning
an action. The seconds columns above should be treated as nominal-budget replays,
not strict-deadline results. The later [fixed-model audit](pomcp_diagnostics.md)
measures actual overruns and compares 256, 1,024, and 4,096 simulations without
changing the model or planner. Its new wall-clock measurements are run-specific.

### Live dispatch

A separate real POMCP run on the first six new handwritten targets dispatched
eight worker calls, certified three targets, and abandoned one unresolved target.
The planner did not receive the replay table. Per-statement posteriors and root
search diagnostics were retained after every observed attempt.

For example, on `(19 : Nat) % 4 = 2`, two failed proof attempts moved the model's
truth belief from 0.611 to 0.338 to 0.202, while conditional proof propensity fell
from 0.685 to 0.518 to 0.405. A subsequent failed disproof raised the truth belief
to 0.449 and reduced disproof propensity. This target remained unresolved in
that live run. These are model beliefs, not verified truth labels.

## Reproduction and artifacts

Use the existing `cs238` conda environment. The old pilot supplies calibration
logs if they are not already available:

```bash
PYTHONPATH=src python3 scripts/allocation_pilot.py
PYTHONPATH=src python3 scripts/pomdp_pilot.py
PYTHONPATH=src python3 scripts/pomdp_pilot.py --evaluate-only
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

Use `--output-dir` to preserve separate configurations, `--simulations` to set
search effort, and `--seeds` to set replay repetitions. The default run collects
or resumes, evaluates, runs the live demo, and plots. `--evaluate-only` uses saved
data and performs no Lean calls. It still runs the synthetic planner check.
All 44 Python tests passed in `cs238` (Python 3.12.15).

Main files:

- `src/lean_budgeting/pomdp_model.py`: hidden-state model, grid belief filter,
  training-only calibration, stochastic-cost simulator.
- `src/lean_budgeting/pomcp.py`: belief greedy/Thompson comparators and POMCP search.
- `src/lean_budgeting/allocation.py`: budgeted execution and control actions.
- `scripts/pomdp_pilot.py`: complete experiment and plotting.
- `docs/pomdp_pilot_results.json`: aggregate results kept in the repository.

The [recorded artifacts](../results/pomdp_pilot/) include all real attempt logs,
training-fit parameters, initial beliefs, replay episodes, per-statement belief
trajectories, root search statistics, live logs, and `comparison.png` /
`belief_updates.png`. Intended handwritten labels are audit checks, not policy
inputs. Results are local; no model API calls or GitHub publication occurred.

## Remaining scope

This implements the core POMDP formulation and a POMCP planning policy, tested
with the existing symbolic actions. It does not complete the entire proposal:
LLM proof/disproof generation is still unconnected, and repeated stochastic LLM
samples are not represented by this finite deterministic-action pilot. Learned
probabilities need calibration on broader real data. Cost is not yet conditioned
on difficulty; the model assumes conditional independence across tools given
truth/difficulty, and the Beta prior is discretized rather than continuous.
Complexity-weighted rewards and numeric goal-count observations are also pending.
The next research step is better proof-generation coverage and calibration, while
retaining strong static and belief-greedy baselines and accounting for search time.
