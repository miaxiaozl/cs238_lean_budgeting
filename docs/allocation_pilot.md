# Initial tool-allocation experiment — 2026-11-15

## Question and finding

Can choosing the next statement, tactic, and proof direction certify more
statements within a limited budget than uniform allocation?

The first controlled experiment supports cost-aware scheduling, but does not yet
support a benefit from online Thompson exploration over a frozen cost-aware rule.
The best method depends on whether the constraint counts calls or measured warm
verification time. The four selected Workbook statements remained unresolved
under every available action, so this sample cannot establish a benefit on Workbook.

## What was implemented

`src/lean_budgeting/allocation.py` contains a common sequential controller,
live-worker and replay backends, success/cost estimates, and four policies:

1. **Uniform:** round-robin targets with a fixed tool/direction sequence.
2. **Trained fixed order:** round-robin targets, but choose tools in the order
   suggested by training success rates divided by measured costs. No test updates.
3. **Frozen cost-aware:** choose globally among statements and tools by training
   expected success per second. No test updates. This baseline separates global
   scheduling from the effects of exploration and online learning.
4. **Adaptive Thompson:** draw success probabilities from Beta posteriors,
   divide by estimated action costs, choose globally, and update after each result.

The initial model groups target text by Nat/Real/other and closed/quantified form.
Each group/tool/direction has a Beta(1,1) success prior and a measured running mean
cost with one 50ms pseudo-observation. It is a simple one-step allocation policy,
not the full joint truth/difficulty belief model or POMCP from the proposal.
Structured Lean error categories are logged but are not used by this first model.

Policies see only propositions, available actions, and revealed outcomes. Training
beliefs are copied at the start of every episode. Hidden future results and costs
remain inside the replay backend. Success resolves a target for +1; unsuccessful
attempts do not label it false. Repeating an identical deterministic action is
disallowed, and resolved targets are removed. A budget cutoff reveals no full
result from the unfinished action. Infrastructure errors abort rather than count
as failed mathematical attempts.

## Data and execution

- 16 handwritten training statements and 16 separate handwritten test statements.
  These are small, related arithmetic families, including true and false claims;
  this is not a semantic-family-disjoint generalization benchmark. Intended truth
  labels are used only to audit contradictory certificates, never as policy inputs.
- Four Workbook targets: the first four test-split entries in the existing seeded,
  validated sample: `workbook_1556`, `workbook_129263`, `workbook_71744`, and
  `workbook_32582`. No Workbook target was used to fit training beliefs.
- Four tactics: `norm_num`, `omega`, `linarith`, `nlinarith`, each attempted in
  both proof directions. Every action is an actual Lean check, bounded to five
  seconds and 200,000 heartbeats. Collection tries all actions even after success
  so all policies can later be compared on exactly the same outcomes.
- 288 collection actions: 76 certified action outcomes, 211 failures, one proof
  timeout (`workbook_32582`, `norm_num`, disprove). These are action counts, not
  distinct resolved-statement counts. The logged action set can resolve 15/16
  handwritten test statements and 0/4 Workbook statements.
- A separate live adaptive run dispatched eight real worker calls and certified
  five distinct handwritten test statements. It did not use the replay table.

The live trace includes proof failure followed by a switch to disproof on a false
closed arithmetic claim; the final disproof was accepted by Lean. This confirms
the policy can actually dispatch tools and react to observations, beyond replay.

## Comparisons

Comparisons replay the real collection, with 30 seeds controlling common target
ordering and adaptive sampling. They do not represent 30 independent collections,
model samples, or timing measurements. Standard deviations and every budget point
are in `docs/allocation_pilot_results.json`.

Mean statements certified out of 16 handwritten test statements:

| Policy | Budget: 16 tool calls | Budget: 2 warm-check seconds |
|---|---:|---:|
| Uniform | 4.00 | 4.47 |
| Trained fixed order | 11.00 | 8.13 |
| Frozen cost-aware | 7.00 | 11.43 |
| Adaptive Thompson | 7.40 | 10.80 |

The seconds column models recorded warm verification time plus measured Python
policy-decision time. It is not end-to-end live runtime. The common initial
library-loading cost was 51.06 seconds in this collection and is added equally
to reported modeled total time (e.g. 53.06 seconds for this 2-second comparison).
Offline data-collection cost is not a deployment-policy cost. Replay does not
model additional process reloads after proof timeouts; all observed collection
timeouts were on Workbook, whose reward stayed zero for all policies.

At 32 calls, both frozen baselines reached all 15 reachable handwritten test
targets; adaptive averaged 14.53 and uniform 8.93. At four warm-check seconds,
frozen cost-aware reached 15, adaptive averaged 14.70, trained fixed order reached
14, and uniform averaged 8.53. All Workbook curves stayed at zero. These results
are preliminary and depend on the selected tasks and single recorded action costs.

Plots: `results/allocation_pilot/certified_vs_budget.png` and
`results/allocation_pilot/certified_vs_seconds.png`.

## Interpretation and next work

The allocator is now implemented and tested. It is reasonable to report an initial
experiment and the above negative/positive findings, not just environment setup.
However, a claim that the adaptive policy beats strong static allocation is not
supported. Cheap-first scheduling explains much of the improvement against uniform
allocation on this set. Exploration spends calls on unproductive directions at
small budgets. These observations motivate a larger controlled comparison, not
post-hoc tuning against the same test set.

Next priorities are: add a real proof-generating model so harder targets have
nonzero success rates; collect a larger and more diverse held-out set; incorporate
truth/difficulty beliefs and structured failure feedback; then test planning and
stopping decisions. Keep the static cost-aware baseline in all later comparisons.
The current reward weights every certified statement equally and has no statement
complexity weighting; difficulty-stratified reporting remains pending.

## Evidence and reproduction

Use the `cs238` conda environment from the repository root:

```bash
PYTHONPATH=src python3 scripts/allocation_pilot.py
PYTHONPATH=src python3 scripts/allocation_pilot.py --evaluate-only
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

The first command collects/resumes real attempts, evaluates, runs the live demo,
and plots. The second only reuses recorded data. A changed collection configuration
requires a new `--output-dir` to preserve existing evidence. Logs include actual
Lean/Mathlib/REPL versions and the Python executable. No API keys or model calls
were used. All 31 Python tests passed in the existing `cs238` environment.

Local artifacts in `results/allocation_pilot/`:

- `manifest.json`: targets, tools, limits, environment, config checksum, setup cost.
- `controls.json`: statements and intended labels for auditing only.
- `attempts.jsonl`: all 288 real collection actions, generated Lean, and feedback.
- `summary.json` / `episodes.json`: all four policies, budgets, seeds, and traces.
- `live_trace.json` / `live_attempts.jsonl`: the separate eight-call live demo.
- `summary_three_policies.json`: the initial comparison before adding the frozen
  global baseline. The stronger baseline changed the interpretation; the final
  report includes it rather than claiming an adaptive advantage from that earlier
  comparison.

The repository includes the [raw results](../results/allocation_pilot/), aggregate
JSON, and this technical note. Tests cover budget cutoffs, no future-outcome
access through the policy interface, no repeated deterministic calls, no duplicate
reward, frozen/training model isolation, and live-backend dispatch.
