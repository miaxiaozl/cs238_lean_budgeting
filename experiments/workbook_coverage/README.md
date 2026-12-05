# Workbook prover coverage check

The previous timed comparison collected four symbolic tactics and one Kimina generation per direction on 30 Workbook statements. Two statements had a symbolic certificate. Kimina certified one of those and added one disproof. That disproof took 2.86 seconds to generate and 1.22 seconds for Lean to check. At 120 seconds, cheap-first and POMCP attempted no model actions. Greedy attempted one model action per order, always on the same other statement, where the model failed. The original results therefore show both sparse prover coverage and limited use of the model in the replay. [Attempt logs and timed comparison](../../results/workbook30_escalation/experiment_summary.json)

The development check starts from the 28 statements on which the symbolic tactics failed. It tries a bounded numeric witness search in the disproof direction on the 24 with one to four recognizable leading scalar binders. The search negates the entire proposition, tests up to 80 tuples of small integers, and requires Lean to discharge every remaining goal, including any hypotheses on the witnesses. Lean checks and audits each named theorem with the same Lean/Mathlib versions as the original run and a 200,000-heartbeat limit per proof. We ran these proofs in a batch to share one Mathlib load. The batch measures coverage without per-attempt wall times. A separate `exact?` attempt hit the five-second limit and triggered a Lean restart. We ended that probe after one attempt. [Exact-search timeout](exact_search_attempt.jsonl)

## Result

The witness search certified seven new disproofs. This raised symbolic coverage from 2 to 9 statements and combined coverage from 3 to 10 out of 30. Kimina still had one exclusive certificate. For example, `workbook_10068` says a polynomial inequality holds for every pair of real numbers. With $x = 1$ and $y = -1$, its left side is $-2$ and its right side is $2$. Lean verified the negation of the original universally quantified statement. [Axiom audit and counts](summary.json) · [Lean source](witness_batch.lean) · [Compiler output](witness_batch.log)

The larger policy test should charge the witness search its own measured time and offer it to every policy. These seven additions support evaluating proof-versus-disproof allocation with the expanded worker set. For an LLM-escalation result, first check a stronger prover on development for certificates that the expanded symbolic tools miss. Freeze the tool portfolio and evaluation design before collecting outcomes on fresh problem families.

## Remaining data

Of the 182 locally validated Workbook statements, 36 IDs appear in prior proof-attempt logs. The 146 unused statements have unique whitespace-normalized proposition texts with no exact match in the previous logs. They include 63 original Workbook rows and 83 Workbook Plus rows. Their original `train` tags come from the prepared dataset split, and none appeared in the recorded prover attempts used for fitting.

A lexical similarity check against the 36 previously attempted statements highlighted `workbook_62922`. It asks the same quadratic-roots question with different coefficients and proposed roots as `workbook_128799`, the previously model-only disproof. Keep those in the same problem family when drawing a fresh evaluation split. This check spots close templates by anonymizing short variable names and numbers. It cannot establish mathematical independence between every pair.

## Reproduction

Run from the repository root with the project's Python environment and local Lean installation. The probe saves the generated Lean source, compiler output, and audit summary beside this file.

```bash
PYTHONPATH=src python experiments/workbook_coverage/probe.py
```

## Timed allocator follow-up

The larger comparison uniformly draws 60 statements from the Workbook rows originally tagged `train`, with the known quadratic-roots variant excluded. These rows were screened in the separate 182-statement audit. The draw uses only statement IDs and syntax. The earlier timed 30 are now development data alongside the original authored training logs. The 60 evaluation targets are disjoint from these fitting inputs.

All three policies see the same four original symbolic tactics, one Kimina generation in each direction, and a numeric witness action in the disproof direction for supported targets. The fixed cheap-first order places witness search after the four symbolic tactics and before the model. The other policies share a fitted model. The replay charges measured warm Lean checks, Python witness construction, model generation, and policy time. It reports results at 5, 15, 30, 60, and 120 seconds over three orders of the same 60 statements. Lean startup and model loading are recorded separately. The original tactics and model checks have the original five-second attempt cap. The new witness action has a 15-second cap, and a replay cutoff hides an outcome that would arrive after the episode deadline.

`prepare_timed_workbook.py` freezes the draw and its configuration under `results/workbook60_counterexample`. Use `scripts/escalation_collect.py` with `--unlabeled` to collect the `counterexample` phase on the earlier 30 in the `development` subdirectory. Collect the `counterexample`, `symbolic`, and `llm` phases on the 60-statement `targets.jsonl` in the run directory. For `llm`, pass `--strip-line-comments` and the same local Kimina snapshot specified in `evaluation_plan.json`. Use the project's Python environment with `PYTHONPATH=src:scripts` and run `python experiments/workbook_coverage/timed_report.py` to verify the collection and replay all policies.
