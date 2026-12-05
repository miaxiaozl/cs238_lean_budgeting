# Adaptive compute allocation for Lean statements

Python workers for proving or disproving statements with a local Lean verifier.
Python controls data, execution, model calls, and logs. Lean/Mathlib are external
verification dependencies; there is no Julia code.

The [experiment evidence index](docs/experiment_evidence.md) brings together
the results, run artifacts, and priorities for larger evaluations. The
[midpoint learning comparison](docs/learning_comparison.md),
[status update source](status_update/main.tex), and
[Overleaf package](status_update_overleaf.zip) are also included.

Local development uses the existing `cs238` conda environment (Python 3.12).
Activate it before the commands below. Lean remains in `.tools/`, separate from
conda. The checks documented here used `/opt/miniconda3/envs/cs238/bin/python`.

## Dataset

```bash
PYTHONPATH=src python3 -m lean_budgeting download
PYTHONPATH=src python3 -m lean_budgeting prepare --limit 200 --seed 238
```

The public [Lean Workbook](https://huggingface.co/datasets/internlm/Lean-Workbook)
JSON is pinned to revision `2e066e310b2c6d2c27616927ae131f82901c8f1c` and verified
against SHA-256 `577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c`.
The actual file contains 140,214 records: 57,321 Workbook and 82,893 Workbook Plus
(the upstream card says 57,231 for the first split). See `data/manifest.json`.
The bundled Lean Workbook extracts come from Ying et al. (2024) and use the
[upstream Apache 2.0 license](data/LICENSE-Lean-Workbook.txt).

The repository includes the prepared and validated sample snapshots. The full
94.5 MB source JSON is downloaded separately. `prepare` produces
`data/processed/sample.jsonl` with stable IDs, source
revision, source split, imports, namespaces, proposition, and train/test split.
It strips reference proof bodies and quantifies the entire theorem's parameters.
It conservatively skips unsupported declaration syntax and records rejections.
The seeded 200-record sample currently has 161 train / 39 test records.
This conversion is not a proof of well-formedness or truth: Lean must still check
each target. Exact normalized duplicates share a split; semantic duplicates and
future variants need additional grouping before a final evaluation.

After Lean setup, validate targets before attempting proofs:

```bash
PYTHONPATH=src python3 -m lean_budgeting validate
```

This checks that each target is a well-formed proposition; it does not establish
truth. The current sample yields 182 valid targets and 18 invalid targets under
the pinned setup. Valid entries go to `data/processed/validated.jsonl` (the default
worker input); all outcomes and diagnostics go to `results/validation.jsonl`.
`scripts/debug_lean.py` also validates the sample and writes the valid subset.
Undefined variables/definitions are excluded, never silently repaired.

Namespace selection avoids opening all of `Nat` unless unqualified number-theory
symbols or factorial notation require it. Blanket `open Nat` made `π` ambiguous
between the real constant and the prime-counting function; seven initially
rejected targets recovered after correcting that setup. This is a conservative
context heuristic, not a guarantee that every upstream target will compile.

We have not yet built a balanced true/false benchmark. Failures are unresolved,
not false labels. Do not give stored reference proofs to model workers.

## Local Lean setup

```bash
python3 scripts/setup_lean.py
PYTHONPATH=src python3 -m lean_budgeting doctor
PYTHONPATH=src python3 -m lean_budgeting smoke
```

The setup script installs elan inside `.tools/elan`, Lean `4.8.0-rc1`, and Mathlib
revision `db651742f2c631e5b8525e9aabcf3d61ed094a4a` (tag `v4.8.0-rc1`). It leaves
shell profiles unchanged. Dependencies/cache require network access and several
GB of disk space. Setup supports macOS/Linux on arm64/x86_64; other platforms
need adaptation. Python has no third-party runtime dependencies.
Setup also builds upstream [Lean REPL](https://github.com/leanprover-community/repl)
revision `6d5b2c3dbfe7f8619d264bbc473ae13ac4aacf17`, compatible with Lean 4.8.0-rc1.

On this Mac, `lake exe cache get` produces a downloader executable that crashes
with `__DATA_CONST segment missing SG_READ_ONLY flag`. The script builds the
downloader modules and runs `lake env lean --run Cache/Main.lean get` instead.
The historical cache also omits the umbrella `Mathlib.olean`; setup compiles
that module locally after downloading the component modules.

By default, proofs use a persistent interpreted Lean REPL. Imports load once;
every attempt branches from a clean import/namespace snapshot, never from a prior
proof or failure. The session restarts after 200 requests, an import-set change,
a timeout, a crash, or a protocol error. Namespace-only changes reuse imports.
The fresh-process backend remains available with `--backend fresh` for comparison.

Startup has a separate 120-second limit (`--startup-timeout`). A startup timeout
is an infrastructure error; a proof timeout is an unresolved attempt. The default
proof limit is 30 seconds (`--timeout`), plus a Lean heartbeat limit. Logs preserve
total `elapsed_s`, separate `startup_s` and `proof_s`, backend, timeout phase,
structured REPL feedback, and theorem axiom dependencies. Total elapsed time still
includes startup; do not silently omit setup costs from budget comparisons.
Fresh-process logs cannot split startup/proof time and leave those fields null.
A timeout kills the process group and discards the session before the next request.
Only
`propext`, `Classical.choice`, and `Quot.sound` are permitted axioms.
Placeholders/declarations/metaprogramming in generated tactic bodies are rejected.
This intentionally restricted proof interface is **not an OS security sandbox**
for arbitrary hostile Lean. Tactic comments, strings, and quotation syntax are
also currently rejected; this can lower model success rates and must be reported.

## Symbolic attempts

```bash
PYTHONPATH=src python3 -m lean_budgeting run --limit 5 --worker symbolic --direction both
```

Available tactics: `decide`, `norm_num`, `omega`, `linarith`, `nlinarith`, `simp`,
`aesop`. Each attempt introduces outer binders with `intros` before its tactic.
Each tactic/direction is a separate logged action, not a free portfolio.
Attempts stop for a statement after the first certification. Disproof targets
`¬ (∀ parameters, conclusion)`, not just the conclusion with fixed hypotheses.
The default verifier timeout is 30 seconds **per proof**, not per entire run.
The default run is sequential and reuses loaded imports. This is a collection
harness, not yet an adaptive budget policy.

## LLM attempts (optional API access)

Set these in the process environment; `.env` is ignored but not auto-loaded:

```bash
export LEAN_BUDGET_API_URL='https://YOUR-PROVIDER/v1/chat/completions'
export LEAN_BUDGET_MODEL='YOUR-MODEL'
# Set LEAN_BUDGET_API_KEY privately if the endpoint requires authentication.
PYTHONPATH=src python3 -m lean_budgeting run --worker llm --limit 2 --attempts 2
```

`ChatCompletionGenerator` uses the chat-completions JSON protocol (`model`,
`messages`, `temperature`, `max_tokens`; response `choices[].message.content`).
It also supports local endpoints such as `http://localhost:8000/v1/chat/completions`.
Provider compatibility must be checked; model-specific request fields may need an
adapter. No API key, provider, paid usage, or GPU is needed for symbolic workers.
The LLM worker interface is covered with mocked responses; a real provider must
be configured and tested before claiming model results.

Proof and disproof share one worker and differ in the target proposition.
Prompts/settings and raw model responses are retained for reproducibility; API
keys and authorization headers are not logged. Requests are independent, bounded
to 1,024 output tokens by default, with a 90-second request timeout and no automatic
retries. CLI `--timeout` controls Lean, not generation. Failed generation is
recorded separately and stops the CLI run; token costs may be unknown after a lost
response. Token usage is provider-reported; no dollar/GPU cost is inferred.

## Logs and checks

Attempts append to `results/attempts.jsonl`, including UUIDs, UTC timestamps,
statement metadata, action/direction, proof, status, generation/verification timing,
usage, settings, raw outputs, and Lean/Mathlib version metadata. Append locking is
POSIX-specific. CLI runs stop on infrastructure errors instead of counting them
as mathematical failures.

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

`smoke` separately checks real Lean certification of true/negated-false statements,
an invalid proof, a rejected placeholder, and a quantified disproof. Its report is
written to `results/smoke.json`. Python unit tests use fake processes/providers
for failure and timeout behavior; they do not establish actual Lean or LLM success.

The timeout investigation, measured evidence, reproduction commands, and limitations
are documented in [docs/verification_debugging.md](docs/verification_debugging.md).
The [recorded results](results/) include raw attempts, replay traces, manifests,
and figures. Some runners refuse to overwrite saved runs. Before rerunning one,
move its output folder aside and keep the input logs from earlier experiments
in place. Git ignores newly generated files in `results/` and `data/processed/`
unless they are explicitly added.
No paid API calls or real model-generation experiments have been run.

## Initial allocation experiment

The Python controller now selects statements, tactics, and proof directions under
an attempt budget, with both real-worker dispatch and replay. Four policies are
implemented: uniform, trained fixed tool order, frozen global cost-aware ranking,
and adaptive Thompson allocation. The first comparison used 288 real symbolic
tool actions, followed by a separate eight-call live adaptive run.

```bash
PYTHONPATH=src python3 scripts/allocation_pilot.py
# Re-evaluate existing logs without launching Lean:
PYTHONPATH=src python3 scripts/allocation_pilot.py --evaluate-only
```

See [the pilot report](docs/allocation_pilot.md) and
[aggregate results](docs/allocation_pilot_results.json). The adaptive method beats
uniform on these small controlled tasks but does not beat the frozen cost-aware
baseline. None of the four Workbook targets was certified. This is an initial
one-step policy, not POMCP or a complete truth/difficulty belief model.

## POMDP beliefs and POMCP planning

The next implementation adds separate truth and proof/disproof-difficulty beliefs
for every statement, Bayesian updates from Lean observations, and a root-sampled
POMCP planner with stopping/abandonment and uncertain action costs.

```bash
PYTHONPATH=src python3 scripts/pomdp_pilot.py
PYTHONPATH=src python3 scripts/pomdp_pilot.py --evaluate-only
```

See [the model and pilot report](docs/pomdp_pilot.md) and
[aggregate results](docs/pomdp_pilot_results.json). This uses a 21-point
approximation to each conditional Beta prior and bounded Monte Carlo lookahead.
The model/algorithm sanity tests passed, but POMCP did not beat the stronger
baselines on the fresh small Lean test. The report separates synthetic checks,
real-data replay, and a live eight-call POMCP run. Model-generated proofs remain
unconnected; broader calibration and proof-generation coverage are next priorities.

The [fixed-model search-effort audit](docs/pomcp_diagnostics.md) compares 256,
1,024, and 4,096 simulations and inspects missed decisions. More simulations did
not improve the controlled-set result, and planning time increased sharply.
That historical audit used an uncapped planner. The subsequent
[deadline and applicability revision](docs/planner_revision.md) adds interruptible
search, honest overrun accounting, and training-fitted statement features.
Across 160 seconds-budget replay episodes, no episode overran its budget.
On 12 fresh arithmetic targets, the fixed greedy baseline still beat revised
POMCP at short budgets; see the report for results, actual search counts, and
frequent greedy fallbacks. Seconds budgets exclude cold Lean startup and remain
replay measurements, rather than live end-to-end guarantees.

The [fixed-model search-action comparison](docs/search_ablation.md) tests the
current planner, removal of abandonment, and gradual expansion of tool choices
under identical deadline settings. Removing abandonment produced only small,
inconsistent gains; this expansion schedule performed worse. The report includes
paired seeds and decision traces explaining the frequent greedy fallback's role.

The subsequent [combined expansion/no-abandonment test](docs/search_combined.md)
reruns all four planner variants and three baselines with the same saved model
and deadline settings. Combined recovers the expansion-only variant's long-budget
ceiling, but has no consistent advantage over current POMCP and still loses to
the fixed greedy baseline at short budgets. Defaults remain unchanged.

The [offline-data and online-learning comparison](docs/learning_comparison.md)
tests zero, eight, and all 32 training statements with equal deployment budgets
and matched frozen/updating controls. Online tool-rate greedy improves over its
frozen counterpart most clearly with no offline data; extra benefit diminishes
with extensive training. Current POMCP still shows no consistent advantage.
Offline data-collection costs are reported separately, and the report distinguishes
shared tool learning from per-statement belief updates.

## Cheap-first, greedy, and POMCP replay

`scripts/escalation_comparison.py` compares round-robin cheap-first allocation,
statement-belief greedy, and POMCP on the same actions and paired seeds. Greedy
and POMCP use the same model fitted from the training logs. The evaluation table
needs one logged outcome per statement, tool, and direction, including failures.

Run the six-statement Workbook wiring check from the repository root.

```bash
PYTHONPATH=src python3 scripts/escalation_comparison.py \
  --targets results/aesop_workbook_pilot/targets.jsonl \
  --evaluation-log results/allocation_pilot/attempts.jsonl \
  --evaluation-log results/pomdp_pilot/attempts.jsonl \
  --evaluation-log results/llm_workbook_pilot/attempts.jsonl \
  --training-log results/allocation_pilot/attempts.jsonl \
  --training-log results/planner_revision/attempts.jsonl \
  --unit attempts --budgets 12 32 60 --seeds 2 \
  --output results/llm_workbook_pilot/comparison_attempts_replay.json
```

For a timed comparison, use `--unit seconds` and log model generation time for
each LLM action. Seconds also charge warm Lean checks and policy time. Codex chat
generation time is unavailable for the pilot. Running it in seconds requires an
explicit `--assumed-llm-generation-s` and yields a sensitivity check. The six
targets were selected from cheap-tactic failures and are a coverage pilot.

The fresh timed panel is in `data/escalation_fresh.jsonl`. The collector checks
the reference proofs separately and keeps reference directions out of the policy
and model inputs. Its `symbolic`, `llm`, and `recheck` phases use the same output
directory. The LLM phase uses a local Kimina MLX snapshot and measures generation
per attempt. The recheck aligns generated tactic indentation without changing
tokens or regenerating. It saves separate Lean verdicts and retains the original
generation times.

Replay the timed panel after collection and the layout recheck.

```bash
PYTHONPATH=src python3 scripts/escalation_comparison.py \
  --targets results/fresh_escalation/test_targets.jsonl \
  --evaluation-log results/fresh_escalation/symbolic_attempts.jsonl \
  --evaluation-log results/fresh_escalation/normalized_llm_attempts.jsonl \
  --training-log results/fresh_escalation/symbolic_attempts.jsonl \
  --training-log results/fresh_escalation/normalized_llm_attempts.jsonl \
  --unit seconds --budgets 5 15 30 60 120 --seeds 3 \
  --output results/fresh_escalation/comparison_replay.json
```

To recheck the complete 12-statement collection with standalone Lean comments
removed, run `escalation_collect.py recheck --strip-line-comments` with its
existing output directory. Replay using `comment_cleaned_llm_attempts.jsonl` in
both log arguments. The original verifier outcomes and generation timings are
retained in the original collection files.

The 32-statement holdout is in `data/escalation_larger.jsonl`. Collect `symbolic`
and `llm --strip-line-comments` with that dataset and a new output directory.
Use the new symbolic and LLM logs for evaluation, and the original symbolic and
comment-cleaned LLM logs for training. Only their `train` rows enter the fit.
Pass `--shared-cheap-pass` for the comparison in which all policies run the
same `norm_num` screen before choosing what to try next. The fixed policy then
tries the LLM before any remaining symbolic tactics.

For Workbook statements without verified reference labels, use `--unlabeled`
with the collector. Supply JSONL `Statement` records with the original source,
imports, and namespace metadata. Score Lean-certified proofs or disproofs and
record the other statements as unresolved.
