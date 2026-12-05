# Lean timeout investigation — 2026-11-15

## Findings and changes

Fresh-process checks charged library loading to every proof attempt. In the local
profile, Lean startup took 1.19 seconds, launching through Lake took 1.83 seconds,
loading `Mathlib.Tactic` took 9.74 seconds, and importing full `Mathlib` without a
proof took 43.74 seconds. A fresh full-import proof of `True` took 52.08 seconds.
This explains why a 60-second limit could expire before useful proof work.
These are individual local measurements, not stable hardware-independent rates.
Raw evidence: `results/profile_before.json`.

The default verifier now uses upstream REPL revision
`6d5b2c3dbfe7f8619d264bbc473ae13ac4aacf17`. Python runs the interpreter, avoiding
the older Lean/macOS native-linker incompatibility. Interpreted REPL stdout also
buffered responses until EOF when connected to a pipe. A stdout-only pseudo
terminal enables line flushing; stdin remains a JSON pipe, with no terminal echo.
All project orchestration remains Python; REPL is an external Lean dependency.

Imports load once. Each proof uses a saved clean environment, so neither accepted
theorems nor failed proofs are available to the next attempt. Import sets are
isolated; namespace-only contexts share the imported library but start from its
clean snapshot. Timeout, crash, and malformed-response recovery kill and discard
the old session, preventing a delayed reply from becoming another attempt's result.
Process lifetime is bounded to 200 requests by default to limit retained snapshots.

Startup and proof execution now have distinct clocks and limits. Startup failure
is an infrastructure error. A proof timeout remains unresolved. Total elapsed
time includes startup, and the separated measurements allow a future evaluator
to account for shared setup explicitly. The 120-second startup allowance is not
a relaxation of the 30-second per-proof allowance.

## Observed results

The final full-library debug run loaded its session in 16.08 seconds. Repeated
simple controls had a median proof/check time of 0.0065 seconds. Earlier debug
loads varied from about 24–31 seconds, confirming that cold-load cost is variable.

Six full-library controls passed: true proofs, a negated false statement, invalid
proof rejection, recovery after failure, and inability to use a previous theorem.
Ten `simp` proof/disproof actions on five Workbook statements finished in
0.063–1.422 seconds each with no timeouts. None solved a statement. This establishes
that the execution bottleneck is addressed for this pilot, not that the proving
policy or solver is effective. Raw evidence: `results/debug_after.json`.

Type-checking the 200-record sample initially rejected 25 targets. Seven were
recoverable namespace errors introduced by blanket `open Nat`: both Real and Nat
activate a different `π` notation. Data preparation now opens Nat only for known
unqualified Nat symbols and factorial notation. Target propositions were not
rewritten. Final outcome: 182 well-formed targets and 18 rejected targets with
unresolved identifiers/definitions in the pinned context. These are not truth
labels. The 182 entries are saved in `data/processed/validated.jsonl`.
The original namespace diagnostics are in `results/debug_namespace_before.json`.

All 21 Python checks and five real Lean smoke checks passed in the `cs238` conda
environment. A real REPL test forced an attempt timeout, confirmed the process
was discarded, and then certified the next proof after restarting. Evidence:
`results/recovery.json` and `results/smoke.json`. Unit tests also cover partial
JSON replies, namespace switching, axiom rejection, crashes, malformed responses,
startup-vs-proof timeout classification, and bounded session rotation.

## Reproduction

Use the existing `cs238` conda environment from the repository root:

```bash
python3 scripts/setup_lean.py
PYTHONPATH=src python3 -m lean_budgeting prepare --limit 200 --seed 238
PYTHONPATH=src python3 scripts/debug_lean.py
PYTHONPATH=src python3 -m lean_budgeting smoke --timeout 10
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

The debug script logs every target check and attempt and writes the validated
subset. `validate` offers a standalone type-checking command; `run` now defaults
to the validated subset. `--backend fresh` retains the original execution method
for comparisons. The repository includes the sample and recorded results. The
full raw dataset is downloaded separately.

## Limits

- Full imports still have a noticeable one-time cost and may time out on a busy
  machine. Restart/context-switch costs are logged; they must be included in any
  shared-budget comparison under a documented accounting rule.
- The namespace policy is conservative. The 18 exclusions should be reviewed
  before claiming a representative benchmark; no unknown symbols were guessed.
- Well-formedness does not establish mathematical truth, faithful translation,
  or lack of semantic duplicates. A balanced true/false benchmark remains pending.
- No model calls or allocation-policy comparisons were run. The pilot's ten
  unsolved actions are engineering checks, not a research performance result.
- The REPL transport is sequential and POSIX-specific. Proof filtering and axiom
  auditing remain in force; this is not an OS sandbox for hostile Lean programs.
