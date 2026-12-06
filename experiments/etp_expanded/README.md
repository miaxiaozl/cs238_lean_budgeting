# Expanded held-out ETP evaluation

## Final results

Across 391 premise groups, greedy returned 0.96 seconds sooner per group on average (paired 95% CI 0.83 to 1.10 seconds). Tree search verified 0.29 percentage points more across the repeated requests (95% CI −0.27 to +0.85 points). Both policies verified the same 2,838 distinct implications. [Full results](summary.json)

| Measure | Greedy | POMCP |
|---|---:|---:|
| Mean cold return time | 3.84 s | 4.81 s |
| Verified requests | 8,440 / 9,384 | 8,467 / 9,384 |
| Certificates composed through a lemma | 2,803 | 3,234 |

The final audit checked the verdicts against the pinned ETP closure, replayed all 2,346 episode sources in Lean, and inspected 29,348 declarations. The audit lists the SHA-256 of each replayed source. [Lean audit](verification.json) · [Episode traces and Lean sources](runs/)

## Design

The draw uses 391 additional premises and 3,128 distinct implications. It excludes all laws used as endpoints or candidate lemmas in the earlier designs. Each new premise has eight disjoint targets. The frozen candidate generator excludes all new endpoints from its lemma menu, as in the original run. The draw retains all groups, including 18 for which that generator supplied no candidate lemma. [Frozen draw and schedule](design.json)

The evaluator matches the original ETP input checksums using a snapshot of the preserved source commit under `.tools/etp-expanded-runtime`. It uses the same Lean binaries, learned scorer, greedy and POMCP policies, 15-second cold budget, and three paired seeds. The 2,346 episodes run serially. Analysis resamples whole premise groups and reports this run separately from the original 40. It checks verdicts against the pinned public closure and replays each saved Lean source before writing `summary.json` and `verification.json`. [Runtime manifest](manifest.json)

## Operation

The launcher starts a separate session and holds a macOS idle-sleep assertion while the job runs. The job writes `campaign.log`, `status.json`, and a Lean source and JSON trace for each completed episode under `runs/`. If the process stops, launching again checks the design and hashes, skips completed episodes, and continues the frozen schedule.

From the repository root, use the project’s Python environment with `python experiments/etp_expanded/campaign.py status` for progress or `python experiments/etp_expanded/campaign.py launch` to resume a stopped job. The run expects the source snapshot and `.tools/etp-expanded-closure.json.gz`. The snapshot was extracted from the manifest's `source_commit` with `git archive` for `src` and `experiments`, with its `.tools` symlink pointing to the main checkout’s `.tools` directory.
