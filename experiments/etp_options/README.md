# Choosing a shared lemma before proving its targets

## Primary result

On 64 fresh implications, all four policies certified the same 34 distinct targets, twice each. POMCP tried the shared action early in nine of the 16 runs. In five runs, tree search chose an early option that produced multiple verified targets. In three of those five it beat both greedy baselines including startup, planning, and verification. Greedy with the option never selected it early. The aggregate cost still favored greedy. [Paired results](summary.json) · [Per-premise timing figure](paired_times.png)

| Policy | Certificates over two passes | Total seconds over 16 runs | Median seconds to return |
|---|---:|---:|---:|
| Greedy, individual actions | 68 | 49.43 | 2.70 |
| Greedy, with shared-lemma option | 68 | 49.59 | 2.71 |
| POMCP, individual actions | 68 | 72.01 | 4.44 |
| POMCP, with shared-lemma option | 68 | 65.82 | 4.43 |

The option reduced total time for POMCP by 8.6% at equal coverage. POMCP with the option still took 32.7% more total time than greedy with the same option. Its median policy-decision time summed over an episode was 1.21 s, compared with 0.005 s for greedy with the option. Twelve of the 16 runs had a positive yield to compare. POMCP returned the same positive set sooner than greedy with the option in four of those twelve and sooner than individual-action greedy in three. The four zero-yield runs are included in the total seconds. Time to return includes attempts on unresolved targets after the final certificate.

## Did the wins repeat?

Equations 4058 and 663 qualified for four additional repetitions each. In the original runs, POMCP chose Equation 46 as its first action for premise 4058 and completed all eight targets in 2.476 s, versus 2.538 s for greedy with the same option. For premise 663 it chose intermediate Equation 12 on one pass and Equation 4 on the other, both as first actions. It finished all eight targets in 2.546 s and 2.517 s, versus 2.582 s and 2.595 s for option-enabled greedy. All three paired wins also held after subtracting each method's own startup. [4058 trace](runs/p4_r0_pomcp_option.json) · [663 trace](runs/p9_r1_pomcp_option.json)

In the eight follow-up runs the option-enabled planner again completed all eight targets every time, but made zero early commitments. It committed later in seven runs, getting between two and seven targets through the option. It beat option-enabled greedy in zero of eight and individual-action POMCP in seven of eight on total time. Median returns were 2.87 s for POMCP with the option, 2.59 s for greedy with the option, and 3.43 s for POMCP using individual actions. The follow-up repeats measure decision and timing variability on two selected premises. [Confirmation results](summary.json) · [Follow-up traces](confirm/)

The model had little information with which to rank the three candidates before seeing a proof outcome. For both follow-up premises its initial estimates were 14.45 target certificates per second for each of the three options and 26.66 for a direct proof attempt. These are the one-action estimates used by greedy. POMCP could still select a lemma on the basis of simulated future rewards. It completed a median of 11 simulations at the first decision in both the primary and follow-up runs, with no first-decision fallbacks. Giving the planner a way to execute an eight-target proof sequence removed repeated decision costs. Selecting the sequence early enough to realize the saving remained seed-sensitive.

### Did the lemma itself save time?

Four of the five distinct early, eight-target routes were cheaper than direct proof on median when timed independently without policy search. For Equation 663, reusing Equation 4 took 0.319 s versus 0.420 s direct and won all six pairs. On the same eight targets, reusing Equation 12 took 0.394 s versus 0.419 s direct and won five of six. For Equation 4058, reusing Equation 46 took 0.243 s versus 0.310 s direct and won all six. One early option, 2952 through 286, was slower than direct on all six pairs. Its candidate had the same initial score as the cheaper route through 34. [Six-pair cost comparisons](summary.json) · [Raw measurements](audit/)

The ETP answer graph classified 38 of the 64 implications as true. Of those 38, 32 had a valid route through a proposed lemma, and the worker could complete both steps for all 32. The worker could also prove each of them directly. Four true targets were beyond this worker's search and the 26 false targets passed the two-element compatibility screen, so none received a counterexample certificate. No live proof call crossed the 15-second cutoff. [Held-out signs](audit/published.json) · [Independent Lean verification](verification.json)

## The experiment

In the previous experiment, the midpoint planner found a useful lemma after it had already completed seven of its eight targets. Here each proposed intermediate law also supplies an action with an internal order. It attempts to prove the premise implies that law. If it succeeds, it attempts the remaining implications from the law to the outstanding targets in panel order, checking each composition in Lean. A failed first step returns control to the policy immediately. Failure on one downstream target leaves the others eligible. Already checked steps can be reused and failed worker calls cannot be retried. The shared action is offered when at least two outstanding targets can be attempted or completed through it. The time budget can interrupt the action between calls and only certificates returned before the deadline count. Both policies keep access to all individual actions. [Previous experiment](../etp_shared/README.md) · [Option and simulator](options.py) · [Live evaluator](run_options.py)

The 4,694-law catalogue is the pinned ETP release used in the previous three experiments. Seed 2381208 supplies four development and eight test groups. Each group has one premise and eight conclusions. All 108 endpoints are distinct and exclude every endpoint and candidate lemma from all three earlier experiments. Candidate lemmas may recur. Every premise has a checked model with two distinct elements. A conclusion is eligible when it holds in every two-element model of its premise. Four targets per group favor syntactic neighbors, and four are drawn from the remaining eligible laws in seeded random order. The existing candidate generator proposes three lemmas from endpoint syntax and two-element compatibility. The release's implication answers are withheld until all timed runs are finished. This sampling scheme deliberately excludes targets the two-element disproof worker can refute. [Frozen split](design.json) · [Sampler](split.py) · [Equational Theories Project](https://teorth.github.io/equational_theories/)

## Comparators and clocks

The four arms cross greedy or POMCP control with individual actions or individual actions plus the shared-lemma option. They use the same proof worker, observations, and truth, difficulty and time model fitted on 172 attempts on the new development groups. The individual-action greedy score is the previous baseline's immediate expected target certificates per second. For a shared option, greedy scores the expected reward of the entire action divided by its expected cost, including the chance the first step fails, the conditional cost of later steps, and composition. This gives greedy the same ability to recognize reuse.

Both POMCP arms inherit the midpoint root sampling, observation tree, UCT updates and root decision rule, and use the preceding graph-aware simulator for each individual action. The controller simulates a shared option using its actual sequence of primitive observations, costs and target rewards. Both planner arms use a 0.55-second simulated lookahead, up to 128 simulations, and a 45 ms wall-time limit per choice. They retain the highest-scoring affordable representative of each primitive action type in tree search, plus all available options for the option-enabled arm. The greedy fallback has the full live menu. Ties follow a shared seeded ordering. The search horizon is measured in simulated seconds so a nine-call option consumes the time of all nine calls. A depth cap of 64 exceeds the action count. Search can end when every target is complete or no affordable action is left. These settings make the atomic POMCP arm the comparison for the effect of the option under this controller configuration.

The primary experiment has two paired passes per test group. Within each group the four methods run in shuffled order, reversed on the second pass. A new Lean process starts for each episode. The 15-second clock starts before proposing lemmas from the common catalogue index, building the panel, and launching Lean. It includes policy initialization, planning, failed and successful proof attempts, checking and composition, and any time spent pursuing unresolved targets. The catalogue index, offline fitting, saving the trace and shutting down after the result has returned are outside that clock. Every episode records startup, certificate timestamps, return time and time through shutdown. Each method sees only its own history. [Frozen run inputs](runs/manifest.json) · [Per-decision traces and Lean proofs](runs/)

An early commitment is the first or second decision while at least seven targets remain unresolved. The early option must actually deliver at least two target certificates to count as successful reuse. For a timing win that triggers confirmation, a tree-selected early option must return a nonempty superset of each greedy baseline's certificates, return sooner, and finish the common target set sooner. Both timing comparisons must hold including and excluding startup. Every qualifying group gets four additional paired repetitions of all four arms with fresh seeds. We separately report aggregate return time, coverage, and any zero-yield groups. [Confirmation rule](design.json) · [Confirmation traces](confirm/)

The post-run audit checks all live signs against the published general-magma answers and exhausts the deterministic worker's action menu. For each distinct target set actually delivered by an early POMCP option, it repeats direct proof and the corresponding known route six times in paired, order-balanced clean environments. A route that proves targets the direct worker cannot reach is classified separately. This comparison excludes planning. The independent Lean replay checks the witnesses and saved episode certificates in separate namespaces. [Audit](audit_options.py) · [Replay](replay.py)

## Reproduction

Run from the repository root in the project Python environment with the installed Lean 4.8.0-rc1 toolchain. Completed runs and audit pairs are checkpointed. Resume checks the hashes of the frozen live inputs. Use fresh output directories in a separate copy to collect new timings.

```bash
python experiments/etp_options/split.py
python experiments/etp_options/calibrate.py
python experiments/etp_options/check_option.py
python experiments/etp_options/run_options.py smoke
python experiments/etp_options/run_options.py runs
python experiments/etp_options/run_options.py confirm
curl -fsSL https://teorth.github.io/equational_theories/raw_data/general_implications_closure.json.gz -o /tmp/cs238_etp_closure.json.gz
python experiments/etp_options/audit_options.py /tmp/cs238_etp_closure.json.gz
python experiments/etp_options/results.py
python experiments/etp_options/figure.py
python experiments/etp_options/replay.py
```
