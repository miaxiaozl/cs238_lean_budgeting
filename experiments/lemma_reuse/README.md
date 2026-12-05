# Does an intermediate lemma repay its cost?

The midpoint measured how many statements a policy could certify under a shared budget. A certificate finished one statement. Here a checked lemma can supply part of the proof of several targets. We kept the reward on requested targets and timed policy decisions, attempts and derived certificates. This is a small mechanism experiment on deliberately related statements.

## Measured outcome

| Time to certify all six targets, median across eight paired runs | One-step greedy | Two-step lookahead | Pairs faster with lookahead |
|---|---:|---:|---:|
| Live, after loading the common definitions | 4.04 s | 0.57 s | 8/8 |
| Live, including process startup and definitions | 10.20 s | 6.52 s | 7/8 |
| Complete saved file, one fresh Lean process per policy | 3.22 s | 1.10 s | 8/8 |

At two seconds after setup, the two-step policy had certified all six targets in every run. Greedy's eight counts were 1, 2, 2, 6, 1, 6, 3 and 1, with a median of 2. Counts are read from verification completion timestamps. The jobs continued through all six targets.

![Elapsed time to certify each number of targets](certificate_times.png)

[Raw live timings](cycle_runs/) · [Aggregate timings](summary.json) · [Complete two-step proofs](cycle_runs/depth2.lean) · [Complete greedy proofs](cycle_runs/depth1.lean) · [Single-process measurements](cycle_single_process.json)

## Six identities on 31 states

The states are the residues 0 through 30. One shuffle doubles a state modulo 31. Five doublings return it to its start because 32 is 1 modulo 31. A second shuffle adds 1 modulo 31. Thirty-one such steps also return a state to its start. Write F and G for those two **blocks** of operations. The six targets ask whether every starting state is restored by each distinct ordering of two F blocks and two G blocks.

The agent can ask Lean to prove any target directly or either of the two individual block identities. Both policies receive the same two candidate lemmas. Lean can decide these universal statements by checking the finite state space. A checked identity also becomes a rewrite rule available to both policies. A single block identity leaves the other block in every target. The pair eliminates every block in every target. All generated certificates are checked by the Lean kernel, including those obtained by rewriting. Completing the first auxiliary proof earns zero targets.

The one-step policy selects the action with the greatest expected immediate number of new target certificates, including all consequences of already verified identities. The two-step policy enumerates the same actions with a second decision conditional on success or failure of the first. Both use a generic 0.5 chance of success for each new search, without fitted runtime estimates. Both favor immediate certificates on ties and use the same shuffled action order. The two-step policy picks the lemmas itself. With six targets, attempting a lemma has a modeled two-step return of 1.75 targets, versus 1.0 for starting with a direct target. The prior models search success and was not calibrated on these examples. All attempted checks succeeded in the live runs.

### Cost and evidence

Each policy starts in a fresh Lean REPL with identical declarations. Warm time starts after loading these declarations and includes choosing actions, proof search, checking the resulting terms, and auditing their axiom dependencies. A search and its consequences travel together in one REPL request. All consequences receive credit when that request returns successfully. Cold time includes starting the Lean session and loading the shared declarations. Process teardown occurs after certification. Paired runs alternate which policy goes first. The eight seeds vary tie order and machine timing. They reuse the same six mathematical targets.

A separate control sends each complete saved proof file to one fresh single-threaded Lean process, with no interactive requests for either policy. It times proof verification and process startup. The live comparison additionally times the policy. In the one-target control, each policy chose the target directly in both repetitions. Under the chosen success prior the two-step policy first switches to the auxiliary lemmas at four of these related targets. This threshold is a prediction of the decision rule. Only the one- and six-target panels were timed live.

## Universal magma implications

The first case used a different family. For an arbitrary binary operation, law L(n) says that applying left multiplication by x exactly n times returns any starting value y. The 12 targets ask whether L(2) or L(3) implies L(n) for n in {30, 42, 66, 78, 102, 114}. The auxiliary route proves that each premise implies L(6), then proves six implications from L(6) and composes the results. Both policies receive all verified transitive consequences. Direct certificates use Lean's simplifier, and composition uses ordinary Lean function application.

This auxiliary route was specified by hand. It made eight simplifier calls and checked 12 compositions. Greedy needed 12 simplifier calls total. In the exploratory live pair, the auxiliary route took 11.65 warm seconds, versus 10.00 for greedy. This version checked each composition in a separate request. Checking one complete file per policy gave medians of 0.89 s for the auxiliary route and 1.09 s for greedy, with the auxiliary route faster in six of eight pairs. The time advantage here depends on how the certificates are submitted to Lean. Retaining this case records the first attempt, including the cost of composition.

## Interpretation

The finite-state example exhibits delayed reward when a completed lemma is expensive to rediscover and cheap to reuse. The pilot supplied the candidate lemmas, all six targets are true, and they were constructed to share both components. It tests a small exact lookahead policy on these inputs. Generalization, lemma discovery, the value of observing failures, and performance of the midpoint POMCP implementation on this action space remain open.

## Reproduction

Run from the project root after the existing local Lean toolchain and REPL are installed. The commands below write a separate set of measurements. Each completed episode is saved atomically and can be reused on restart.

```bash
python3 experiments/lemma_reuse/cycles.py /tmp/lean-cycle-rerun --pairs 8
python3 experiments/lemma_reuse/check_files.py /tmp/lean-cycle-rerun /tmp/lean-cycle-files.json --pairs 8
python3 experiments/lemma_reuse/cycles.py /tmp/lean-single-rerun --pairs 2 --target-count 1
python3 experiments/lemma_reuse/run.py /tmp/lean-period-rerun --pairs 1
python3 experiments/lemma_reuse/check_files.py /tmp/lean-period-rerun /tmp/lean-period-files.json --pairs 8
```

The saved run layout places the corresponding files under `cycle_runs`, `single_target`, `period_runs`, `cycle_single_process.json` and `period_single_process.json`. Run `python3 experiments/lemma_reuse/summarize.py` with Matplotlib to regenerate the plot and summary for that layout. Episode files contain selected actions, cumulative times and target counts. The complete Lean proof files can be checked without Python.
