"""Calibrate on prior training logs; test POMDP policies on fresh small Lean set."""
import argparse
import copy
import hashlib
import json
import random
import statistics
import time
from collections import Counter
from dataclasses import asdict
from pathlib import Path

from lean_budgeting.allocation import (Action, Beliefs, FrozenGreedy, LiveBackend, Observation,
                                      ReplayBackend, RoundRobin, run_episode)
from lean_budgeting.cli import environment
from lean_budgeting.data import namespaces_for
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy, StatementThompson
from lean_budgeting.pomdp_model import POMDPModel, fit_model
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier
from lean_budgeting.workers import SymbolicWorker, append_attempt

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/pomdp_pilot"
ACTIONS = [(t, d) for t in ("norm_num", "omega", "linarith", "nlinarith") for d in ("prove", "disprove")]
NAMES = ("uniform", "frozen_cost", "belief_greedy", "belief_thompson", "pomcp_binary", "pomcp_feedback")


def targets():
    examples = [
        ("(13 : ℕ) * 7 = 91", True), ("(19 : ℕ) % 4 = 2", False),
        ("∀ n : ℕ, n + 3 ≤ 2 * n + 5", True),
        ("∀ x y : ℝ, x + 2 ≤ y → x ≤ y", True),
        ("∀ x : ℝ, 0 ≤ (x - 3) ^ 2", True),
        ("∀ x : ℝ, 1 ≤ x ^ 2", False),
        ("∀ n : ℕ, (4 * n + 3) % 4 = 3", True),
        ("∀ x y : ℝ, (x + y) * (x - y) = x ^ 2 - y ^ 2", True),
    ]
    statements, intended = [], {}
    for i, (target, label) in enumerate(examples):
        s = Statement(f"pomdp_test_{i:02d}", target, source="handwritten_pomdp_pilot",
                      source_revision="v1", split="test", opens=namespaces_for(target))
        statements.append(s)
        intended[s.id] = label
    workbook = [Statement.from_dict(json.loads(l)) for l in
                (ROOT / "data/processed/validated.jsonl").read_text().splitlines()]
    statements.extend([s for s in workbook if s.split == "test"][4:6])
    return statements, intended


def training():
    rows = [json.loads(l) for l in (ROOT / "results/allocation_pilot/attempts.jsonl").read_text().splitlines()]
    rows = [r for r in rows if r["statement"]["split"] == "train"]
    beliefs = Beliefs()
    for r in rows:
        action = Action(r["statement_id"], r["settings"]["tactic"], r["direction"])
        v = r["verification"]
        beliefs.observe(Statement.from_dict(r["statement"]), action,
                        Observation(v["status"], v["proof_s"], v["error_category"]))
    return rows, beliefs, fit_model(rows)


def collect(statements, intended):
    OUT.mkdir(parents=True, exist_ok=True)
    config = {"statements": [asdict(s) for s in statements], "actions": ACTIONS,
              "environment": environment(ROOT), "timeout_s": 5, "heartbeats": 200000}
    digest = hashlib.sha256(json.dumps(config, sort_keys=True).encode()).hexdigest()
    path = OUT / "manifest.json"
    manifest = json.loads(path.read_text()) if path.exists() else {"config": config, "sha256": digest}
    if manifest["sha256"] != digest:
        raise RuntimeError("Changed collection configuration; select a new output directory")
    path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False))
    log = OUT / "attempts.jsonl"
    rows = [json.loads(l) for l in log.read_text().splitlines()] if log.exists() else []
    done = {(r["statement_id"], r["settings"]["tactic"], r["direction"]) for r in rows}
    v = PersistentLeanVerifier(ROOT / ".tools/mathlib", ROOT / ".tools/repl", ROOT / ".tools/elan/bin/lake",
                               elan_home=ROOT / ".tools/elan", timeout_s=5, max_requests=1000)
    worker = SymbolicWorker(v)
    try:
        warm = v.verify(Statement("warm", "True"), "trivial")
        if warm.status != "certified":
            raise RuntimeError(warm.stderr)
        manifest.setdefault("shared_setup_s", warm.elapsed_s)
        for index, s in enumerate(statements, 1):
            valid = v.validate(s)
            if valid.status != "valid_statement":
                raise RuntimeError(f"Bad target {s.id}: {valid.stdout} {valid.stderr}")
            for t, d in ACTIONS:
                if (s.id, t, d) in done:
                    continue
                attempt = worker.attempt(s, d, t)
                if attempt.verification.status in ("infrastructure_error", "generation_error"):
                    raise RuntimeError(attempt.verification.stderr)
                if attempt.verification.status == "certified" and s.id in intended:
                    if (d == "prove") != intended[s.id]:
                        raise RuntimeError("Certificate conflicts with intended control label")
                append_attempt(log, s, attempt, config["environment"])
            print(f"collected {index}/{len(statements)} {s.id}", flush=True)
        manifest["complete"] = True
        path.write_text(json.dumps(manifest, indent=2, ensure_ascii=False))
        return v, worker, manifest
    except BaseException:
        v.close()
        raise


def policy(name, statements, fitted, old_beliefs, seed, simulations):
    if name == "uniform":
        return RoundRobin(statements, ACTIONS)
    if name == "frozen_cost":
        return FrozenGreedy(statements, ACTIONS, old_beliefs, seed)
    model = copy.deepcopy(fitted)
    if name == "pomcp_binary":
        model.use_feedback = False
    if name == "belief_greedy":
        return BeliefGreedy(statements, ACTIONS, model, seed)
    if name == "belief_thompson":
        return StatementThompson(statements, ACTIONS, model, seed)
    return POMCPPolicy(statements, ACTIONS, model, seed, simulations=simulations, max_depth=6)


def evaluate(statements, fitted, old_beliefs, manifest, seeds, simulations):
    rows = [json.loads(l) for l in (OUT / "attempts.jsonl").read_text().splitlines()]
    table = {Action(r["statement_id"], r["settings"]["tactic"], r["direction"]):
             Observation(r["verification"]["status"], r["verification"]["proof_s"],
                         r["verification"]["error_category"]) for r in rows}
    expected = {Action(s.id, t, d) for s in statements for t, d in ACTIONS}
    if set(table) != expected or len(rows) != len(table):
        raise RuntimeError("Incomplete or duplicate test collection")
    cohorts = {"controlled": [s for s in statements if s.source != "internlm/Lean-Workbook"],
               "workbook": [s for s in statements if s.source == "internlm/Lean-Workbook"]}
    summaries, episodes, diagnostics = [], [], []
    for cohort, targets_ in cohorts.items():
        for unit, budgets in (("attempts", (4, 8, 12)), ("seconds", (5, 15))):
            for budget in budgets:
                for name in NAMES:
                    batch = []
                    for seed in range(seeds):
                        ordered = list(targets_)
                        random.Random(seed).shuffle(ordered)
                        p = policy(name, ordered, fitted, old_beliefs, seed, simulations)
                        start = time.perf_counter()
                        result = run_episode(ordered, ACTIONS, ReplayBackend(table), p, budget, unit,
                                             setup_s=manifest["shared_setup_s"])
                        result["evaluation_wall_s"] = time.perf_counter() - start
                        result.update(cohort=cohort, policy=name, seed=seed)
                        episodes.append(result)
                        batch.append(result)
                        if seed == 0 and unit == "attempts" and budget == 8 and hasattr(p, "belief_trace"):
                            diagnostics.append({"cohort": cohort, "policy": name, "beliefs": p.belief_trace,
                                                "searches": p.search_trace})
                    summary = {"cohort": cohort, "unit": unit, "budget": budget, "policy": name,
                               "mean_certified": statistics.mean(r["certified"] for r in batch),
                               "std_certified": statistics.pstdev(r["certified"] for r in batch),
                               "mean_calls": statistics.mean(r["attempts_observed"] for r in batch),
                               "mean_policy_s": statistics.mean(r["policy_s"] for r in batch),
                               "mean_abandoned": statistics.mean(len(r["abandoned_ids"]) for r in batch)}
                    summaries.append(summary)
                    if budget == 8 or unit == "seconds":
                        print(json.dumps(summary), flush=True)
                    (OUT / "summary.partial.json").write_text(json.dumps(summaries, indent=2))
    report = {"summaries": summaries, "training": fitted.fit_metadata, "seeds": seeds,
              "simulations_per_decision": simulations, "max_depth": 6,
              "collection": dict(Counter(r["verification"]["status"] for r in rows)),
              "shared_setup_s": manifest["shared_setup_s"],
              "logged_solvable": {c: sum(any(table[Action(s.id, t, d)].status == "certified" for t, d in ACTIONS)
                                          for s in ss) for c, ss in cohorts.items()}}
    (OUT / "summary.json").write_text(json.dumps(report, indent=2))
    (OUT / "episodes.json").write_text(json.dumps(episodes, indent=2))
    (OUT / "belief_and_search_traces.json").write_text(json.dumps(diagnostics, indent=2))
    return report


def information_demo():
    # An explicitly synthetic check of lookahead, not a Lean proof result.
    m = POMDPModel(grid=(.5,))
    for t, d, offset, cost in (("probe", "prove", -40, 1), ("finish", "prove", 40, 2), ("finish", "disprove", 40, 2)):
        m.offsets[("*", t, d)] = offset
        m.costs[("*", t, d)] = (cost,)
    m.feedback[("*", "probe", "prove", True, None)] = {"signal_true": 1}
    m.feedback[("*", "probe", "prove", False, None)] = {"signal_false": 1}
    s = Statement("synthetic", "True")
    order = [("finish", "prove"), ("finish", "disprove"), ("probe", "prove")]
    output = []
    for seed in range(20):
        for name, cls in (("greedy", BeliefGreedy), ("pomcp", POMCPPolicy)):
            p = cls([s], order, m, seed, **({"simulations": 512, "max_depth": 3} if name == "pomcp" else {}))
            world = {s.id: (seed % 2 == 0, .5, .5)}
            rng = random.Random(seed)
            class Simulator:
                def execute(self, action):
                    return m.simulate(s, action, world, rng)
            result = run_episode([s], order, Simulator(), p, 3.5, "seconds")
            output.append({"policy": name, "seed": seed, **result})
    (OUT / "information_value_demo.json").write_text(json.dumps(output, indent=2))
    print("synthetic information demo", {name: statistics.mean(r["certified"] for r in output if r["policy"] == name)
                                          for name in ("greedy", "pomcp")}, flush=True)


def make_plots(report):
    import os
    cache = ROOT / ".tools/matplotlib"
    cache.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("MPLCONFIGDIR", str(cache))
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    labels = {"uniform": "Uniform", "frozen_cost": "Frozen cost-aware", "belief_greedy": "Statement-belief greedy",
              "belief_thompson": "Statement-belief Thompson", "pomcp_binary": "POMCP: pass/fail",
              "pomcp_feedback": "POMCP: error feedback"}
    colors = ["#999999", "#616161", "#377eb8", "#80b1d3", "#1b9e77", "#d95f02"]
    fig, axes = plt.subplots(1, 2, figsize=(11, 4.8), sharey=True, constrained_layout=True)
    for ax, unit, budget, title in zip(axes, ("attempts", "seconds"), (8, 15),
                                     ("8 tool calls", "15 checking + planning seconds")):
        rows = {r["policy"]: r for r in report["summaries"] if r["cohort"] == "controlled" and
                r["unit"] == unit and r["budget"] == budget}
        ax.barh(range(len(NAMES)), [rows[n]["mean_certified"] for n in NAMES],
                xerr=[rows[n]["std_certified"] for n in NAMES], color=colors, capsize=3)
        ax.set_yticks(range(len(NAMES)), [labels[n] for n in NAMES])
        ax.set_xlim(0, 8)
        ax.set(title=title, xlabel="Certified statements out of 8 (mean ± SD)")
        ax.axvline(report["logged_solvable"]["controlled"], ls="--", color="black", alpha=.4)
        ax.grid(axis="x", alpha=.15)
    axes[0].invert_yaxis()
    fig.suptitle(f"POMDP pilot: {report['seeds']} order/sampling seeds; one recorded result per action\n"
                 f"Library setup ({report['shared_setup_s']:.1f}s) is additional; Workbook: 0/2 for all methods")
    fig.savefig(OUT / "comparison.png", dpi=180)
    plt.close(fig)
    live_path = OUT / "live_trace.json"
    if not live_path.exists():
        return
    live = json.loads(live_path.read_text())
    identifier = "pomdp_test_01"
    updates = [b for b in live["beliefs"] if b["statement_id"] == identifier]
    if not updates:
        return
    states = [updates[0]["before"]] + [b["after"] for b in updates]
    fig, ax = plt.subplots(figsize=(8, 4.5), constrained_layout=True)
    for key, label in (("probability_true", "Belief statement is true"),
                       ("prove_propensity_if_true", "Proof propensity, conditional on true"),
                       ("disprove_propensity_if_false", "Disproof propensity, conditional on false")):
        ax.plot(range(len(states)), [s[key] for s in states], marker="o", label=label)
    ax.set_xticks(range(len(states)), ["Prior"] + [f"{b['tactic']}\n{b['direction']}: {b['status']}" for b in updates])
    ax.set(ylim=(0, 1), ylabel="Model probability / propensity",
           title="Actual live belief updates: (19 : Nat) % 4 = 2\nNo certificate was obtained for this statement in the live run")
    ax.legend(fontsize=8)
    ax.grid(alpha=.2)
    fig.savefig(OUT / "belief_updates.png", dpi=180)
    plt.close(fig)


def main():
    global OUT
    parser = argparse.ArgumentParser()
    parser.add_argument("--seeds", type=int, default=5)
    parser.add_argument("--simulations", type=int, default=256)
    parser.add_argument("--output-dir", type=Path, default=OUT)
    parser.add_argument("--evaluate-only", action="store_true")
    args = parser.parse_args()
    if args.seeds < 1 or args.simulations < 1:
        parser.error("Positive limits required")
    OUT = args.output_dir.resolve()
    OUT.mkdir(parents=True, exist_ok=True)
    statements, intended = targets()
    rows, old_beliefs, fitted = training()
    (OUT / "initial_beliefs.json").write_text(json.dumps({s.id: fitted.prior(s).summary(fitted.grid) for s in statements}, indent=2))
    (OUT / "training_fit.json").write_text(json.dumps({"metadata": fitted.fit_metadata,
        "offsets": [{"key": k, "value": v} for k, v in fitted.offsets.items()],
        "beta_shapes": [{"key": k, "value": v} for k, v in fitted.priors.items()],
        "feedback": [{"key": k, "value": v} for k, v in fitted.feedback.items()]}, indent=2))
    information_demo()
    if args.evaluate_only:
        manifest = json.loads((OUT / "manifest.json").read_text())
        if not manifest.get("complete") or manifest["config"]["statements"] != json.loads(json.dumps([asdict(s) for s in statements])):
            raise RuntimeError("Test data mismatch")
        report = evaluate(statements, fitted, old_beliefs, manifest, args.seeds, args.simulations)
        make_plots(report)
        return
    v, worker, manifest = collect(statements, intended)
    try:
        report = evaluate(statements, fitted, old_beliefs, manifest, args.seeds, args.simulations)
        # Actual online tool dispatch after comparison; beliefs never see test table.
        controlled = [s for s in statements if s.source != "internlm/Lean-Workbook"][:6]
        p = policy("pomcp_feedback", controlled, fitted, old_beliefs, 0, args.simulations)
        backend = LiveBackend(worker, controlled, lambda s, a: append_attempt(OUT / "live_attempts.jsonl", s, a, environment(ROOT)))
        live = run_episode(controlled, ACTIONS, backend, p, 8, "attempts", manifest["shared_setup_s"])
        (OUT / "live_trace.json").write_text(json.dumps({"episode": live, "beliefs": p.belief_trace, "searches": p.search_trace}, indent=2))
        print("live POMCP", live["certified"], "certified; calls", live["attempts_observed"], flush=True)
        make_plots(report)
    finally:
        v.close()


if __name__ == "__main__":
    main()
