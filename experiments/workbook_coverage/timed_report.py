"""Fit the timed Workbook comparison on development data and summarize its results."""

import hashlib
import json
import statistics
from collections import Counter
from pathlib import Path

from escalation_comparison import compare, load_evaluation, load_model, read_rows, tactic_for
from lean_budgeting.counterexample import TACTIC as WITNESS_TACTIC


ROOT = Path(__file__).resolve().parents[2]
RUN = ROOT / "results/workbook60_counterexample"
PRIOR = ROOT / "results/workbook30_escalation"
ORIGINAL_TRAINING = ROOT / "results/fresh_escalation"


def dump(path, value):
    temporary = path.with_suffix(".part")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def calibrate():
    sources = [PRIOR / "symbolic_attempts.jsonl", PRIOR / "llm_attempts.jsonl",
               RUN / "development/counterexample_attempts.jsonl"]
    path = RUN / "workbook_development_training.jsonl"
    rows = list(read_rows(sources))
    for row in rows:
        row["statement"]["split"] = "train"
    contents = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)
    if path.exists() and path.read_text() != contents:
        raise ValueError("The frozen Workbook development logs changed")
    if not path.exists():
        path.write_text(contents)
    training = [ORIGINAL_TRAINING / "symbolic_attempts.jsonl",
                ORIGINAL_TRAINING / "comment_cleaned_llm_attempts.jsonl", path]
    hashes = {str(source.relative_to(ROOT)): hashlib.sha256(source.read_bytes()).hexdigest()
              for source in [*sources, *training]}
    manifest = RUN / "training_sha256.json"
    if manifest.exists():
        if json.loads(manifest.read_text()) != hashes:
            raise ValueError("A frozen training input changed")
    else:
        dump(manifest, hashes)
    return training


def timings(seconds):
    if not seconds:
        return None
    ordered = sorted(seconds)
    return {"count": len(ordered), "min_s": ordered[0], "median_s": statistics.median(ordered),
            "p90_s": statistics.quantiles(ordered, n=10, method="inclusive")[-1] if len(ordered) > 1 else ordered[0],
            "max_s": ordered[-1], "total_s": sum(ordered)}


def witness_stats(log):
    records = list(read_rows([log]))
    measured = [(row["verification"]["status"],
                 row["verification"]["proof_s"] + row["settings"]["search_setup_s"]) for row in records]
    return {"outcomes": dict(Counter(status for status, _ in measured)),
            "all_s": timings([seconds for _, seconds in measured]),
            "certified_s": timings([seconds for status, seconds in measured if status == "certified"])}


def enrich(summary, episodes):
    for row in summary:
        matching = [episode for episode in episodes
                    if episode["policy"] == row["policy"] and episode["budget"] == row["budget"]]
        completed = [Counter(event["action"].get("tactic") for event in episode["trace"]
                             if event["status"] in {"certified", "failed", "timeout", "rejected"})
                     for episode in matching]
        won = [Counter(event["action"].get("tactic") for event in episode["trace"]
                       if event["status"] == "certified") for episode in matching]
        row["mean_witness_calls"] = statistics.mean(c[WITNESS_TACTIC] for c in completed)
        row["mean_llm_calls"] = statistics.mean(c["llm"] for c in completed)
        row["mean_witness_certificates"] = statistics.mean(c[WITNESS_TACTIC] for c in won)
        row["mean_llm_certificates"] = statistics.mean(c["llm"] for c in won)


def main():
    design = json.loads((RUN / "evaluation_plan.json").read_text())
    manifest = json.loads((RUN / "manifest.json").read_text())
    expected = design["expected_attempts"]
    evaluations = [RUN / f"{phase}_attempts.jsonl" for phase in expected]
    for (phase, size), path in zip(expected.items(), evaluations):
        if not manifest.get(f"{phase}_complete") or len(list(read_rows([path]))) != size:
            raise ValueError(f"Incomplete {phase} collection")
    if manifest["mlx_runtime"] != design["model"] or manifest["llm_strip_line_comments"] is not True:
        raise ValueError("Model or proof extraction configuration drifted")
    target_file = RUN / "test_targets.jsonl"
    statements, table = load_evaluation(target_file, evaluations, "seconds", None, with_counterexample=True)
    if [statement.id for statement in statements] != design["target_ids"]:
        raise ValueError("Evaluation targets differ from the frozen draw")
    training = calibrate()
    model, n_llm_training = load_model(statements, training, "seconds", None, with_counterexample=True)
    result, episodes = compare(statements, table, model, design["budget_s"], "seconds", design["order_seeds"],
                               with_counterexample=True)
    enrich(result, episodes)

    rows = list(read_rows(evaluations))
    certified = [row for row in rows if row["verification"]["status"] == "certified"]
    original_symbolic = {r["statement_id"] for r in certified if tactic_for(r) not in ("llm", WITNESS_TACTIC)}
    witness = {r["statement_id"] for r in certified if tactic_for(r) == WITNESS_TACTIC}
    llm = {r["statement_id"] for r in certified if tactic_for(r) == "llm"}
    by_direction = {direction: {r["statement_id"] for r in certified if r["direction"] == direction}
                    for direction in ("prove", "disprove")}
    if by_direction["prove"] & by_direction["disprove"]:
        raise ValueError("Conflicting certificates on the evaluation panel")
    report = {
        "target_count": len(statements),
        "coverage": {"original_symbolic": len(original_symbolic), "counterexample": len(witness),
                     "llm": len(llm), "original_symbolic_and_model": len(original_symbolic | llm),
                     "combined": len(original_symbolic | witness | llm),
                     "witness_only_ids": sorted(witness - original_symbolic - llm),
                     "llm_only_ids": sorted(llm - original_symbolic - witness),
                     "proved": len(by_direction["prove"]), "disproved": len(by_direction["disprove"])},
        "witness_timing_test": witness_stats(RUN / "counterexample_attempts.jsonl"),
        "witness_timing_development": witness_stats(RUN / "development/counterexample_attempts.jsonl"),
        "llm_generation": timings([r["generation_s"] for r in rows if tactic_for(r) == "llm"]),
        "llm_training_rows": n_llm_training,
        "model_fit": model.fit_metadata,
        "rows": result,
    }
    inputs = [RUN / "evaluation_plan.json", RUN / "manifest.json", target_file, *evaluations, *training]
    dump(RUN / "comparison_replay.json", {**report, "episodes": episodes, "input_sha256": {
        str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs
    }})
    dump(RUN / "experiment_summary.json", report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
