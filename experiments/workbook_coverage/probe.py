"""Check bounded numeric disproofs on the already evaluated Workbook panel."""

import hashlib
import json
import os
import re
import signal
import subprocess
from pathlib import Path

from lean_budgeting.counterexample import scalar_binders, witness_search
from lean_budgeting.schema import Statement
from lean_budgeting.verifier import ALLOWED_AXIOMS


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ORIGINAL = ROOT / "results/workbook30_escalation"
AXIOM_REPORT = re.compile(r"'(workbook_\d+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def read_rows(path):
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def certified_in(filename):
    return {
        row["statement_id"] for row in read_rows(ORIGINAL / filename)
        if row["verification"]["status"] == "certified"
    }


def batch():
    statements = [Statement.from_dict(row) for row in read_rows(ORIGINAL / "test_targets.jsonl")]
    cheap = certified_in("symbolic_attempts.jsonl")
    sections = ["import Mathlib", "set_option maxHeartbeats 200000",
                "set_option linter.unreachableTactic false",
                "set_option linter.unnecessarySeqFocus false"]
    attempted = []
    for statement in statements:
        if statement.id in cheap:
            continue
        domains = scalar_binders(statement.proposition)
        if 1 <= len(domains) <= 4:
            attempted.append(statement.id)
            sections.append("open " + " ".join(statement.opens) + " in")
            sections.append(f"theorem {statement.id} : ¬ ({statement.proposition}) := by")
            sections.extend("  " + line for line in witness_search(domains).splitlines())
            sections.append(f"#print axioms {statement.id}")
    return "\n".join(sections) + "\n", attempted


def summarize(source, attempted, log, returncode):
    if returncode not in (0, 1):
        raise RuntimeError(f"Lean ended unexpectedly with exit status {returncode}")
    reports = {
        name: {item.strip() for item in axioms.split(",") if item.strip()}
        for name, axioms in AXIOM_REPORT.findall(log)
    }
    if reports.keys() != set(attempted):
        raise RuntimeError("Lean did not emit a complete axiom audit")
    certified = [name for name in attempted if reports[name] <= ALLOWED_AXIOMS]
    symbolic = certified_in("symbolic_attempts.jsonl")
    model = certified_in("llm_attempts.jsonl")
    prior = symbolic | model
    extended = symbolic | set(certified)
    return {
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "attempted_ids": attempted,
        "certified_disproof_ids": certified,
        "new_disproof_ids": sorted(set(certified) - prior),
        "prior_combined_coverage": len(prior),
        "symbolic_coverage_with_witness_search": len(extended),
        "combined_coverage_with_witness_search": len(extended | model),
        "model_only_ids_with_witness_search": sorted(model - extended),
        "axiom_reports": {name: sorted(axioms) for name, axioms in reports.items()},
    }


def main():
    tools = ROOT / ".tools"
    source, attempted = batch()
    source_path = HERE / "witness_batch.lean"
    source_path.write_text(source)
    print(f"Checking {len(attempted)} negated Workbook statements in Lean", flush=True)
    process = subprocess.Popen(
        [tools / "elan/bin/lake", "env", "lean", source_path],
        cwd=tools / "mathlib", env={**os.environ, "ELAN_HOME": str(tools / "elan")},
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True,
    )
    try:
        log, _ = process.communicate(timeout=600)
    except BaseException:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait()
        raise
    (HERE / "witness_batch.log").write_text(log)
    summary = summarize(source, attempted, log, process.returncode)
    (HERE / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Certified {len(summary['certified_disproof_ids'])} numeric disproofs.")


if __name__ == "__main__":
    main()
