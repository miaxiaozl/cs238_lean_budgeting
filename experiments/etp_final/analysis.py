"""Validate all scheduled runs, replay their Lean declarations, and report paired effects."""
import argparse
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np
from evaluation import HERE, LEAN, RUNS, SCORER, SCORED, completed, read, sha
from common import Panel, dump, sid
from audit import read_labels
from panel import catalogue
import analyze_scored


def replay(paths):
    checks = 0
    with TemporaryDirectory() as temp:
        batch = Path(temp) / "Replay.lean"
        for offset in range(0, len(paths), 12):
            files = paths[offset:offset + 12]
            parts = ["import Lean"]
            expected = set()
            for i, file in enumerate(files):
                source = file.read_text().removeprefix("import Lean\n")
                parts.extend([f"namespace Trial{i}", source, f"end Trial{i}"])
                expected.update(f"Trial{i}.{name}" for name in re.findall(r"^#print axioms (\w+)$", source, re.M))
            batch.write_text("\n".join(parts))
            result = subprocess.run([str(LEAN), "-j1", str(batch)], capture_output=True, text=True)
            if result.returncode:
                raise RuntimeError(f"Lean replay failed at {files[0].name}: {result.stdout[-2400:]} {result.stderr[-400:]}")
            declared = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                                  result.stdout, re.M)
            assert len(declared) == len(expected) and {k for k, _ in declared} == expected
            assert all(not deps or set(deps.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
                       for _, deps in declared)
            checks += len(declared)
    return dict(files=len(paths), axiom_checks=checks,
                lean=subprocess.check_output([str(LEAN), "--version"], text=True).strip(),
                hashes={f.name: sha(f) for f in paths})


def summarize(rows, labels):
    reached = [t for row in rows for t in row["achieved"]]
    derived_by_run = [{t for a in r["attempts"] if a["credit"] for t in a["derived"]} for r in rows]
    return dict(episodes=len(rows), seconds=sum(r["return_s"] for r in rows),
                targets=len(reached), distinct_targets=len(set(reached)),
                proofs=sum(labels[t] for t in reached), disproofs=sum(not labels[t] for t in reached),
                distinct_proofs=sum(labels[t] for t in set(reached)),
                distinct_disproofs=sum(not labels[t] for t in set(reached)),
                setup_s=sum(r["setup_s"] for r in rows),
                after_setup_s=sum(r["return_s"] - r["setup_s"] for r in rows),
                decision_s=sum(d["choice_s"] for r in rows for d in r["decisions"]),
                worker_s=sum(a["tool_s"] for r in rows for a in r["attempts"]),
                composed=sum(map(len, derived_by_run)), distinct_composed=len(set.union(*derived_by_run)),
                premises_with_composition=len({r["panel"] for r, targets in zip(rows, derived_by_run) if targets}),
                option_composed=sum(len(d["derived"]) for r in rows for d in r["decisions"] if d["kind"]=="option"),
                full_episodes=sum(len(r["achieved"]) == 8 for r in rows),
                empty_episodes=sum(not r["achieved"] for r in rows),
                startup_expired=sum(r["setup_s"] >= 15 for r in rows),
                late_worker_calls=sum(not a["credit"] for r in rows for a in r["attempts"]))


def interval(values, resamples):
    values = np.asarray(values)
    lo, hi = np.percentile(values[resamples].mean(axis=1), [2.5, 97.5])
    return dict(mean=float(values.mean()), lower=float(lo), upper=float(hi))


def analyze(closure):
    cfg = read(HERE / "design.json")
    assert all(sha(HERE.parents[1] / k) == digest for k, digest in read(HERE / "manifest.json").items())
    for spec in cfg["schedule"]:
        assert completed(RUNS, spec, cfg["seeds"][spec["rep"]])
    paths = sorted(RUNS.glob("p*.json"))
    assert len(paths) == len(cfg["schedule"]) == 240
    assert sha(closure) == read(SCORER / "dev/published.json")["sha256"]
    laws = catalogue()
    panels = [Panel(p, laws) for p in cfg["panels"]]
    edges = {edge for panel in panels for edge in panel.edges.values()}
    positive, n = read_labels(closure, edges)
    labels = {sid(edge): edge in positive for edge in sorted(edges)}
    with patch.object(analyze_scored, "HERE", HERE):
        rows = [analyze_scored.live(path, labels) for path in paths]
    lookup = {(r["panel"], r["rep"], r["method"]): r for r in rows}
    assert len(lookup) == len(rows)
    by_premise = []
    for panel in panels:
        idx = panel.p["panel"]
        pairs = []
        for rep, seed in enumerate(cfg["seeds"]):
            g, p = (lookup[idx, rep, m] for m in SCORED)
            assert g["seed"] == p["seed"] == seed
            for key in ["initial_scores", "direct_scores"]:
                assert g[key] == p[key] == lookup[idx, 0, SCORED[0]][key]
            pairs.append(dict(seed=seed, seconds=p["return_s"] - g["return_s"],
                              targets=len(p["achieved"]) - len(g["achieved"]),
                              after_setup_s=(p["return_s"] - p["setup_s"]) - (g["return_s"] - g["setup_s"]),
                              same_targets=p["achieved"].keys() == g["achieved"].keys()))
        by_premise.append(dict(premise=panel.p["sources"][0], pairs=pairs,
                               **{k:np.mean([pair[k] for pair in pairs]).item()
                                  for k in ["seconds","targets","after_setup_s"]}))
    draws = np.random.default_rng(2381211).integers(40, size=(100000,40))
    differences = {key: interval([row[key] for row in by_premise], draws)
                   for key in ["seconds","targets","after_setup_s"]}
    differences["coverage_percentage_points"] = {k:100*v/8 for k,v in differences["targets"].items()}
    def groups(subset):
        return {m: summarize([r for r in subset if r["method"] == m], labels) for m in SCORED}
    targets = {sid(t) for panel in panels for t in panel.targets}
    assert len(targets) == 320
    data = dict(premises=40, distinct_requested=len(targets), scored_requests_per_policy=960,
                true_targets=sum(labels[t] for t in targets), closure_sha256=sha(closure),
                closure_entries=n, totals=groups(rows),
                by_seed={str(s):groups([r for r in rows if r["seed"] == s]) for s in cfg["seeds"]},
                paired_differences=differences, by_premise=by_premise,
                identical_target_pairs=sum(x["same_targets"] for r in by_premise for x in r["pairs"]),
                shared_distinct_targets=len(set.intersection(*[
                    {t for r in rows if r["method"] == m for t in r["achieved"]} for m in SCORED])))
    proof_paths = [p.with_suffix(".lean") for p in paths]
    verification = replay(proof_paths)
    dump(HERE / "verification.json", verification)
    dump(HERE / "summary.json", data)
    print(f"Replayed {verification['files']} files and checked {verification['axiom_checks']} declarations.")
    print(data["totals"], data["paired_differences"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("closure", type=Path)
    analyze(parser.parse_args().closure)
