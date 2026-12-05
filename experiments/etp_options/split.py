"""Draw with the previous syntax and finite-model rules, excluding all earlier endpoints."""
import copy
import json
import sys
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "etp_shared"
sys.path.insert(0, str(SHARED))
import shared_set
from shared_set import Index, OLD, STRONG
from common import dump

METHODS = ["greedy_atomic", "greedy_option", "pomcp_atomic", "pomcp_option"]

def read(path):
    return json.loads(path.read_text())

def build():
    idx = Index()
    excluded = {i for folder in (OLD, STRONG, SHARED)
                for p in read(folder/"design.json")["panels"]
                for i in p["sources"] + p["destinations"] + p["hubs"]}
    fresh = copy.copy(idx)
    fresh.laws = {i:law for i,law in idx.laws.items() if i not in excluded}
    with patch.object(shared_set, "SEED", 2381208):
        result = shared_set.draw(fresh)
    result.update(previous_excluded=sorted(excluded), methods=METHODS, repeats=2, cold_budget_s=15,
        primary="Return time with the full same nonempty set of verified targets or a superset. Check aggregate time and coverage, total and after startup.",
        early="Commit as the first or second policy decision, with at least seven of eight targets unverified. Credit an early reused lemma only if it produces at least two targets in that option.",
        confirmation="Four fresh balanced repetitions of all methods on each panel with any early reused POMCP option beating both greedy baselines on return and last common certificate, cold and after startup, at equal or superset yield. Report all repetitions.",
        audit="After timing, check every verdict against the public ETP release and independently replay all Lean certificates.")
    ids = [i for p in result["panels"] for i in p["sources"]+p["destinations"]]
    assert len(ids)==len(set(ids))==108 and not excluded.intersection(ids)
    assert all(len(p["hubs"])==3 for p in result["panels"])
    return result

if __name__ == "__main__":
    out=HERE/"design.json"
    config=build()
    if out.exists() and read(out)!=config:
        raise ValueError("Frozen split changed")
    dump(out,config)
