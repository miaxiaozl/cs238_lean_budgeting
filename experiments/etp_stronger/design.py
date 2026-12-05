"""A fresh draw with the same shape stratification and syntax-only candidate rule."""
import json
import random
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "etp_holdout"
sys.path.insert(0, str(PREVIOUS))
from panel import catalogue, key, leaves, neighbors, visit

SEED = 2381206


def build():
    previous = json.loads((PREVIOUS / "design.json").read_text())
    excluded = {i for p in previous["panels"] for i in p["sources"] + p["destinations"] + p["hubs"]}
    laws = catalogue()
    lookup = {key(law): i for i, law in laws.items()}
    pool = [i for i, law in laws.items() if i not in excluded and len(leaves(law)) - 2 >= 2]
    random.Random(SEED).shuffle(pool)
    shapes = defaultdict(list)
    for i in pool:
        shapes[repr(visit(laws[i], lambda x: "v"))].append(i)
    panels = []
    used = set()
    for n in range(12):
        grouped = n % 2 == 1
        for first in pool:
            group = shapes[repr(visit(laws[first], lambda x: "v"))] if grouped else pool
            if first not in used and sum(i not in used for i in group) >= 5:
                break
        ids = [i for i in group if i not in used][:5]
        used.update(ids)
        panels.append(dict(panel=n, split="dev" if n < 4 else "test", sources=ids[:2],
                           destinations=ids[2:], sampling="same_shape" if grouped else "shuffled"))
    assert len(used) == 60 and not used & excluded
    for p in panels:
        support = Counter()
        for endpoint in p["sources"] + p["destinations"]:
            forms = {key(law) for law in neighbors(laws[endpoint])}
            support.update({lookup[k] for k in forms if k in lookup} - used - {1})
        ranked = sorted(support, key=lambda i: (-support[i],len(leaves(laws[i])),i))
        p["hubs"] = ranked[:2]
        assert len(p["hubs"]) == 2
    return dict(seed=SEED, previous_revision=previous["revision"], law_sha256=previous["law_sha256"],
                panels=panels, endpoints_excluded=sorted(excluded), repeats=2, primary_s=8,
                checkpoints_s=[1,3,8], workers=["original","strong"], methods=previous["methods"],
                primary="count at eight warm seconds, then time to match greedy's final yield per paired episode",
                route_audit="three paired repetitions of direct and both-leg routes, and shared-leg batches")


if __name__ == "__main__":
    target = HERE / "design.json"
    content = json.dumps(build(),indent=2) + "\n"
    if target.exists() and target.read_text() != content:
        raise ValueError("Refusing to replace an existing split")
    target.write_text(content)
