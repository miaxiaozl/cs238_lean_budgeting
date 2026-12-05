"""Draw fresh shared-premise ETP tasks without implication labels or worker calls."""
import json
import random
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "etp_holdout"
STRONG = HERE.parent / "etp_stronger"
sys.path[:0] = [str(STRONG), str(OLD)]
from common import dump
from panel import catalogue, key, leaves, neighbors
from workers import holds

SEED = 2381207
METHODS = ["greedy", "midpoint", "graph_pomcp"]


class Index:
    def __init__(self):
        self.laws = catalogue()
        lookup = {key(eq): i for i, eq in self.laws.items()}
        self.size = {i: len(leaves(eq)) - 2 for i, eq in self.laws.items()}
        self.models = {i: sum(1 << mask for mask in range(16) if holds(eq, mask))
                       for i, eq in self.laws.items()}
        self.near = {}
        for i, eq in self.laws.items():
            forms = {key(form) for form in neighbors(eq)}
            self.near[i] = {lookup[k] for k in forms if k in lookup} - {1, i}

    def compatible(self, a, b):
        return self.models[a] & ~self.models[b] == 0

    def propose(self, panel, excluded):
        s, = panel["sources"]
        targets = panel["destinations"]
        candidates = set.union(self.near[s], *(self.near[t] for t in targets)) - excluded
        candidates = [h for h in candidates if self.compatible(s, h)]
        def priority(h):
            destinations = [t for t in targets if self.compatible(h, t)]
            support = sum(h in self.near[t] for t in destinations)
            return (-support, -len(destinations), -(h in self.near[s]), self.size[h], h)
        return sorted(candidates, key=priority)[:3]


def draw(idx):
    prior = [json.loads((folder / "design.json").read_text()) for folder in (OLD, STRONG)]
    old = {i for design in prior for p in design["panels"]
           for i in p["sources"] + p["destinations"] + p["hubs"]}
    rng = random.Random(SEED)
    pool = sorted(i for i in idx.laws if i not in old and idx.models[i] and idx.size[i] >= 2)
    rng.shuffle(pool)
    used = set()
    panels = []
    for n in range(12):
        for s in pool:
            if s in used or idx.size[s] < 3:
                continue
            compatible = [t for t in pool if t not in used and t != s and idx.compatible(s,t)]
            if len(compatible) < 8:
                continue
            # Half of the conclusions are close syntactically. Half are sampled
            # from the remaining compatible laws in the seeded random order.
            nearest = sorted(compatible, key=lambda t: -len(idx.near[s] & idx.near[t]))[:4]
            targets = nearest + [t for t in compatible if t not in nearest][:4]
            break
        else:
            raise ValueError("Insufficient fresh panels")
        used.update([s, *targets])
        witness = next(k for k in range(16) if idx.models[s] & (1 << k))
        panels.append(dict(panel=n, split="dev" if n < 4 else "test", sources=[s],
                           destinations=targets, witness_mask=witness))
    for p in panels:
        p["hubs"] = idx.propose(p, used)
        assert p["hubs"]
    assert len(used) == len(panels)*9 and not used & old
    return dict(seed=SEED, previous_excluded=sorted(old), panels=panels, methods=METHODS,
                repeats=2, cold_budget_s=15, catalogue_revision=prior[0]["revision"],
                metric="Total elapsed time and certified targets. Compare time to the same count and time to return at equal yield. Check exact target sets. A full win completes all eight earlier.",
                confirmation="If midpoint beats greedy at equal or greater yield while using a composed certificate, repeat that panel four times with fresh paired seeds, including midpoint with direct actions only.",
                audit="After live runs, compare with published answers, exhaust the worker menu and time each viable shared route against direct proof with six alternating paired repeats.")


if __name__ == "__main__":
    path = HERE / "design.json"
    design = draw(Index())
    if path.exists() and json.loads(path.read_text()) != design:
        raise ValueError("Existing split differs")
    dump(path, design)
