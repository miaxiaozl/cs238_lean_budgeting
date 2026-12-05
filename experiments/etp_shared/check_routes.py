"""Audit mathematical truth, then measure all worker-realizable shared routes."""
import argparse
import hashlib
import random
from collections import defaultdict

from trial import CONFIG, HERE, Panel, read, session, strong
from common import dump, sid
from panel import catalogue
from workers import name
from audit import read_labels, URL
from posthoc import measure


def observed_subsets(panel_id):
    subsets = defaultdict(set)
    for directory in ("runs", "confirm"):
        for f in (HERE / directory).glob(f"p{panel_id}_*.json"):
            grouped = defaultdict(set)
            for a in read(f)["trace"]:
                if a.get("credit") and a["status"] == "certified":
                    for target, hub in a["derived"].items():
                        grouped[hub].add(target)
            for hub, targets in grouped.items():
                subsets[hub].add(tuple(sorted(targets)))
    return subsets


def audit(path):
    assert len(list((HERE/"runs").glob("p*.json"))) == 48
    assert (HERE/"confirm/selected.json").exists()
    laws = catalogue()
    panels = [Panel(p, laws) for p in CONFIG["panels"] if p["split"] == "test"]
    out = HERE / "audit"
    out.mkdir(exist_ok=True)
    edges = {e for p in panels for e in p.edges.values()}
    release = out / "published.json"
    with open(path, "rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if release.exists():
        official = read(release)
        assert official["sha256"] == digest and set(official["labels"]) == {sid(e) for e in edges}
    else:
        yes, n = read_labels(path, edges)
        official = dict(url=URL, sha256=digest, rows=n, labels={sid(e):e in yes for e in sorted(edges)})
        dump(release, official)
    labels = official["labels"]
    lean = session()
    try:
        for panel in panels:
            n = panel.p["panel"]
            lean.begin(panel.prelude)
            base = lean.env
            path = out / f"p{n}.json"
            if not path.exists():
                facts = {}
                for action in panel.actions:
                    lean.env = base
                    k = action.statement_id
                    edge = panel.edges[k]
                    cert = strong(laws, edge, action.direction)
                    if cert:
                        assert labels[k] == (action.direction == "prove")
                        lean.check(cert, [name(edge, action.direction)])
                        facts[k] = action.direction
                routes = {t: [h for a,b,h in leg if facts.get(a) == facts.get(b) == "prove"]
                          for t,leg in panel.legs.items()}
                valid = {t: [h for a,b,h in leg if labels[a] and labels[b]] for t,leg in panel.legs.items()}
                dump(path, dict(facts=facts, proven_routes=routes, valid_routes=valid))
            a = read(path)
            actual = observed_subsets(n)
            cases = {}
            for h in panel.p["hubs"]:
                viable = {t for t, hubs in a["proven_routes"].items() if h in hubs}
                comparable = {t for t in viable if t in a["facts"]}
                unique = actual[h] | {tuple(sorted(viable)), tuple(sorted(comparable))}
                for targets in sorted(unique):
                    if targets:
                        assert set(targets) <= viable
                        cases[h, targets] = dict(all_viable=set(targets) == viable,
                                                 all_direct_comparable=set(targets) == comparable,
                                                 used_in_run=targets in actual[h])
            items = sorted(cases)
            for rep in range(6):
                sequence = items.copy()
                random.Random(6231+n*17+rep).shuffle(sequence)
                for h, targets in sequence:
                    dest = out / f'p{n}_hub{h}_{"-".join(t.split("_")[1] for t in targets)}.json'
                    data = read(dest) if dest.exists() else dict(panel=n,hub=h,targets=targets,**cases[h,targets], pairs=[])
                    if any(r["repeat"] == rep for r in data["pairs"]):
                        continue
                    source, = panel.p["sources"]
                    through = [((source,h), "prove", [])]
                    direct = []
                    for target in targets:
                        edge = panel.edges[target]
                        direct.append((edge, "prove", []))
                        through.append(((h,edge[1]), "prove", [(edge,h)]))
                    order = ("direct","through") if (rep+n+h)%2==0 else ("through","direct")
                    row = {"repeat":rep}
                    for mode in order:
                        result = measure(lean, base, panel, laws, strong, direct if mode=="direct" else through)
                        for action in result["actions"]:
                            assert action["ok"] == (a["facts"].get(action["edge"])=="prove")
                        row[mode]=result
                    data["pairs"].append(row)
                    dump(dest, data)
            print(f'Panel {n} audited, {len(items)} route comparisons',flush=True)
    finally:
        lean.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("closure")
    audit(parser.parse_args().closure)
