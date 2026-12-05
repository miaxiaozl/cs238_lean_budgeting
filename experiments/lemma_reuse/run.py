"""Time real Lean proofs of a family of equational implications, including composition."""
import argparse
import hashlib
import json
import random
import re
import sys
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "src"))
from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier

SOURCES = (2, 3)
HUB = 6
DESTINATIONS = (30, 42, 66, 78, 102, 114)
BASE = Statement("empty", "True", imports=("Lean",), opens=())


def definitions(periods):
    declarations = ["set_option maxRecDepth 8192"]
    for n in sorted(periods):
        term = "y"
        for _ in range(n):
            term = f"(op x {term})"
        declarations.append(f"def Law{n} {{A : Type}} (op : A → A → A) := ∀ x y : A, {term} = y")
    return "\n".join(declarations)


def name(edge):
    a, b = edge
    return f"period{a}to{b}"


def theorem(edge, composed):
    a, b = edge
    decl = f"theorem {name(edge)} {{A : Type}} (op : A → A → A) : Law{a} op → Law{b} op :="
    if composed:
        body = f"fun h => {name((HUB, b))} op ({name((a, HUB))} op h)"
    else:
        body = f"by\n  intro h x y\n  unfold Law{a} at h\n  simp only [h]"
    return f"{decl}\n  {body}\n#print axioms {name(edge)}"


class EpisodeLean(PersistentLeanVerifier):
    """Branch from the same prelude, retaining only this episode's certified edges."""

    def begin(self, prelude):
        self._ensure_base(BASE)
        self.env = self._base
        self.check(prelude)

    def check(self, source, names=()):
        reply = self._request({"cmd": source, "env": self.env}, 60)
        if "env" not in reply or self._errors(reply) or reply.get("sorries"):
            raise RuntimeError(f"Lean rejected:\n{source[:400]}\n{reply}")
        output = self._messages(reply)
        for label in names:
            match = re.search(rf"'{label}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", output)
            if not match or (match[1] and set(match[1].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}):
                raise RuntimeError(f"Missing or unapproved dependencies for {label}: {output}")
        self.env = reply["env"]


def consequences(proved, targets):
    return {e for e in targets if e not in proved and (e[0], HUB) in proved and (HUB, e[1]) in proved}


def choose(policy, proved, targets, edges, rank):
    if policy == "lemma_first":
        # This is a proposed route, not a learned planner. Same action menu as greedy.
        for edge in [(a, HUB) for a in SOURCES] + [(HUB, b) for b in sorted({b for _, b in targets})]:
            if edge not in proved:
                return edge
    def score(edge):
        after = proved | {edge}
        n = int(edge in targets) + len(consequences(after, targets))
        rewrites = edge[1] // edge[0]
        return (n / rewrites, -rank[edge])
    return max((e for e in edges if e not in proved), key=score)


def episode(policy, dests, seed):
    targets = {(a, b) for a in SOURCES for b in dests}
    edges = sorted(targets | {(a, HUB) for a in SOURCES} | {(HUB, b) for b in dests})
    random.Random(seed).shuffle(edges)
    rank = {e: i for i, e in enumerate(edges)}
    prelude = definitions(set(SOURCES + (HUB,) + dests))
    startup = perf_counter()
    session = EpisodeLean(ROOT / ".tools/mathlib", ROOT / ".tools/repl", ROOT / ".tools/elan/bin/lake",
                          elan_home=ROOT / ".tools/elan", heartbeats=2_000_000, startup_timeout_s=120)
    try:
        session.begin(prelude)
        start = perf_counter()
        trace, source = [], ["import Lean", "set_option maxHeartbeats 2000000", prelude]
        proved = set()
        while targets - proved:
            edge = choose(policy, proved, targets, edges, rank)
            direct = theorem(edge, False)
            session.check(direct, [name(edge)])
            source.append(direct)
            proved.add(edge)
            trace.append(dict(edge=edge, kind="search", elapsed_s=perf_counter()-start, targets=len(proved & targets)))
            for inferred in sorted(consequences(proved, targets)):
                derived = theorem(inferred, True)
                session.check(derived, [name(inferred)])
                source.append(derived)
                proved.add(inferred)
                trace.append(dict(edge=inferred, kind="compose", elapsed_s=perf_counter()-start, targets=len(proved & targets)))
        finish = perf_counter()
    finally:
        session.close()
    row = dict(policy=policy, seed=seed, destinations=dests, setup_s=start-startup,
               warm_s=finish-start, cold_s=finish-startup, trace=trace)
    return row, "\n\n".join(source) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pairs", type=int, default=8)
    parser.add_argument("--control", action="store_true", help="Use only the first destination (two targets).")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    dests = DESTINATIONS[:1] if args.control else DESTINATIONS
    cfg = dict(sources=SOURCES, hub=HUB, destinations=dests, requested_pairs=args.pairs,
               runner_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    manifest = args.output / "config.json"
    canonical = json.dumps(cfg, indent=2) + "\n"
    if manifest.exists() and manifest.read_text() != canonical:
        raise ValueError("Existing configuration differs. Choose a different output folder.")
    manifest.write_text(canonical)
    for seed in range(args.pairs):
        policies = ["greedy", "lemma_first"]
        if seed % 2:
            policies.reverse()
        for policy in policies:
            path = args.output / f"{seed:02d}_{policy}.json"
            if path.exists():
                continue
            row, source = episode(policy, dests, seed)
            (args.output / f"{policy}.lean").write_text(source)
            tmp = path.with_suffix(".tmp")
            tmp.write_text(json.dumps(row, indent=2) + "\n")
            tmp.replace(path)
            print(seed, policy, round(row["warm_s"], 3), "s warm", flush=True)


if __name__ == "__main__":
    main()
