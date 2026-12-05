"""Live one- and two-step proof allocation on a finite equational example."""
import argparse
import hashlib
import json
import random
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from time import perf_counter

from run import EpisodeLean, ROOT

PRELUDE = """set_option maxRecDepth 100000
def twice (x : Fin 31) : Fin 31 := ⟨(2*x.val)%31, Nat.mod_lt _ (by decide)⟩
def shift (x : Fin 31) : Fin 31 := ⟨(x.val+1)%31, Nat.mod_lt _ (by decide)⟩
def steps (f : Fin 31 → Fin 31) : Nat → Fin 31 → Fin 31
  | 0, x => x
  | n+1, x => f (steps f n x)
def F := steps twice 5
def G := steps shift 31"""
WORDS = tuple(sorted({"".join(w) for w in permutations("FFGG")}))
P = 0.5


def reduces(word, rules):
    """Enumerate all substring deletions justified by checked identity lemmas."""
    if not word:
        return True
    for rule in rules:
        for i in range(len(word) - len(rule) + 1):
            if word.startswith(rule, i) and reduces(word[:i] + word[i+len(rule):], rules):
                return True
    return False


def choose(depth, proved, tried, targets, ordered):
    @lru_cache(None)
    def prediction(facts, attempted, horizon):
        resolved = sum(reduces(t, facts) for t in targets)
        candidates = [w for w in ordered if w not in attempted and not reduces(w, facts)]
        if not horizon or resolved == len(targets) or not candidates:
            return (resolved, 0), None
        best, chosen = (-1, -1), None
        for word in candidates:
            next_tried = attempted | {word}
            yes = facts | {word}
            future_yes = prediction(yes, next_tried, horizon-1)[0][0]
            future_no = prediction(facts, next_tried, horizon-1)[0][0]
            immediate = sum(reduces(t, yes) for t in targets) - resolved
            score = (P*future_yes + (1-P)*future_no, immediate)
            if score > best:
                best, chosen = score, word
        return best, chosen
    return prediction(frozenset(proved), frozenset(tried), depth)[1]


def declaration(word, facts, derived):
    term = "x"
    for letter in reversed(word):
        term = f"{letter} ({term})"
    cert = f"cert{word}"
    rules = ", ".join("cert" + f for f in sorted(facts))
    if derived:
        proof = f"by intro x; simp only [{rules}]"
    elif any(f in word for f in facts):
        # Apply known identities before invoking the same finite decision procedure.
        proof = f"by\n  try simp only [{rules}]\n  all_goals decide"
    else:
        proof = "by decide"
    return f"theorem {cert} : ∀ x : Fin 31, {term} = x := {proof}\n#print axioms {cert}"


def episode(depth, seed, targets):
    started = perf_counter()
    session = EpisodeLean(ROOT / ".tools/mathlib", ROOT / ".tools/repl", ROOT / ".tools/elan/bin/lake",
                          elan_home=ROOT / ".tools/elan", heartbeats=16_000_000, startup_timeout_s=120)
    try:
        session.begin(PRELUDE)
        warm = perf_counter()
        ordered = [*targets, "F", "G"]
        random.Random(seed).shuffle(ordered)
        facts, tried = set(), set()
        trace, source = [], ["import Lean", "set_option maxHeartbeats 16000000", PRELUDE]
        while any(t not in facts for t in targets):
            word = choose(depth, facts, tried, targets, ordered)
            tried.add(word)
            # A request includes the theorem and all predicted deductions. No
            # progress is credited until Lean has checked every declaration.
            consequences = sorted(w for w in targets if w not in facts and w != word and reduces(w, facts | {word}))
            declarations = [declaration(word, facts, False)]
            declarations.extend(declaration(w, facts | {word}, True) for w in consequences)
            src = "\n".join(declarations)
            session.check(src, ["cert"+w for w in [word, *consequences]])
            source.append(src)
            facts.update([word, *consequences])
            trace.append(dict(action=word, derived=consequences, targets=sum(t in facts for t in targets),
                              elapsed_s=perf_counter()-warm))
        finish = perf_counter()
    finally:
        session.close()
    return dict(depth=depth, seed=seed, targets=targets, warm_s=finish-warm, setup_s=warm-started,
                cold_s=finish-started, trace=trace), "\n\n".join(source) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pairs", type=int, default=8)
    parser.add_argument("--target-count", type=int, choices=(1, 2, 3, 4, 5, 6), default=6)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    targets = WORDS[:args.target_count]
    cfg = dict(targets=targets, optional_lemmas=["F","G"], success_prior=P, pairs=args.pairs,
               source_hashes={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in (Path(__file__), Path(__file__).with_name("run.py"))})
    manifest = args.output / "config.json"
    canonical = json.dumps(cfg, indent=2) + "\n"
    if manifest.exists() and manifest.read_text() != canonical:
        raise ValueError("Existing configuration differs. Choose a different output folder.")
    manifest.write_text(canonical)
    for seed in range(args.pairs):
        for depth in ((1,2) if seed%2==0 else (2,1)):
            path = args.output / f"{seed:02d}_depth{depth}.json"
            if path.exists():
                continue
            row, source = episode(depth, seed, targets)
            (args.output / f"depth{depth}.lean").write_text(source)
            tmp = path.with_suffix(".tmp")
            tmp.write_text(json.dumps(row, indent=2) + "\n")
            tmp.replace(path)
            print(seed, depth, round(row["warm_s"],3), [(s["action"],s["targets"]) for s in row["trace"]], flush=True)


if __name__ == "__main__":
    main()
