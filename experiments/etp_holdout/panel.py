"""Freeze law-disjoint panels and propose intermediate laws from syntax alone."""
import hashlib
import itertools
import json
import random
import re
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
REV = "8328d7670ca8db44e00e33bd0e484853d8409bdf"
SEED = 2381205


def parse(s):
    tokens = iter(re.findall(r"[a-z]|[()◇]", s))
    def atom():
        t = next(tokens)
        if t != "(":
            return t
        a = atom()
        assert next(tokens) == "◇"
        b = atom()
        assert next(tokens) == ")"
        return (a,b)
    tree = atom()
    if (t := next(tokens,None)) is not None:
        assert t == "◇"
        tree = (tree,atom())
    assert next(tokens,None) is None
    return tree


def leaves(t):
    return [t] if isinstance(t,str) else leaves(t[0]) + leaves(t[1])


def visit(t, leaf):
    return leaf(t) if isinstance(t,str) else tuple(visit(c,leaf) for c in t)


def key(eq):
    forms = []
    for a,b in (eq,eq[::-1]):
        names = {}
        def rename(x):
            return names.setdefault(x,len(names))
        forms.append(repr((visit(a,rename),visit(b,rename))))
    return min(forms)


def prune(t):
    if isinstance(t,tuple):
        a,b = t
        yield a
        yield b
        yield from ((v,b) for v in prune(a))
        yield from ((a,v) for v in prune(b))


def neighbors(eq):
    a,b = eq
    yield from ((v,b) for v in prune(a))
    yield from ((a,v) for v in prune(b))
    for x,y in itertools.combinations(sorted(set(leaves(eq))),2):
        yield visit(eq,lambda v: x if v==y else v)


def catalogue():
    lines=(HERE/'equations.txt').read_text().splitlines()
    assert len(lines)==4694
    return {i: tuple(parse(s) for s in line.split(" = ")) for i,line in enumerate(lines,1)}


def main():
    laws=catalogue()
    lookup={key(eq):i for i,eq in laws.items()}
    rng=random.Random(SEED)
    pool=[i for i,eq in laws.items() if len(leaves(eq))-2>=2]
    rng.shuffle(pool)
    groups=defaultdict(list)
    def shape(eq):
        return repr(visit(eq,lambda x:"v"))
    for i in pool:
        groups[shape(laws[i])].append(i)
    panels=[]
    used=set()
    for index in range(12):
        grouped=index%2==1
        first=next(i for i in pool if i not in used and
                   (not grouped or sum(j not in used for j in groups[shape(laws[i])])>=5))
        source=groups[shape(laws[first])] if grouped else pool
        ids=[i for i in source if i not in used][:5]
        used.update(ids)
        panels.append(dict(panel=index,split="dev" if index<4 else "test",sampling="same_shape" if grouped else "shuffled",
                           sources=ids[:2],destinations=ids[2:]))
    for panel in panels:
        ids=panel["sources"]+panel["destinations"]
        candidates=Counter()
        for i in ids:
            forms={key(e) for e in neighbors(laws[i])}
            reachable={lookup[k] for k in forms if k in lookup}
            candidates.update(reachable-used-{1})
        ranked=sorted(candidates,key=lambda j:(-candidates[j],len(leaves(laws[j])),j))
        assert len(ranked)>=2
        panel["hubs"]=ranked[:2]
        panel["candidate_support"]={j:candidates[j] for j in ranked[:2]}
    config=dict(revision=REV,law_sha256=hashlib.sha256((HERE/'equations.txt').read_bytes()).hexdigest(),
                seed=SEED,panels=panels,horizons_s=[1,3,8],primary_s=8,repeats=2,
                methods=["greedy","midpoint","graph_pomcp"],max_direct_proof_nodes=220)
    (HERE/'design.json').write_text(json.dumps(config,indent=2)+'\n')


if __name__=="__main__":
    main()
