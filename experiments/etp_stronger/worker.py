"""Proof-producing bounded congruence closure, with the original prover as fallback."""
from collections import defaultdict, deque
from itertools import islice, product

from design import PREVIOUS
from completion import superpose
from panel import leaves, visit
from workers import args, certify as original, expr, match, name, prop


def subterms(term):
    yield term
    if isinstance(term, tuple):
        yield from subterms(term[0])
        yield from subterms(term[1])


class Closure:
    def __init__(self):
        self.parent = {}
        self.size = {}
        self.forest = defaultdict(list)
        self.reasons = []

    def add(self, t):
        if t not in self.parent:
            if isinstance(t,tuple):
                self.add(t[0])
                self.add(t[1])
            self.parent[t] = t
            self.size[t] = 1

    def root(self,t):
        while self.parent[t] != t:
            self.parent[t] = self.parent[self.parent[t]]
            t = self.parent[t]
        return t

    def union(self,a,b,reason):
        x,y = self.root(a),self.root(b)
        if x == y:
            return False
        if self.size[x] < self.size[y]:
            x,y = y,x
        self.parent[y] = x
        self.size[x] += self.size[y]
        n = len(self.reasons)
        self.reasons.append((a,b,reason))
        self.forest[a].append((b,n,True))
        self.forest[b].append((a,n,False))
        return True

    def path(self,a,b):
        if a == b:
            return []
        queue = deque([a])
        parent = {a:None}
        while queue:
            x = queue.popleft()
            for y,n,forward in self.forest[x]:
                if y in parent:
                    continue
                parent[y] = (x,n,forward)
                if y == b:
                    result = []
                    while y != a:
                        y,i,d = parent[y]
                        result.append((i,d))
                    return result[::-1]
                queue.append(y)
        raise ValueError("Missing path inside equivalence class")

    def close(self):
        changed = True
        while changed:
            signatures = {}
            changed = False
            for t in self.parent:
                if isinstance(t,str):
                    continue
                signature = (self.root(t[0]), self.root(t[1]))
                other = signatures.setdefault(signature,t)
                if self.root(t) != self.root(other):
                    children = [self.path(a,b) for a,b in zip(t,other)]
                    changed |= self.union(t,other,("congr",children))

    def proof(self,goal):
        lines = []
        used = {}
        def chain(path):
            proof = None
            for n,forward in path:
                label = explain(n)
                term = label if forward else f"(Eq.symm {label})"
                proof = term if proof is None else f"(Eq.trans {proof} {term})"
            return proof or "rfl"
        def explain(n):
            if n not in used:
                a,b,(kind,arg) = self.reasons[n]
                if kind == "inst":
                    body = "h " + " ".join(expr(v) for v in arg)
                else:
                    p,q = (chain(path) for path in arg)
                    body = f"congr (congrArg op {p}) {q}"
                label = f"step{len(used)}"
                used[n] = label
                lines.append(f"have {label} : {expr(a)} = {expr(b)} := {body}")
            return used[n]
        final = chain(self.path(*goal))
        return lines+[f"exact {final}"]


def substitutions(law,goal,names):
    variables = args(goal)
    terms = sorted(set(subterms(goal[0])) | set(subterms(goal[1])),key=lambda t:(-len(leaves(t)),repr(t)))
    for term in terms:
        for side in law:
            env = {}
            if match(side,term,env):
                missing = [v for v in names if v not in env]
                for rest in islice(product(variables,repeat=len(missing)),16):
                    mapping = env | dict(zip(missing,rest))
                    yield tuple(mapping[v] for v in names)
    yield from islice(product(variables,repeat=len(names)),160)
    base = variables[:2]
    binary = list(product(base,repeat=2))
    for values in product(base,repeat=len(names)-1):
        for i in range(len(names)):
            for composite in binary:
                yield values[:i]+(composite,)+values[i:]
    pool = terms[:7]
    yield from product(pool,repeat=len(names))


def ground(law,goal):
    cc = Closure()
    for term in goal:
        cc.add(term)
    assigned = set()
    names = args(law)
    for assignment in substitutions(law,goal,names):
        if assignment in assigned:
            continue
        assigned.add(assignment)
        m = dict(zip(names,assignment))
        a,b = (visit(t,m.__getitem__) for t in law)
        cc.add(a)
        cc.add(b)
        cc.union(a,b,("inst",assignment))
        if len(assigned) in (1,4,12,32,64,128,256,512) or cc.root(goal[0])==cc.root(goal[1]):
            cc.close()
            if cc.root(goal[0])==cc.root(goal[1]):
                return cc.proof(goal)
        if len(assigned) >= 512:
            break
    cc.close()
    if cc.root(goal[0])==cc.root(goal[1]):
        return cc.proof(goal)
    return None


def strong(laws,edge,direction):
    if direction != "prove":
        return original(laws,edge,direction)
    a,b = edge
    source,goal = laws[a],laws[b]
    # Proving an unrestricted equality under the premise settles any equation.
    # Search this inside every call; no result is carried across policy actions.
    singleton = ground(source,("p","q"))
    if singleton:
        body = ["have collapse : ∀ p q : A, p = q := by", "  intro p q"]
        body.extend("  "+s for s in singleton)
        body.append("exact collapse _ _")
    else:
        body = superpose(source,goal)
        if body is None:
            body = ground(source,goal)
        if body is None:
            return original(laws,edge,direction)
    label = name(edge,direction)
    lines = [f"theorem {label} : {prop(edge)} := by",f"  intro A op h {' '.join(args(goal))}"]
    return "\n".join(lines+["  "+s for s in body]+[f"#print axioms {label}"])
