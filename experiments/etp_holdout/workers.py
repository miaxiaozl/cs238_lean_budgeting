"""Small equational rewrite prover and exhaustive two-element countermodel finder."""
from collections import deque
from itertools import product

from panel import leaves, visit


def expr(t):
    return t if isinstance(t,str) else f"(op {expr(t[0])} {expr(t[1])})"


def args(eq):
    return sorted(set(leaves(eq)))


def prelude(laws, ids):
    out=["set_option maxRecDepth 8192"]
    for i in sorted(ids):
        a,b=laws[i]
        out.append(f"def L{i} (A : Type) (op : A → A → A) := ∀ {' '.join(args((a,b)))} : A, {expr(a)} = {expr(b)}")
    for mask in range(16):
        values=["true" if mask & (1<<v) else "false" for v in range(4)]
        out.append(f"def m{mask} (a b : Bool) := if a then (if b then {values[3]} else {values[2]}) else (if b then {values[1]} else {values[0]})")
    return "\n".join(out)


def prop(edge):
    a,b=edge
    return f"(∀ (A : Type) (op : A → A → A), L{a} A op → L{b} A op)"


def match(pattern, term, env):
    if isinstance(pattern,str):
        return env.setdefault(pattern,term)==term
    return isinstance(term,tuple) and match(pattern[0],term[0],env) and match(pattern[1],term[1],env)


def expansions(t, law, variables, wraps=()):
    for s,d,inverse in ((law[0],law[1],False),(law[1],law[0],True)):
        env={}
        if not match(s,t,env):
            continue
        missing=sorted(set(args(law))-env.keys())
        for replacement in product(variables,repeat=len(missing)):
            subst=env|dict(zip(missing,replacement))
            target=visit(d,subst.__getitem__)
            if target==t:
                continue
            proof="(h "+" ".join(expr(subst[x]) for x in args(law))+")"
            if inverse:
                proof=f"(Eq.symm {proof})"
            if wraps:
                context="hole"
                for direction,other in reversed(wraps):
                    context=(context,other) if direction==0 else (other,context)
                proof=f"(congrArg (fun hole => {expr(context)}) {proof})"
            yield target,proof
    if isinstance(t,tuple):
        for a,p in expansions(t[0],law,variables,wraps+((0,t[1]),)):
            yield (a,t[1]),p
        for b,p in expansions(t[1],law,variables,wraps+((1,t[0]),)):
            yield (t[0],b),p


def rewrite(law, goal, cap=220):
    """Two-frontier breadth-first search on instances of the given equality."""
    variables=args(goal)
    bound=max(len(leaves(goal[0])),len(leaves(goal[1])))+2
    seen=[{goal[0]:"rfl"},{goal[1]:"rfl"}]
    queue=[deque([goal[0]]),deque([goal[1]])]
    if goal[0]==goal[1]:
        return "rfl"
    turn=0
    while any(queue) and sum(map(len,seen))<cap:
        side=turn%2 if queue[turn%2] else 1-turn%2
        turn+=1
        term=queue[side].popleft()
        for new,step in expansions(term,law,variables):
            if new in seen[side] or len(leaves(new))>bound:
                continue
            proof=f"(Eq.trans {seen[side][term]} {step})"
            seen[side][new]=proof
            if new in seen[1-side]:
                return f"(Eq.trans {seen[0][new]} (Eq.symm {seen[1][new]}))"
            queue[side].append(new)
            if sum(map(len,seen))>=cap:
                break
    return None


def holds(eq,mask):
    def val(tree,env):
        if isinstance(tree,str):
            return env[tree]
        return (mask >> (2*val(tree[0],env)+val(tree[1],env))) & 1
    variables=args(eq)
    for bits in product((0,1),repeat=len(variables)):
        env=dict(zip(variables,bits))
        if val(eq[0],env)!=val(eq[1],env):
            return False
    return True


def name(edge,dir):
    return f"c{edge[0]}_{edge[1]}_{dir}"


def certify(laws,edge,dir):
    a,b=edge
    label=name(edge,dir)
    if dir=="prove":
        proof=rewrite(laws[a],laws[b])
        if proof is None:
            return None
        body=f"by\n  intro A op h {' '.join(args(laws[b]))}\n  exact {proof}"
        goal=prop(edge)
    else:
        mask=next((i for i in range(16) if holds(laws[a],i) and not holds(laws[b],i)),None)
        if mask is None:
            return None
        body=f"by\n  intro claim\n  exact (by unfold L{b}; decide : ¬ L{b} Bool m{mask}) (claim Bool m{mask} (by unfold L{a}; decide))"
        goal="¬ "+prop(edge)
    return f"theorem {label} : {goal} := {body}\n#print axioms {label}"


def composition(edge,hub):
    a,b=edge
    label=name(edge,"prove")
    return (f"theorem {label} : {prop(edge)} := fun A op h => "
            f"{name((hub,b),'prove')} A op ({name((a,hub),'prove')} A op h)\n#print axioms {label}")
