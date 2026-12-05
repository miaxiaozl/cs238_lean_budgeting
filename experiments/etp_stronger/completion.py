"""Bounded equational superposition with explicit Lean terms for every inference."""
from dataclasses import dataclass

from design import PREVIOUS
from panel import key, leaves, visit
from workers import args, expr, match


@dataclass
class Rule:
    eq: tuple
    label: str
    proof: str = ""
    deps: tuple = ()


def at(t,path):
    for i in path:
        t=t[i]
    return t


def replace_at(t,path,new):
    if not path:
        return new
    i,*rest=path
    return (replace_at(t[0],rest,new),t[1]) if i==0 else (t[0],replace_at(t[1],rest,new))


def positions(t,path=()):
    yield path
    if isinstance(t,tuple):
        for i,child in enumerate(t):
            yield from positions(child,path+(i,))


def instantiate(t,env):
    if isinstance(t,str):
        return instantiate(env[t],env) if t in env else t
    return tuple(instantiate(c,env) for c in t)


def unify(a,b):
    stack=[(a,b)]
    env={}
    while stack:
        x,y=stack.pop()
        x,y=instantiate(x,env),instantiate(y,env)
        if x==y:
            continue
        if isinstance(y,str):
            x,y=y,x
        if isinstance(x,str):
            if x in leaves(y):
                return None
            env[x]=y
        else:
            stack.extend(zip(x,y))
    return env


def use(rule,values,rev=False):
    proof="("+rule.label+" "+" ".join(expr(t) for t in values)+")"
    return f"(Eq.symm {proof})" if rev else proof


def lift(term,path,proof):
    if not path:
        return proof
    return f"(congrArg (fun hole => {expr(replace_at(term,path,'hole'))}) {proof})"


def overlap(outer,inner):
    a=visit(outer.eq,lambda v:"a"+v)
    b=visit(inner.eq,lambda v:"b"+v)
    for side in (0,1):
        left,right=a[side],a[1-side]
        for p in positions(left):
            sub=at(left,p)
            if isinstance(sub,str):
                continue
            for direction in (0,1):
                s,t=b[direction],b[1-direction]
                if isinstance(s,str):
                    continue
                env=unify(sub,s)
                if env is None:
                    continue
                result=instantiate((replace_at(left,p,t),right),env)
                if result[0]==result[1] or len(leaves(result))>10:
                    continue
                names={v:f"v{n}" for n,v in enumerate(dict.fromkeys(leaves(result)))}
                def renamed(term):
                    return visit(instantiate(term,env),lambda v:names.get(v,"v0"))
                eq=visit(result,names.__getitem__)
                first=use(outer,[renamed("a"+v) for v in args(outer.eq)],bool(side))
                second=use(inner,[renamed("b"+v) for v in args(inner.eq)],bool(direction))
                equality=lift(renamed(left),p,second)
                yield eq,f"(Eq.trans (Eq.symm {equality}) {first})"


def solve_with(rules,goal):
    def normalize(t):
        proof="rfl"
        deps=set()
        for _ in range(16):
            best=None
            for p in positions(t):
                for r in rules:
                    for d in (0,1):
                        a,b=r.eq[d],r.eq[1-d]
                        s={}
                        if not match(a,at(t,p),s) or not set(leaves(b))<=s.keys():
                            continue
                        new=replace_at(t,p,visit(b,s.__getitem__))
                        priority=(len(leaves(new)),repr(new))
                        if priority >= (len(leaves(t)),repr(t)) or best and priority>=best[0]:
                            continue
                        step=lift(t,p,use(r,[s[v] for v in args(r.eq)],bool(d)))
                        best=priority,new,step,r.label
            if best is None:
                break
            _,t,step,label=best
            proof=f"(Eq.trans {proof} {step})"
            deps.add(label)
        return t,proof,deps

    for r in rules:
        for d in (0,1):
            env={}
            if match(r.eq[d],goal[0],env) and match(r.eq[1-d],goal[1],env):
                return use(r,[env[v] for v in args(r.eq)],bool(d)),{r.label}
    a,p,dep_a=normalize(goal[0])
    b,q,dep_b=normalize(goal[1])
    if a==b:
        return f"(Eq.trans {p} (Eq.symm {q}))",dep_a|dep_b
    return None


def superpose(law,goal):
    initial=Rule(law,"h")
    rules=[initial]
    frontier=[initial]
    known={key(law)}
    for depth in range(3):
        answer=solve_with(rules,goal)
        if answer:
            proof,wanted=answer
            used=[]
            for r in reversed(rules[1:]):
                if r.label in wanted:
                    wanted.update(r.deps)
                    variables=" ".join(args(r.eq))
                    used.append(f"have {r.label} : ∀ {variables} : A, {expr(r.eq[0])} = {expr(r.eq[1])} := fun {variables} => {r.proof}")
            return used[::-1]+["exact "+proof]
        if depth==2:
            break
        candidates={}
        for r in frontier:
            pairs=[(r,initial)] if r is initial else [(r,initial),(initial,r)]
            for outer,inner in pairs:
                for eq,proof in overlap(outer,inner):
                    ident=key(eq)
                    if ident not in known and ident not in candidates:
                        candidates[ident]=(eq,proof,(outer.label,inner.label))
        frontier=[]
        for eq,proof,deps in sorted(candidates.values(),key=lambda c:(len(leaves(c[0])),len(args(c[0])),repr(c[0])))[:12]:
            r=Rule(eq,f"derived{len(rules)}",proof,deps)
            rules.append(r)
            frontier.append(r)
            known.add(key(eq))
    return None
