import hashlib
import json
import sys
from pathlib import Path

from panel import HERE

EXP=HERE.parent
ROOT=EXP.parent
sys.path.insert(0,str(ROOT/'src'))
sys.path.insert(0,str(EXP/'lemma_reuse'))
from run import EpisodeLean
from lean_budgeting.allocation import Action
from lean_budgeting.schema import Statement
from workers import prelude, prop

DESIGN=json.loads((HERE/'design.json').read_text())


def dump(path, data):
    tmp=path.with_suffix(".part")
    tmp.write_text(json.dumps(data,indent=2,ensure_ascii=False)+"\n")
    tmp.replace(path)


def sid(edge):
    return f"{edge[0]}_{edge[1]}"


class Panel:
    def __init__(self,p,laws):
        self.p=p
        self.targets=[(a,b) for a in p['sources'] for b in p['destinations']]
        self.legs={sid(e):[(sid((e[0],m)),sid((m,e[1])),m) for m in p['hubs']] for e in self.targets}
        aux=[(a,m) for a in p['sources'] for m in p['hubs']]+[(m,b) for m in p['hubs'] for b in p['destinations']]
        self.edges={sid(e):e for e in self.targets+aux}
        self.statements=[Statement(k,prop(e),split="train" if p['split']=="dev" else "test") for k,e in self.edges.items()]
        self.actions=[Action(k,"rewrite","prove") for k in self.edges]+[Action(sid(e),"bool","disprove") for e in self.targets]
        self.prelude=prelude(laws,{v for e in self.edges.values() for v in e})


def session():
    return EpisodeLean(ROOT/'.tools/mathlib',ROOT/'.tools/repl',ROOT/'.tools/elan/bin/lake',
                       elan_home=ROOT/'.tools/elan',heartbeats=2_000_000,startup_timeout_s=120)


def hashes(files):
    return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
