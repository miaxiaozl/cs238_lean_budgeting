"""Semi-Markov actions on the existing graph-aware midpoint POMCP simulator."""
from dataclasses import dataclass

from split import HERE
from common import sid
from lean_budgeting.allocation import Action
from lean_budgeting.pomcp import STOP
from policies import ReuseGreedy, ReusePOMCP, graph_model


@dataclass(frozen=True)
class Batch(Action):
    steps: tuple
    needs_gate: bool


class WithOptions:
    def configure(self, panel, compose, enable):
        self.attach(panel, compose)
        self.enable=enable
        self.gates={}
        premise,=panel.p["sources"]
        for h in panel.p["hubs"]:
            gate=Action(sid((premise,h)),"rewrite","prove")
            self.gates[gate]=[(sid((premise,t)),Action(sid((h,t)),"rewrite","prove"))
                              for t in panel.p["destinations"]]
        self.base_cost={a:self.model.mean_cost(self.statements[a.statement_id],a) for a in panel.actions}
        # An option can be interrupted after any primitive. The first proof call
        # determines affordability and the controller's time reserve.
        for gate in self.gates:
            s=self.statements[gate.statement_id]
            option=Action(gate.statement_id,"commit","prove")
            self.model.costs[self.model.key(s,option)]=self.model.cost_values(s,gate)
        self.probs={}
        return self

    def menu(self, atoms, beliefs):
        atoms=tuple(atoms)
        if not self.enable:
            return atoms
        options=[]
        available=set(atoms)
        for gate, targets in self.gates.items():
            b=beliefs[gate.statement_id]
            known=b.resolved and b.truth==1
            if not known and gate not in available:
                continue
            remaining=[leg for t,leg in targets if not beliefs[t].resolved and leg in available]
            immediate=0 if known else len(self.newly_derived(gate,beliefs))
            if len(remaining)+immediate >= 2:
                steps=tuple(remaining) if known else (gate,*remaining)
                options.append(Batch(gate.statement_id,"commit","prove",steps,not known))
        return atoms+tuple(options)

    def probability(self,a,beliefs):
        b=beliefs[a.statement_id]
        key=(a,b)
        if key not in self.probs:
            self.probs[key]=self.model.success_probability(self.statements[a.statement_id],b,a)
        return self.probs[key]

    def score(self,a,beliefs,unit):
        if not isinstance(a,Batch):
            n=len(self.newly_derived(a,beliefs))
            p=self.probability(a,beliefs)
            return p*(int(a.statement_id in self.targets)+n)/max(1e-6,self.base_cost[a]+p*n*self.compose_cost)
        gate=a.steps[0]
        p_gate=self.probability(gate,beliefs) if a.needs_gate else 1.
        n=len(self.newly_derived(gate,beliefs)) if a.needs_gate else 0
        expected=n*p_gate
        cost=self.base_cost[gate] if a.needs_gate else 0.
        for leg in a.steps[int(a.needs_gate):]:
            expected+=p_gate*self.probability(leg,beliefs)
            cost+=p_gate*self.base_cost[leg]
        return expected/max(1e-6,cost+expected*self.compose_cost)


class Greedy(WithOptions,ReuseGreedy):
    pass


class Planner(WithOptions,ReusePOMCP):
    def _choices(self,available,beliefs,remaining,visits=None):
        # At each decision admit all options and representatives of primitive
        # action families. Both POMCP arms use the same primitive shortlist.
        best={}
        options=[]
        for a in available:
            self._check_deadline()
            first=a.steps[0] if isinstance(a,Batch) else a
            if min(self.model.cost_values(self.statements[first.statement_id],first))>remaining:
                continue
            score=self.score(a,beliefs,self.unit)
            if isinstance(a,Batch):
                options.append((score,a))
            else:
                role=(a.direction if a.statement_id in self.targets else
                      "gate" if a in self.gates else "leg")
                if role not in best or score>best[role][0]:
                    best[role]=(score,a)
        return tuple(a for _,a in sorted([*best.values(),*options],key=lambda item:-item[0])) or (STOP,)

    def _rollout(self,available,beliefs,remaining,world,depth):
        # The shortlist is already ordered by immediate expected yield per cost.
        if not available or remaining<=0 or depth>=self.max_depth:
            return 0.
        choices=self._choices(available,beliefs,remaining)
        if choices[0]==STOP:
            return 0.
        rest,after,left,reward,_=self._step(choices[0],available,beliefs,remaining,world)
        return reward+self._rollout(rest,after,left,world,depth+1)

    def _step(self,a,available,beliefs,remaining,world):
        if a==STOP:
            return (),beliefs,0,0,("stop",)
        atoms=tuple(x for x in available if not isinstance(x,Batch))
        steps=a.steps if isinstance(a,Batch) else (a,)
        after,left,total=beliefs,remaining,0
        observations=[]
        for i,step in enumerate(steps):
            self._check_deadline()
            if step not in atoms:
                continue
            atoms,after,left,reward,obs=super()._step(step,atoms,after,left,world)
            observations.append(obs)
            total+=reward
            if not atoms or left<=0:
                break
            if isinstance(a,Batch) and a.needs_gate and i==0 and obs[0]!="certified":
                break
        if all(after[t].resolved for t in self.targets):
            atoms=()
        return self.menu(atoms,after) if atoms else (),after,left,total,tuple(observations)

    def choose(self,available,history):
        # Use an elapsed-time lookahead. A long option consumes the sum of its
        # primitive durations and can earn partial credit at the horizon.
        actual=self.remaining
        self.remaining=min(actual,.55)
        try:
            return super().choose(available,history)
        finally:
            self.remaining=actual


def make(method,panel,fit,seed):
    model,compose=fit
    args=(panel.statements,(),graph_model(model,panel))
    if method.startswith("pomcp"):
        obj=Planner(*args,seed=seed,max_planning_s=.045,simulations=128,max_depth=64,allow_abandon=False)
    else:
        obj=Greedy(*args,seed=seed)
    return obj.configure(panel,compose,method.endswith("option"))
