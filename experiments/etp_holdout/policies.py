"""Keep the midpoint search; replace the independent-statement reward for graph-aware policies."""
from dataclasses import fields, replace

from common import Panel
from lean_budgeting.allocation import Action
from lean_budgeting.pomcp import BeliefGreedy, POMCPPolicy
from lean_budgeting.pomdp_model import POMDPModel


class ConsistentModel(POMDPModel):
    def sample_world(self,statements,beliefs,rng):
        world=super().sample_world(statements,beliefs,rng)
        def truth(k):
            if beliefs[k].resolved:
                return beliefs[k].truth==1
            return k in world and world[k][0]
        # Repair sampled auxiliary truths conflicting with already certified negatives.
        for target,paths in self.legs.items():
            if beliefs[target].resolved and beliefs[target].truth==0:
                for a,b,_ in paths:
                    if truth(a) and truth(b):
                        choices=[k for k in (a,b) if not beliefs[k].resolved]
                        k=rng.choice(choices)
                        world[k]=(False,*world[k][1:])
        for target,paths in self.legs.items():
            if target in world and any(truth(a) and truth(b) for a,b,_ in paths):
                world[target]=(True,*world[target][1:])
        return world


def graph_model(original,panel):
    kwargs={f.name:getattr(original,f.name) for f in fields(original) if f.init}
    model=ConsistentModel(**kwargs)
    model.legs=panel.legs
    return model


class ReuseReward:
    def attach(self,panel,compose_cost):
        self.targets=set(panel.legs)
        self.links={k:[] for k in panel.edges}
        for target,paths in panel.legs.items():
            for a,b,_ in paths:
                self.links[a].append((b,target))
                self.links[b].append((a,target))
        self.compose_cost=compose_cost
        return self

    def newly_derived(self,action,beliefs):
        if action.direction!='prove':
            return []
        return [t for partner,t in self.links[action.statement_id]
                if not beliefs[t].resolved and beliefs[partner].resolved and beliefs[partner].truth==1]

    def score(self,action,beliefs,unit):
        b=beliefs[action.statement_id]
        s=self.statements[action.statement_id]
        n=len(self.newly_derived(action,beliefs))
        p=self.model.success_probability(s,b,action)
        cost=(self.model.mean_cost(s,action)+p*n*self.compose_cost) if unit=="seconds" else 1.
        return p*(int(action.statement_id in self.targets)+n)/max(cost,1e-6)


class ReuseGreedy(ReuseReward,BeliefGreedy):
    pass


class ReusePOMCP(ReuseReward,POMCPPolicy):
    def _step(self,action,available,beliefs,remaining,world):
        rest,after,left,success,key=super()._step(action,available,beliefs,remaining,world)
        if not isinstance(action,Action) or not success:
            return rest,after,left,0,key
        inferred=self.newly_derived(action,beliefs)
        if inferred and self.unit=="seconds":
            left-=self.compose_cost*len(inferred)
            if left<0:
                return (),beliefs,0,0,("cutoff",)
        for target in inferred:
            after[target]=replace(after[target],truth=1.,resolved=True)
        if inferred:
            rest=tuple(a for a in rest if a.statement_id not in inferred)
        return rest,after,left,int(action.statement_id in self.targets)+len(inferred),key
