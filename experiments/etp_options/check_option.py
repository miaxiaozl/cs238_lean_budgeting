"""Exercise option cost, failure, partial completion, and reuse of an existing gate."""
from unittest.mock import patch
from calibrate import CONFIG, fit
from split import Index
from common import Panel
from lean_budgeting.allocation import Observation
from options import Batch, make

def main():
    panel=Panel(CONFIG["panels"][0],Index().laws)
    controller=make("pomcp_option",panel,fit(),0)
    controller.set_budget(5,"seconds")
    belief=controller.beliefs
    menu=controller.menu(panel.actions,belief)
    option=next(a for a in menu if isinstance(a,Batch))
    def step(action, available, b, left):
        return controller._step(action,available,b,left,{})
    success=Observation("certified",.02)
    with patch.object(controller.model,"simulate",return_value=success):
        rest,after,left,c,obs=step(option,menu,belief,5)
        assert c==8 and not rest and len(obs)==9
        a,b,l=menu,belief,5
        total=0
        for atom in option.steps:
            a,b,l,g,_=step(atom,a,b,l)
            total+=g
        assert total==c and abs(l-left)<1e-9 and b==after
        a,b,l,_,_=step(option.steps[0],menu,belief,5)
        reuse=next(x for x in a if isinstance(x,Batch) and x.statement_id==option.statement_id)
        assert not reuse.needs_gate and len(reuse.steps)==8 and step(reuse,a,b,l)[3]==8
        rest,b,_,g,obs=step(option,menu,belief,.04+controller.compose_cost+.001)
        assert g==1 and not rest and len(obs)==3
    with patch.object(controller.model,"simulate",return_value=Observation("failed",.02,"exhausted")):
        r,b,l,c,obs=step(option,menu,belief,5)
        assert not c and len(obs)==1 and abs(l-4.98)<1e-9
        assert not any(isinstance(x,Batch) and x.statement_id==option.statement_id for x in r)
        assert all(not b[t].resolved for t in panel.legs)
    print("Option transition checks passed")

if __name__=="__main__":
    main()
