from dataclasses import asdict
from time import perf_counter

from common import DESIGN, HERE, Panel, dump, session
from panel import catalogue
from workers import certify, name

def main():
    out=HERE/'dev'
    out.mkdir(exist_ok=True)
    laws=catalogue()
    lean=session()
    try:
        for p in DESIGN['panels']:
            path=out/f"panel{p['panel']}.json"
            if p['split']!='dev' or path.exists():
                continue
            panel=Panel(p,laws)
            lean.begin(panel.prelude)
            table={s.id:s for s in panel.statements}
            rows=[]
            for action in panel.actions:
                e=panel.edges[action.statement_id]
                start=perf_counter()
                proof=certify(laws,e,action.direction)
                if proof:
                    lean.check(proof,[name(e,action.direction)])
                cost=perf_counter()-start
                rows.append(dict(statement_id=action.statement_id,statement=asdict(table[action.statement_id]),
                                 direction=action.direction,settings={"tactic":action.tactic},
                                 verification=dict(status="certified" if proof else "failed",proof_s=cost,
                                                   error_category=None if proof else "exhausted")))
            dump(path,rows)
            print(path.name,sum(r['verification']['status']=='certified' for r in rows),flush=True)
    finally:
        lean.close()

if __name__=="__main__":
    main()
