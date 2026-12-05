"""Validate saved traces against public labels and compute paired timing comparisons."""
from collections import Counter, defaultdict
import json
import statistics
from pathlib import Path

from common import DESIGN,HERE,dump,sid


def read(p):
    return json.loads(p.read_text())


def median(a):
    return statistics.median(a) if a else None


def main():
    out=HERE/'audit'
    labels=read(out/'published.json')['labels']
    configs={p['panel']:p for p in DESIGN['panels'] if p['split']=="test"}
    outcomes={}
    ceiling=Counter()
    examples={}
    endpoint_ids=set()
    for n,p in configs.items():
        current=set(p['sources']+p['destinations'])
        assert endpoint_ids.isdisjoint(current)
        endpoint_ids.update(current)
        targets={sid((a,b)) for a in p['sources'] for b in p['destinations']}
        ref=read(out/f"p{n}.json")
        direct=targets & ref['direct_and_aux'].keys()
        via=set(ref['certifiable_paths'])
        theoretical={sid((a,b)) for a in p['sources'] for b in p['destinations']
                     if any(labels[sid((a,h))] and labels[sid((h,b))] for h in p['hubs'])}
        assert via<=theoretical
        ceiling.update(dict(targets=len(targets),truth=sum(labels[t] for t in targets),direct=len(direct),
                            true_bridge_possible=len(theoretical),via=len(via),via_only=len(via-direct),
                            reachable=len(direct|via)))
        for rep in range(DESIGN['repeats']):
            for m in DESIGN['methods']:
                stem=f"p{n}_r{rep}_{m}"
                r=read(HERE/'runs'/(stem+'.json'))
                done={}
                facts={}
                uses=[]
                for t in r['trace']:
                    if t.get('status')!='certified':
                        continue
                    k=t['choice']['statement_id']
                    sign=t['choice']['direction']
                    assert labels[k]==(sign=='prove') and ref['direct_and_aux'][k]==sign
                    if not t['credit']:
                        continue
                    assert t['elapsed_s']<=8 and k not in facts
                    facts[k]=sign
                    if not t['auxiliary']:
                        done[k]=t['elapsed_s']
                    for target,hub in t['derived'].items():
                        a,b=map(int,target.split('_'))
                        assert facts.get(sid((a,hub)))==facts.get(sid((hub,b)))=='prove'
                        assert labels[target] and target in via and target not in done
                        done[target]=t['elapsed_s']
                        facts[target]='prove'
                        uses.append((target,hub))
                times=sorted(done.values())
                assert set(done)<=direct|via
                outcomes[n,rep,m]=dict(n=len(times),times=times,auc=sum(8-s for s in times)/8,
                    aux_attempt=sum(t.get('auxiliary',False) for t in r['trace']),
                    uses=uses,decision=sum(t['choose_s'] for t in r['trace']),
                    tool=sum(t.get('tool_s',0.) for t in r['trace']),
                    misses=sum(t.get('status')=='failed' for t in r['trace']),
                    late=sum(t.get('kind')=='search' and not t['credit'] for t in r['trace']),
                    fallback=sum(bool(t.get('fallback')) for t in r['trace']),
                    searches=sum('sims' in t for t in r['trace']))
                if uses:
                    examples[stem]=uses
    methods={}
    pairs=[(n,r) for n in configs for r in range(2)]
    for m in DESIGN['methods']:
        rows=[outcomes[n,r,m] for n,r in pairs]
        cmp=Counter()
        times=[]
        for (n,r),row in zip(pairs,rows):
            g=outcomes[n,r,'greedy']
            cmp['more' if row['n']>g['n'] else 'fewer' if row['n']<g['n'] else 'tied']+=1
            if g['n']==0:
                cmp['zero_greedy']+=1
            elif row['n']<g['n']:
                cmp['never_matches']+=1
            else:
                t=row['times'][g['n']-1]
                t0=g['times'][-1]
                cmp['earlier' if t<t0 else 'later' if t>t0 else 'same_time']+=1
                times.append((t,t0))
        methods[m]=dict(by_budget={b:sum(sum(t<=b for t in row['times']) for row in rows)
                             for b in (1,3,8)}, cert_totals=[r['n'] for r in rows],
                        auc_per_episode=statistics.mean(r['auc'] for r in rows),
                        mean_planning_s=statistics.mean(r['decision'] for r in rows),
                        mean_tool_s=statistics.mean(r['tool'] for r in rows),
                        failed_calls=sum(r['misses'] for r in rows),
                        aux_attempts=sum(r['aux_attempt'] for r in rows),late_calls=sum(r['late'] for r in rows),
                        targets_derived=sum(len(r['uses']) for r in rows),
                        distinct_derived=len({t for r in rows for t,h in r['uses']}),
                        episodes_with_reuse=sum(bool(r['uses']) for r in rows),
                        fallback=sum(r['fallback'] for r in rows),search_decisions=sum(r['searches'] for r in rows),
                        compare_greedy=cmp,median_time_match_self=median([a for a,b in times]),
                        median_time_match_greedy=median([b for a,b in times]))
    dump(HERE/'summary.json',dict(ceiling=ceiling,methods=methods,examples=examples))
    print(json.dumps(dict(ceiling=ceiling,methods=methods,examples=examples),indent=2))


if __name__=='__main__':
    main()
