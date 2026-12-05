"""After evaluation, check the published labels and exhaust the common worker menu."""
import argparse
import gzip
import hashlib
import json
import re

from common import DESIGN, HERE, Panel, dump, session, sid
from panel import catalogue
from workers import certify, composition, name

URL="https://teorth.github.io/equational_theories/raw_data/general_implications_closure.json.gz"


def read_labels(path, edges):
    """Parse complete JSON objects in bounded chunks; keep only selected pairs."""
    pattern=re.compile(rb'\{\s*"rhs"\s*:\s*"Equation([0-9]+)"\s*,\s*"lhs"\s*:\s*"Equation('+
                       b'|'.join(str(a).encode() for a in sorted({a for a,b in edges}))+rb')"\s*\}')
    found=set()
    tail=b""
    n=0
    with gzip.open(path,"rb") as stream:
        while chunk:=stream.read(1024*1024):
            buf=tail+chunk
            end=buf.rfind(b"}")+1
            complete,tail=buf[:end],buf[end:]
            n+=complete.count(b'"lhs"')
            for b,a in pattern.findall(complete):
                edge=int(a),int(b)
                if edge in edges:
                    found.add(edge)
    if n<8_000_000 or tail.strip() not in (b"]}",b"",b"]"):
        raise ValueError(f"Incomplete release: {n} rows, tail {tail[-100:]}")
    return found,n


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("closure")
    opts=parser.parse_args()
    runs=sorted((HERE/'runs').glob('p*_r*_*.json'))
    assert len(runs)==48
    laws=catalogue()
    panels=[Panel(p,laws) for p in DESIGN['panels'] if p['split']=="test"]
    edges={edge for p in panels for edge in p.edges.values()}
    positive,n=read_labels(opts.closure,edges)
    out=HERE/'audit'
    out.mkdir(exist_ok=True)
    with open(opts.closure,'rb') as f:
        checksum=hashlib.file_digest(f,"sha256").hexdigest()
    dump(out/'published.json',dict(url=URL,sha256=checksum,total_entries=n,
                                  labels={sid(e):e in positive for e in sorted(edges)}))
    lean=session()
    try:
        for panel in panels:
            index=panel.p['panel']
            path=out/f'p{index}.json'
            if path.exists():
                continue
            lean.begin(panel.prelude)
            results={}
            for a in panel.actions:
                e=panel.edges[a.statement_id]
                proof=certify(laws,e,a.direction)
                if proof:
                    assert (e in positive)==(a.direction=='prove'),(e,a.direction)
                    lean.check(proof,[name(e,a.direction)])
                    results[a.statement_id]=a.direction
            paths={}
            for t,legs in panel.legs.items():
                hubs=[m for a,b,m in legs if results.get(a)==results.get(b)=="prove"]
                if hubs:
                    assert panel.edges[t] in positive
                    paths[t]=hubs
                    if t not in results:
                        lean.check(composition(panel.edges[t],hubs[0]),[name(panel.edges[t],"prove")])
            dump(path,dict(direct_and_aux=results,certifiable_paths=paths))
    finally:
        lean.close()


if __name__=="__main__":
    main()
