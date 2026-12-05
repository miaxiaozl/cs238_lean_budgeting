"""Diagnostic repeat of matched pairs where startup alone exhausted the live clock."""
import subprocess
from study import HERE,SCORED,Index,read,lock
from common import ROOT,dump
from run_scored import CFG,FILES,calibration,execute

def main():
    out=HERE/"startup_repeat"
    lock(out/"manifest.json",FILES)
    keys=set()
    for f in (HERE/"runs").glob("p*_scored_option.json"):
        r=read(f)
        if r["setup_s"]>=CFG["cold_budget_s"] and not r["attempts"]:
            keys.add((r["panel"],r["rep"]))
    idx=Index()
    base,weights=calibration()
    for n,rep in sorted(keys):
        # Reverse the primary matched order using the saved completion timestamps.
        originals=[(HERE/"runs")/f"p{n}_r{rep}_{m}.json" for m in SCORED]
        for original in sorted(originals,key=lambda f:-f.stat().st_mtime_ns):
            path=out/original.name
            if not path.exists():
                m=read(original)["method"]
                row,src=execute(idx,CFG["panels"][n],m,base,weights,rep)
                path.with_suffix(".lean").write_text(src)
                dump(path,row)
    binary=ROOT/".tools/elan/toolchains/leanprover--lean4---v4.8.0-rc1/bin/lean"
    for f in out.glob("*.lean"):
        checked=subprocess.run([str(binary),"-j1",str(f)],capture_output=True,text=True,check=True)
        assert "sorryAx" not in checked.stdout
    print("Diagnostic repeats",sorted(keys))

if __name__=="__main__":
    main()
