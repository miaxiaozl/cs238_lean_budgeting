"""Independently run the Lean kernel on the saved live certificates and witnesses."""
import hashlib
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from study import HERE,NTEST,NREP
from common import ROOT,dump

def main():
    runs=sorted((HERE/"runs").glob("p*.lean"))
    assert len(runs)==NTEST*(NREP*2+4)
    files=[HERE/"witnesses.lean",*runs]
    binary=ROOT/".tools/elan/toolchains/leanprover--lean4---v4.8.0-rc1/bin/lean"
    count=0
    with TemporaryDirectory() as d:
        for j in range(0,len(files),40):
            parts=["import Lean"]
            for i,f in enumerate(files[j:j+40]):
                parts.extend([f"namespace Saved{i}",f.read_text().removeprefix("import Lean\n"),f"end Saved{i}"])
            path=Path(d)/"Batch.lean";path.write_text("\n".join(parts))
            proc=subprocess.run([str(binary),"-j1",str(path)],capture_output=True,text=True,check=True)
            deps=re.findall(r"^'[^']+' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",proc.stdout,flags=re.MULTILINE)
            assert len(deps)==sum(x.count("#print axioms") for x in parts) and "sorryAx" not in proc.stdout
            for dep in deps:
                if "[" in dep:
                    assert set(dep.split("[",1)[1][:-1].split(", "))<={"propext","Classical.choice","Quot.sound"}
            count+=len(deps)
    dump(HERE/"verification.json",dict(files=len(files),axiom_checks=count,
        lean=subprocess.check_output([str(binary),"--version"],text=True).strip(),
        hashes={str(f.relative_to(HERE)):hashlib.sha256(f.read_bytes()).hexdigest() for f in files}))
    print("Independent Lean replay:",len(files),"files,",count,"axiom checks",flush=True)

if __name__=="__main__":
    main()
