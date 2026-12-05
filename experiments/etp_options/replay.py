"""Recheck all saved Lean proofs in fresh namespaces with dependency inspection."""
import hashlib
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from split import HERE, read
from common import ROOT, dump

def main():
    files=[HERE/"witnesses.lean"]
    for folder,expected in (("runs",64),("confirm",16*len(read(HERE/"confirm/selected.json")))):
        found=sorted((HERE/folder).glob("p*.lean"))
        assert len(found)==expected
        files.extend(found)
    lean=ROOT/".tools/elan/toolchains/leanprover--lean4---v4.8.0-rc1/bin/lean"
    with TemporaryDirectory() as d:
        src=Path(d)/"Replay.lean"
        parts=["import Lean"]
        for i,f in enumerate(files):
            parts.extend([f"namespace Check{i}",f.read_text().removeprefix("import Lean\n"),f"end Check{i}"])
        src.write_text("\n".join(parts))
        checked=subprocess.run([str(lean),"-j1",str(src)],capture_output=True,text=True,check=True)
    deps=re.findall(r"^'[^']+' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",
                    checked.stdout,flags=re.MULTILINE)
    assert len(deps)==sum(p.count("#print axioms") for p in parts) and "sorryAx" not in checked.stdout
    for dep in deps:
        if "[" in dep:
            assert set(dep.split("[",1)[1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}
    dump(HERE/"verification.json",dict(files=len(files),axiom_inspections=len(deps),
         lean=subprocess.check_output([str(lean),"--version"],text=True).strip(),
         hashes={str(f.relative_to(HERE)):hashlib.sha256(f.read_bytes()).hexdigest() for f in files}))
    print("Lean replay passed for",len(files),"files with",len(deps),"axiom inspections.")

if __name__=="__main__":
    main()
