"""Independently replay the saved proofs and model witnesses through Lean."""
import hashlib
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from trial import HERE, ROOT, read
from common import dump

files = [HERE/"witnesses.lean"]
for folder in ("runs", "confirm"):
    rows = sorted((HERE/folder).glob("p*.json"))
    expected = 48 if folder=="runs" else 12*len(read(HERE/"confirm/selected.json"))
    assert len(rows)==expected
    files.extend(p.with_suffix(".lean") for p in rows)
with TemporaryDirectory() as tmp:
    source = Path(tmp)/"Replay.lean"
    parts=["import Lean"]
    for i, path in enumerate(files):
        parts.extend([f"namespace Saved{i}",path.read_text().removeprefix("import Lean\n"),f"end Saved{i}"])
    source.write_text("\n".join(parts))
    lean = ROOT/".tools/elan/toolchains/leanprover--lean4---v4.8.0-rc1/bin/lean"
    result = subprocess.run([str(lean),"-j1",str(source)],capture_output=True,text=True,check=True)
expected = sum(s.count("#print axioms") for s in parts)
dependencies = re.findall(r"^'[^']+' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",
                          result.stdout, flags=re.MULTILINE)
assert len(dependencies)==expected and "sorryAx" not in result.stdout
for dep in dependencies:
    if "[" in dep:
        assert set(dep.split("[",1)[1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}
dump(HERE/"verification.json",dict(lean_files=len(files),axiom_checks=expected,
     lean= subprocess.check_output([str(lean),"--version"],text=True).strip(),
     hashes={str(f.relative_to(HERE)):hashlib.sha256(f.read_bytes()).hexdigest() for f in files}))
print(len(files),"files and",expected,"axiom checks passed.")
