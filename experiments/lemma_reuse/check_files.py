"""Replay each saved complete proof file in one fresh stock Lean process."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path
from time import perf_counter

from run import ROOT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof_dir", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--pairs", type=int, default=8)
    args = parser.parse_args()
    binary = ROOT / ".tools/elan/toolchains/leanprover--lean4---v4.8.0-rc1/bin/lean"
    proofs = sorted(args.proof_dir.glob("*.lean"))
    if len(proofs) != 2:
        raise ValueError("Expected one proof file for each policy.")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in proofs}
    data = {"hashes": hashes, "lean": subprocess.check_output([binary, "--version"], text=True).strip(), "rows":[]}
    if args.output.exists():
        saved = json.loads(args.output.read_text())
        if any(saved[k] != data[k] for k in ("hashes", "lean")):
            raise ValueError("Existing benchmark used different files or Lean version")
        data = saved
    done = {(r["pair"],r["file"]) for r in data["rows"]}
    for pair in range(args.pairs):
        for path in (proofs if pair % 2 == 0 else proofs[::-1]):
            if (pair,path.name) in done:
                continue
            start = perf_counter()
            p = subprocess.run([binary, "-j1", path], text=True, capture_output=True, timeout=60)
            elapsed = perf_counter()-start
            names = re.findall(r"^#print axioms (\w+)$", path.read_text(), re.MULTILINE)
            if p.returncode or any(not re.search(rf"'{n}' (?:does not depend on any axioms|depends on axioms: \[propext\])",p.stdout) for n in names):
                raise RuntimeError(f"Lean audit failed for {path}: {p.stdout} {p.stderr}")
            data["rows"].append({"pair":pair,"file":path.name,"checked":len(names),"process_s":elapsed})
            tmp = args.output.with_suffix(".tmp")
            tmp.write_text(json.dumps(data,indent=2)+"\n")
            tmp.replace(args.output)
            print(pair,path.name,round(elapsed,3),flush=True)


if __name__ == "__main__":
    main()
