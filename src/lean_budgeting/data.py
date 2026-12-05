"""Pinned download and conservative conversion of Workbook declarations."""
import hashlib
import json
import random
import re
import urllib.request
from collections import Counter
from dataclasses import asdict
from pathlib import Path

from .schema import Statement

REVISION = "2e066e310b2c6d2c27616927ae131f82901c8f1c"
SHA256 = "577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c"
URL = f"https://huggingface.co/datasets/internlm/Lean-Workbook/resolve/{REVISION}/lean_workbook.json"


def namespaces_for(proposition: str) -> tuple[str, ...]:
    """Enable Nat's scoped notation only when the target actually needs it."""
    opens = ("BigOperators", "Real", "Topology", "Rat")
    symbols = r"(?<![\w.])(φ|choose|gcd|lcm|factorial|totient|Prime|Coprime)(?![\w'])"
    if re.search(symbols, proposition) or re.search(r"(?<=[\w)])\s*!(?!=)", proposition):
        opens += ("Nat",)
    return opens


def download(root: Path) -> dict:
    path = root / "data/raw/lean_workbook.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        temporary = path.with_suffix(".part")
        try:
            with urllib.request.urlopen(URL, timeout=120) as response, temporary.open("wb") as out:
                while chunk := response.read(1024 * 1024):
                    out.write(chunk)
            if hashlib.sha256(temporary.read_bytes()).hexdigest() != SHA256:
                raise ValueError("Dataset checksum mismatch")
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Dataset checksum mismatch; existing file was not overwritten")
    records = json.loads(path.read_text())
    manifest = {"url": URL, "revision": REVISION, "sha256": SHA256,
                "bytes": path.stat().st_size, "records": len(records),
                "source_splits": dict(Counter(r["split"] for r in records)),
                "license": "Apache-2.0", "file": str(path.relative_to(root))}
    (root / "data/manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


def proposition_from_declaration(source: str) -> str:
    """Quantify the WHOLE theorem, not its conclusion under fixed hypotheses.

    Deliberately reject comments/strings/quoted identifiers and unusual declaration
    forms rather than silently misparse them. Lean remains the syntax authority.
    """
    if any(token in source for token in ('"', '--', '/-', '-/', '«', '»')):
        raise ValueError("Unsupported comments, strings or quoted identifiers")
    match = re.match(r"\s*theorem\s+[\w'.]+\s*", source)
    if not match:
        raise ValueError("Expected a simple theorem declaration")
    text = source[match.end():]
    stack: list[str] = []
    colon = assignment = None
    pairs = {')': '(', ']': '[', '}': '{'}
    for i, ch in enumerate(text):
        if ch in "([{":
            stack.append(ch)
        elif ch in ")]}":
            if not stack or stack.pop() != pairs[ch]:
                raise ValueError("Unbalanced declaration")
        elif ch == ':' and not stack:
            if text[i:i+2] == ':=':
                assignment = i
                break
            if colon is None:
                colon = i
    if colon is None or assignment is None:
        raise ValueError("Missing theorem type or proof separator")
    binders = text[:colon].strip()
    if binders and not binders.startswith(('(', '{', '[')):
        raise ValueError("Unsupported theorem binder syntax")
    body = text[colon+1:assignment].strip()
    if not body:
        raise ValueError("Empty proposition")
    return f"∀ {binders}, {body}" if binders else body


def prepare(root: Path, limit: int = 200, seed: int = 238) -> dict:
    if limit < 1:
        raise ValueError("limit must be positive")
    download(root)
    records = json.loads((root / "data/raw/lean_workbook.json").read_text())
    indices = list(range(len(records)))
    random.Random(seed).shuffle(indices)
    selected = []
    rejected = []
    seen = set()
    for index in indices:
        record = records[index]
        try:
            proposition = proposition_from_declaration(record["formal_statement"])
        except ValueError as exc:
            rejected.append({"index": index, "reason": str(exc)})
            continue
        canonical = " ".join(proposition.split())
        key = hashlib.sha256(canonical.encode()).hexdigest()
        if key in seen:
            continue
        seen.add(key)
        split = "test" if int(key[:8], 16) % 5 == 0 else "train"
        # Opening all of Nat activates a second π notation (prime counting),
        # conflicting with Real's π. Open it only for unqualified Nat symbols.
        opens = namespaces_for(proposition)
        selected.append(Statement(id=f"workbook_{index}", proposition=proposition,
                                  source="internlm/Lean-Workbook", source_revision=REVISION,
                                  source_split=record["split"], split=split, opens=opens))
        if len(selected) == limit:
            break
    out = root / "data/processed"
    out.mkdir(parents=True, exist_ok=True)
    with (out / "sample.jsonl").open("w") as stream:
        for statement in selected:
            stream.write(json.dumps(asdict(statement), ensure_ascii=False) + "\n")
    summary = {"requested": limit, "selected": len(selected), "seed": seed,
               "splits": dict(Counter(s.split for s in selected)),
               "parser_rejections_encountered": rejected,
               "validation": "Parsed only; Lean elaboration and truth are not established",
               "namespace_policy": "Real, BigOperators, Topology, Rat; Nat only for explicit unqualified Nat symbols"}
    (out / "sample_manifest.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary
