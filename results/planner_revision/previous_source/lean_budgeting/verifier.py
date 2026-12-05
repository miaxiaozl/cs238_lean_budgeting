import os
import re
import signal
import subprocess
import tempfile
import time
from pathlib import Path

from .schema import Statement, Verification

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|constant|unsafe|run_tac|run_elab|elab|macro|syntax|"
    r"initialize|builtin_initialize|set_option|import|namespace|section|end|"
    r"theorem|lemma|def|example|opaque|instance|attribute|open)\b"
)


def clean_proof(proof: str) -> str:
    proof = proof.strip()
    if proof.startswith("```") and proof.endswith("```"):
        lines = proof.splitlines()
        if lines[0] not in ("```", "```lean", "```lean4"):
            raise ValueError("Unsupported code fence")
        proof = "\n".join(lines[1:-1]).strip()
    if proof == "by":
        raise ValueError("Empty proof")
    if proof.startswith("by") and (len(proof) == 2 or proof[2].isspace()):
        proof = proof[2:].strip()
    if not proof or FORBIDDEN.search(proof) or any(x in proof for x in ('#', '`', '"', '/-', '-/', '--')):
        raise ValueError("Proof contains a placeholder, declaration, or unsupported metaprogramming syntax")
    return proof


def render(statement: Statement, proof: str, direction: str, heartbeats: int) -> str:
    if direction not in ("prove", "disprove"):
        raise ValueError("direction must be prove or disprove")
    for name in (*statement.imports, *statement.opens):
        if not re.fullmatch(r"[A-Za-z_][\w.]*", name):
            raise ValueError("Invalid import or namespace")
    proof = clean_proof(proof)
    target = f"({statement.proposition})"
    if direction == "disprove":
        target = f"¬ {target}"
    imports = "\n".join(f"import {name}" for name in statement.imports)
    opens = "\n".join(f"open {name}" for name in statement.opens)
    body = "\n".join("  " + line for line in proof.splitlines())
    return (f"{imports}\n{opens}\nset_option maxHeartbeats {heartbeats}\n"
            f"theorem budget_target : {target} := by\n{body}\n"
            "#print axioms budget_target\n")


class LeanVerifier:
    """Whole-proof checking in a fresh process. Not an OS sandbox for hostile Lean."""

    def __init__(self, project: Path, lake: Path | str = "lake", timeout_s: float = 30,
                 heartbeats: int = 200_000, elan_home: Path | None = None):
        if timeout_s <= 0 or heartbeats <= 0:
            raise ValueError("Resource limits must be positive")
        self.project = Path(project).resolve()
        self.lake = str(lake)
        self.timeout_s = timeout_s
        self.heartbeats = heartbeats
        self.elan_home = elan_home

    def verify(self, statement: Statement, proof: str, direction: str = "prove") -> Verification:
        started = time.monotonic()
        try:
            source = render(statement, proof, direction, self.heartbeats)
        except ValueError as exc:
            return Verification("rejected", time.monotonic() - started, stderr=str(exc))
        if not self.project.is_dir():
            return Verification("infrastructure_error", time.monotonic() - started,
                                source=source, stderr=f"Missing Lean project: {self.project}")
        env = os.environ.copy()
        if self.elan_home:
            env["ELAN_HOME"] = str(self.elan_home.resolve())
            env["PATH"] = str(self.elan_home.resolve() / "bin") + os.pathsep + env.get("PATH", "")
        path = None
        try:
            with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", prefix="BudgetAttempt_",
                                             dir=self.project, delete=False) as stream:
                stream.write(source)
                path = Path(stream.name)
            proc = subprocess.Popen([self.lake, "env", "lean", str(path)], cwd=self.project,
                                    env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                    text=True, start_new_session=True)
            try:
                stdout, stderr = proc.communicate(timeout=self.timeout_s)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                stdout, stderr = proc.communicate()
                return Verification("timeout", time.monotonic() - started, source, stdout,
                                    stderr, proc.returncode)
            except BaseException:
                # Ctrl-C must not leave a detached Lean process behind.
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.communicate()
                raise
            result = Verification("failed", time.monotonic() - started, source, stdout,
                                  stderr, proc.returncode)
            if proc.returncode != 0:
                feedback = (stdout + stderr).lower()
                result.error_category = "lean_error"
                for marker, category in (("unsolved goals", "unsolved_goals"),
                                         ("type mismatch", "type_mismatch"),
                                         ("unknown identifier", "unknown_identifier"),
                                         ("maximum number of heartbeats", "heartbeat_limit"),
                                         ("unexpected token", "syntax_error")):
                    if marker in feedback:
                        result.error_category = category
                        break
                if any(x in feedback for x in
                       ("unknown module prefix", "object file", "no such file", "toolchain", "failed to download")):
                    result.status = "infrastructure_error"
                    result.error_category = "environment"
                return result
            # A successful compiler exit alone is insufficient: inspect the named theorem.
            no_axioms = re.search(r"'budget_target' does not depend on any axioms", stdout)
            axioms = re.search(r"'budget_target' depends on axioms:\s*\[([^\]]*)\]", stdout)
            if axioms:
                result.axioms = [x.strip() for x in axioms.group(1).split(',') if x.strip()]
            if (no_axioms or axioms) and set(result.axioms) <= ALLOWED_AXIOMS:
                result.status = "certified"
            else:
                result.status = "rejected"
            return result
        except OSError as exc:
            return Verification("infrastructure_error", time.monotonic() - started,
                                source=source, stderr=str(exc))
        finally:
            if path:
                path.unlink(missing_ok=True)
