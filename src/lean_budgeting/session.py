"""Reuse an upstream Lean REPL; every attempt branches from clean imports."""
import atexit
import json
import os
import pty
import re
import select
import signal
import subprocess
import tempfile
import termios
import threading
import time
from pathlib import Path

from .schema import Statement, Verification
from .verifier import ALLOWED_AXIOMS, LeanVerifier, render


class PersistentLeanVerifier(LeanVerifier):
    """Sequential JSON transport. Process is discarded after timeouts or errors."""

    def __init__(self, project: Path, repl: Path, lake: Path | str = "lake",
                 timeout_s: float = 30, startup_timeout_s: float = 120,
                 heartbeats: int = 200_000, elan_home: Path | None = None,
                 max_requests: int = 200):
        super().__init__(project, lake, timeout_s, heartbeats, elan_home)
        if startup_timeout_s <= 0 or max_requests <= 0:
            raise ValueError("Session limits must be positive")
        self.repl = Path(repl).resolve()
        self.startup_timeout_s = startup_timeout_s
        self.max_requests = max_requests
        self._proc = None
        self._stderr = None
        self._stdout_fd = None
        self._buffer = b""
        self._base = None
        self._import_base = None
        self._imports = None
        self._bases = {}
        self._context = None
        self._requests = 0
        self._lock = threading.Lock()
        atexit.register(self.close)

    def close(self):
        if self._proc:
            proc, self._proc = self._proc, None
            if proc.poll() is None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            proc.wait()
            proc.stdin.close()
        if self._stdout_fd is not None:
            os.close(self._stdout_fd)
            self._stdout_fd = None
        if self._stderr:
            self._stderr.close()
            self._stderr = None
        self._base = self._context = None
        self._import_base = self._imports = None
        self._bases = {}
        self._buffer = b""
        self._requests = 0

    def _request(self, payload: dict, timeout_s: float) -> dict:
        deadline = time.monotonic() + timeout_s
        self._proc.stdin.write((json.dumps(payload, ensure_ascii=False) + "\n\n").encode())
        self._proc.stdin.flush()
        while True:
            # Upstream pretty-prints one JSON object followed by a blank line.
            if b"\n\n" in self._buffer:
                frame, self._buffer = self._buffer.split(b"\n\n", 1)
                if not frame.strip():
                    continue
                response = json.loads(frame)
                if not isinstance(response, dict):
                    raise ValueError("REPL response is not an object")
                if not isinstance(response.get("messages", []), list) or any(
                    not isinstance(m, dict) or not isinstance(m.get("data", ""), str)
                    for m in response.get("messages", [])
                ):
                    raise ValueError("Malformed REPL messages")
                return response
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError("Lean REPL response timed out")
            readable, _, _ = select.select([self._stdout_fd], [], [], remaining)
            if not readable:
                raise TimeoutError("Lean REPL response timed out")
            chunk = os.read(self._stdout_fd, 65536)
            if not chunk:
                raise RuntimeError("Lean REPL exited before responding")
            self._buffer += chunk

    @staticmethod
    def _messages(response):
        return "\n".join(str(m.get("data", "")) for m in response.get("messages", []))

    @staticmethod
    def _errors(response):
        return ("error" in response or any(m.get("severity") == "error"
                                        for m in response.get("messages", [])))

    def _ensure_base(self, statement):
        context = (statement.imports, statement.opens)
        if (self._proc and self._proc.poll() is None and self._imports == statement.imports
                and self._requests < self.max_requests):
            if statement.opens in self._bases:
                self._base = self._bases[statement.opens]
                self._context = context
                return 0.0
            started = time.monotonic()
            response = self._request({"cmd": "\n".join(f"open {n}" for n in statement.opens),
                                      "env": self._import_base}, self.startup_timeout_s)
            if self._errors(response) or "env" not in response:
                raise RuntimeError("Lean namespace setup failed: " + self._messages(response))
            self._base = self._bases[statement.opens] = response["env"]
            self._context = context
            return time.monotonic() - started
        self.close()
        started = time.monotonic()
        if not (self.repl / ".lake/build/lib/REPL/Main.olean").is_file():
            raise FileNotFoundError("Missing compiled REPL; run scripts/setup_lean.py")
        env = os.environ.copy()
        if self.elan_home:
            env["ELAN_HOME"] = str(self.elan_home.resolve())
            env["PATH"] = str(self.elan_home.resolve() / "bin") + os.pathsep + env.get("PATH", "")
        env["LEAN_PATH"] = str(self.repl / ".lake/build/lib") + os.pathsep + env.get("LEAN_PATH", "")
        self._stderr = tempfile.TemporaryFile()
        # Lean 4.8's interpreted REPL buffers pipe stdout until EOF. A stdout-only
        # PTY enables line flushing; stdin remains a JSON pipe (no terminal echo).
        self._stdout_fd, slave = pty.openpty()
        attributes = termios.tcgetattr(slave)
        attributes[1] &= ~termios.OPOST  # Preserve LF, not CRLF, for JSON framing.
        termios.tcsetattr(slave, termios.TCSANOW, attributes)
        try:
            self._proc = subprocess.Popen(
                [self.lake, "env", "lean", "--run", str(self.repl / "REPL/Main.lean")],
                cwd=self.project, env=env, stdin=subprocess.PIPE, stdout=slave,
                stderr=self._stderr, bufsize=0, start_new_session=True)
        finally:
            os.close(slave)
        command = "\n".join([*(f"import {name}" for name in statement.imports),
                              f"set_option maxHeartbeats {self.heartbeats}"])
        response = self._request({"cmd": command}, self.startup_timeout_s)
        if self._errors(response) or "env" not in response:
            raise RuntimeError("Lean import failed: " + self._messages(response) + str(response.get("error", "")))
        self._import_base = response["env"]
        # A namespace context is separate from imports and from proof attempts.
        if statement.opens:
            response = self._request({"cmd": "\n".join(f"open {n}" for n in statement.opens),
                                      "env": self._import_base},
                                     max(0.001, self.startup_timeout_s - (time.monotonic() - started)))
            if self._errors(response) or "env" not in response:
                raise RuntimeError("Lean namespace setup failed: " + self._messages(response))
        self._base = self._bases[statement.opens] = response["env"]
        self._imports = statement.imports
        self._context = context
        return time.monotonic() - started

    def _execute(self, statement, command, source, validation=False):
        started = time.monotonic()
        startup_s = 0.0
        phase = "startup"
        try:
            startup_s = self._ensure_base(statement)
            phase = "validation" if validation else "proof"
            proof_started = time.monotonic()
            # Always use the import snapshot, NEVER the previous attempt's env.
            response = self._request({"cmd": command, "env": self._base}, self.timeout_s)
            if "error" in response or not isinstance(response.get("env"), int):
                raise RuntimeError("Lean REPL command failed: " + str(response))
            proof_s = time.monotonic() - proof_started
            self._requests += 1
            text = self._messages(response)
            result = Verification("failed", time.monotonic() - started, source=source,
                                  stdout=text, startup_s=startup_s, proof_s=proof_s,
                                  backend="persistent")
            if validation:
                result.status = "invalid_statement" if self._errors(response) else "valid_statement"
            elif self._errors(response):
                result.error_category = "lean_error"
                for marker, category in (("unsolved goals", "unsolved_goals"),
                                         ("type mismatch", "type_mismatch"),
                                         ("unknown identifier", "unknown_identifier"),
                                         ("maximum number of heartbeats", "heartbeat_limit"),
                                         ("unexpected token", "syntax_error")):
                    if marker in text.lower():
                        result.error_category = category
                        break
            elif response.get("sorries"):
                result.status = "rejected"
                result.error_category = "unfinished_proof"
            else:
                axioms = re.search(r"'budget_target' depends on axioms:\s*\[([^\]]*)\]", text)
                no_axioms = "'budget_target' does not depend on any axioms" in text
                if axioms:
                    result.axioms = [x.strip() for x in axioms.group(1).split(',') if x.strip()]
                result.status = ("certified" if (axioms or no_axioms) and
                                 set(result.axioms) <= ALLOWED_AXIOMS else "rejected")
            # Raw JSON retains structured Lean feedback alongside readable messages.
            result.feedback = response
            return result
        except (OSError, RuntimeError, ValueError, TimeoutError) as exc:
            elapsed = time.monotonic() - started
            if isinstance(exc, TimeoutError):
                status = "infrastructure_error" if phase == "startup" else "timeout"
                category = "startup_timeout" if phase == "startup" else "attempt_timeout"
            else:
                status, category = "infrastructure_error", "session_error"
            stderr = str(exc)
            if self._stderr:
                self._stderr.seek(0)
                stderr += "\n" + self._stderr.read().decode(errors="replace")
            self.close()  # A late result can never be mistaken for the next response.
            return Verification(status, elapsed, source=source, stderr=stderr,
                                error_category=category, startup_s=elapsed if phase == "startup" else startup_s,
                                proof_s=0 if phase == "startup" else elapsed - startup_s,
                                backend="persistent", timeout_phase=phase if isinstance(exc, TimeoutError) else None)
        except BaseException:
            self.close()
            raise

    def verify(self, statement, proof, direction="prove"):
        started = time.monotonic()
        try:
            source = render(statement, proof, direction, self.heartbeats)
        except ValueError as exc:
            return Verification("rejected", time.monotonic() - started, stderr=str(exc), backend="persistent")
        # Imports/opens/options are installed once in the clean base environment.
        command = source[source.index("theorem budget_target"):]
        with self._lock:
            return self._execute(statement, command, source)

    def validate(self, statement):
        # Check that the entire target has type Prop; no truth label or sorry needed.
        render(statement, "trivial", "prove", self.heartbeats)  # validates namespace names
        command = f"example : Prop := ({statement.proposition})\n"
        with self._lock:
            return self._execute(statement, command, command, validation=True)
