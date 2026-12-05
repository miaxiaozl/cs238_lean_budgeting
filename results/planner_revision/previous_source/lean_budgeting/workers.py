import json
import os
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import asdict
from pathlib import Path
from typing import Protocol

from .schema import Attempt, Generation, Statement, Verification
from .verifier import LeanVerifier

TACTICS = ("decide", "norm_num", "omega", "linarith", "nlinarith", "simp", "aesop")


class Generator(Protocol):
    def generate(self, statement: Statement, direction: str) -> Generation: ...


class ChatCompletionGenerator:
    """Explicitly configured chat-completions HTTP endpoint (hosted or local).

    No default endpoint, model, hidden retries, or credentials stored in logs.
    """

    def __init__(self, endpoint: str, model: str, api_key: str | None = None,
                 temperature: float = 0.7, max_tokens: int = 1024, timeout_s: float = 90):
        parsed = urllib.parse.urlparse(endpoint)
        if parsed.scheme not in ("http", "https") or not parsed.hostname or parsed.username or parsed.password:
            raise ValueError("Use an HTTP(S) endpoint without embedded credentials")
        if parsed.scheme == "http" and parsed.hostname not in ("localhost", "127.0.0.1", "::1"):
            raise ValueError("Remote endpoints require HTTPS")
        if not model or max_tokens <= 0 or timeout_s <= 0:
            raise ValueError("Model and positive limits are required")
        self.endpoint, self.model, self.api_key = endpoint, model, api_key
        self.temperature, self.max_tokens, self.timeout_s = temperature, max_tokens, timeout_s

    @classmethod
    def from_env(cls) -> "ChatCompletionGenerator":
        missing = [name for name in ("LEAN_BUDGET_API_URL", "LEAN_BUDGET_MODEL") if not os.environ.get(name)]
        if missing:
            raise ValueError("Configure " + ", ".join(missing) + " before running LLM attempts")
        return cls(os.environ["LEAN_BUDGET_API_URL"], os.environ["LEAN_BUDGET_MODEL"],
                   os.environ.get("LEAN_BUDGET_API_KEY"))

    def generate(self, statement: Statement, direction: str) -> Generation:
        if direction not in ("prove", "disprove"):
            raise ValueError("Invalid direction")
        target = f"({statement.proposition})"
        if direction == "disprove":
            target = f"¬ {target}"
        messages = [
            {"role": "system", "content": (
                "Write a Lean 4 tactic proof for the exact proposition. Return only the tactic body, "
                "optionally beginning with by. Do not restate the theorem. Do not use sorry, admit, "
                "new axioms, declarations, comments, metaprogramming, or native_decide. "
                "Do not change the proposition. If unsuccessful, still return your best proof attempt.")},
            {"role": "user", "content": json.dumps({"lean_version": "4.8.0-rc1",
                "imports": statement.imports, "open_namespaces": statement.opens,
                "proposition": target}, ensure_ascii=False)}]
        payload = {"model": self.model, "messages": messages, "temperature": self.temperature,
                   "max_tokens": self.max_tokens, "stream": False}
        headers = {"Content-Type": "application/json"}
        if self.api_key:
            headers["Authorization"] = f"Bearer {self.api_key}"
        request = urllib.request.Request(self.endpoint, data=json.dumps(payload).encode(), headers=headers)
        try:
            with urllib.request.urlopen(request, timeout=self.timeout_s) as response:
                raw = json.loads(response.read())
        except urllib.error.HTTPError as exc:
            # Never propagate response bodies or request headers (may contain secrets).
            raise RuntimeError(f"Generation endpoint returned HTTP {exc.code}") from None
        except urllib.error.URLError:
            raise RuntimeError("Generation endpoint could not be reached") from None
        try:
            proof = raw["choices"][0]["message"]["content"]
            if not isinstance(proof, str) or not proof.strip():
                raise ValueError
        except (KeyError, IndexError, TypeError, ValueError):
            raise RuntimeError("Endpoint returned no text proof") from None
        return Generation(proof, self.model, raw.get("usage", {}), raw,
                          {"temperature": self.temperature, "max_tokens": self.max_tokens,
                           "prompt_messages": messages})


class SymbolicWorker:
    def __init__(self, verifier: LeanVerifier):
        self.verifier = verifier

    def attempt(self, statement: Statement, direction: str = "prove", tactic: str = "simp") -> Attempt:
        if tactic not in TACTICS:
            raise ValueError(f"Choose one of {TACTICS}")
        started = time.monotonic()
        proof = f"intros\n{tactic}"
        verification = self.verifier.verify(statement, proof, direction)
        return Attempt(statement.id, direction, "symbolic", proof, verification,
                       time.monotonic() - started, settings={"tactic": tactic,
                           "verifier_timeout_s": self.verifier.timeout_s,
                           "verifier_backend": verification.backend,
                           "startup_timeout_s": getattr(self.verifier, "startup_timeout_s", None),
                           "max_heartbeats": self.verifier.heartbeats})


class LLMWorker:
    def __init__(self, verifier: LeanVerifier, generator: Generator):
        self.verifier, self.generator = verifier, generator

    def attempt(self, statement: Statement, direction: str = "prove") -> Attempt:
        if direction not in ("prove", "disprove"):
            raise ValueError("Invalid direction")
        started = time.monotonic()
        try:
            generated = self.generator.generate(statement, direction)
        except Exception as exc:
            # A request may have consumed tokens even if its response was lost.
            return Attempt(statement.id, direction, "llm", "",
                           Verification("generation_error", 0), time.monotonic() - started,
                           generation_s=time.monotonic() - started,
                           usage={"unknown": True}, error=f"{type(exc).__name__}: {exc}")
        generation_s = time.monotonic() - started
        verification = self.verifier.verify(statement, generated.proof, direction)
        settings = {**generated.settings,
                    "verifier_timeout_s": getattr(self.verifier, "timeout_s", None),
                    "verifier_backend": verification.backend,
                    "startup_timeout_s": getattr(self.verifier, "startup_timeout_s", None),
                    "max_heartbeats": getattr(self.verifier, "heartbeats", None)}
        return Attempt(statement.id, direction, "llm", generated.proof, verification,
                       time.monotonic() - started, generation_s, generated.model,
                       generated.usage, generated.raw_response, settings)


def append_attempt(path: Path, statement: Statement, attempt: Attempt, metadata: dict | None = None) -> None:
    import datetime
    import fcntl
    import uuid

    path.parent.mkdir(parents=True, exist_ok=True)
    record = {"schema_version": 2, "attempt_id": str(uuid.uuid4()),
              "recorded_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "statement": asdict(statement), **attempt.to_dict(), "environment": metadata or {}}
    with path.open("a") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        stream.write(json.dumps(record, ensure_ascii=False) + "\n")
        stream.flush()
        fcntl.flock(stream, fcntl.LOCK_UN)
