from dataclasses import asdict, dataclass, field
from typing import Any


@dataclass(frozen=True)
class Statement:
    id: str
    proposition: str
    source: str = "handwritten"
    source_revision: str = ""
    source_split: str = ""
    split: str = "development"
    imports: tuple[str, ...] = ("Mathlib",)
    opens: tuple[str, ...] = ("BigOperators", "Real", "Topology", "Rat")

    @classmethod
    def from_dict(cls, record: dict) -> "Statement":
        record = dict(record)
        for key in ("imports", "opens"):
            if key in record:
                record[key] = tuple(record[key])
        return cls(**record)


@dataclass
class Verification:
    status: str
    elapsed_s: float
    source: str = ""
    stdout: str = ""
    stderr: str = ""
    returncode: int | None = None
    axioms: list[str] = field(default_factory=list)
    error_category: str | None = None
    startup_s: float | None = None
    proof_s: float | None = None
    backend: str = "fresh"
    timeout_phase: str | None = None
    feedback: dict[str, Any] = field(default_factory=dict)


@dataclass
class Generation:
    proof: str
    model: str
    usage: dict[str, Any] = field(default_factory=dict)
    raw_response: dict[str, Any] = field(default_factory=dict)
    settings: dict[str, Any] = field(default_factory=dict)


@dataclass
class Attempt:
    statement_id: str
    direction: str
    worker: str
    proof: str
    verification: Verification
    elapsed_s: float
    generation_s: float = 0.0
    model: str | None = None
    usage: dict[str, Any] = field(default_factory=dict)
    raw_response: dict[str, Any] = field(default_factory=dict)
    settings: dict[str, Any] = field(default_factory=dict)
    error: str | None = None

    def to_dict(self) -> dict:
        return asdict(self)
