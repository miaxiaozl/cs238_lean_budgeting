"""Bounded search for numeric witnesses to a statement’s negation."""

import itertools
import re
from time import perf_counter

from .schema import Attempt


TACTIC = "numeric_witness"
ACTION = (TACTIC, "disprove")
SCALAR_BINDERS = re.compile(
    r"(?:∀\s*)?(?:\(\s*|\{\s*)?([a-zA-Z_][\w ]*)\s*:\s*(ℕ|ℤ|ℚ|ℝ)\s*(?:[)},]|$)"
)


def scalar_binders(proposition):
    types = []
    rest = proposition.lstrip()
    if not rest.startswith("∀"):
        return types
    while match := SCALAR_BINDERS.match(rest):
        names, domain = match.groups()
        types.extend([domain] * len(names.split()))
        rest = rest[match.end():].lstrip().lstrip(",").lstrip()
    return types


def witness_search(domains):
    pools = [(0, 1, 2) if domain == "ℕ" else (0, 1, -1, 2, -2) for domain in domains]
    candidates = sorted(itertools.product(*pools), key=lambda xs: (sum(map(abs, xs)), max(map(abs, xs))))
    branches = []
    for values in candidates[:80]:
        terms = ", ".join(f"({value})" if value < 0 else str(value) for value in values)
        branches.append(f"| (refine ⟨{terms}, ?_⟩ <;> norm_num [Real.cos_zero] <;> done)")
    return "push_neg\nfirst\n  " + "\n  ".join(branches)


def applicable(statement):
    return 1 <= len(scalar_binders(statement.proposition)) <= 4


class CounterexampleWorker:
    def __init__(self, verifier):
        self.verifier = verifier

    def attempt(self, statement, direction, tactic):
        if (tactic, direction) != ACTION:
            raise ValueError("Numeric witness search only attempts disproof")
        started = perf_counter()
        domains = scalar_binders(statement.proposition)
        if not 1 <= len(domains) <= 4:
            raise ValueError("Numeric witness search needs one to four scalar binders")
        proof = witness_search(domains)
        setup_s = perf_counter() - started
        verification = self.verifier.verify(statement, proof, direction)
        return Attempt(
            statement.id, direction, "symbolic", proof, verification, perf_counter() - started,
            settings={"tactic": tactic, "search_setup_s": setup_s,
                      "verifier_timeout_s": self.verifier.timeout_s,
                      "max_heartbeats": self.verifier.heartbeats},
        )
