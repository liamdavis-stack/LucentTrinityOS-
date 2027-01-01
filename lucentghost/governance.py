"""Connects LucentGhost modules to the LucentTrinityOS axiom engine."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.axiom_engine.dispatch import dispatch_operator  # noqa: E402
from src.axiom_engine.injection import AxiomViolation, Canon, run_governed  # noqa: E402,F401
from src.axiom_engine.roster import Roster  # noqa: E402


def roster_names():
    return [n for n in Roster().names() if "state" in Roster().info(n)["forms"]]


class Session:
    """Runs roster operators under the axioms and keeps what was checked."""

    def __init__(self):
        self.canon = Canon()
        self.checks = []

    def run(self, operator, state, **params):
        """Return the new state, or raise AxiomViolation and change nothing."""
        def record(verdicts):
            self.checks.append({"operator": operator, "axioms": verdicts})
        result = run_governed(operator, dispatch_operator(operator), state,
                              canon=self.canon, on_verdict=record, **params)
        return getattr(result, "after", result)

    def stamp(self):
        """Governance section for a receipt.

        "transitions" is empty for modules whose output is not a state
        transition: the axioms in force are recorded, but none was tested.
        """
        return {
            "canon_head": self.canon.chain.head(),
            "axioms_in_force": [a["id"] for a in self.canon.active()],
            "transitions": self.checks,
        }
