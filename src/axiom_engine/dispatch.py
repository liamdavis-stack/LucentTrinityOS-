"""
Canonical operator dispatch for LucentTrinityOS.

Goal:
- Provide a stable API CI can validate:
    from src.axiom_engine.dispatch import dispatch_operator
    op = dispatch_operator("cross")  # returns a callable operator
"""

from __future__ import annotations

import importlib

from typing import Callable, Dict, Any

# Import canonical operator callables from axiom_engine
from src.axiom_engine.operators.cross import cross, cross_inverse
from src.axiom_engine.operators.omega_delta import omega_delta
from src.axiom_engine.operators.theta_entanglement_exchange import theta_entanglement_exchange
from src.axiom_engine.roster import Roster


_REGISTRY: Dict[str, Callable[..., Any]] = {
    "cross": cross,
    "cross_inverse": cross_inverse,
    "omega_delta": omega_delta,
    "theta_entanglement_exchange": theta_entanglement_exchange,
}


def dispatch_operator(name: str) -> Callable[..., Any]:
    """
    Return the operator callable registered under `name`, or on the roster.

    Raises:
        KeyError if the operator name is unknown.
    """
    if name in _REGISTRY:
        return _REGISTRY[name]
    roster = Roster().names()
    if name in roster:
        return getattr(importlib.import_module(f"src.axiom_engine.operators.{name}"), name)
    known = ", ".join(sorted(set(_REGISTRY) | set(roster)))
    raise KeyError(f"Unknown operator '{name}'. Known: {known}")
