"""CONSERVATION as a validator predicate. The rule lives in axioms/canon/."""
from ..injection import Canon
from ..rules import compile_rule


def total_conservation(before, after, meta=None):
    return compile_rule(Canon().get("CONSERVATION")["rule"])(before, after)
