"""CONTINUITY as a validator predicate. The rule lives in axioms/canon/."""
from ..injection import Canon
from ..rules import compile_rule


def identity_continuity(before, after, meta=None):
    return compile_rule(Canon().get("CONTINUITY")["rule"])(before, after)
