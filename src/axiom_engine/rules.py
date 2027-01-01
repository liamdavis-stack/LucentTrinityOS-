"""
Axiom rule language: one boolean expression over `before` and `after`.

Rules are data, often pasted in from a chat, so they are never run as plain
Python. Only the syntax and functions listed here are accepted: no imports,
attributes, indexing, strings of code, or powers.

A state is either a counts dict ({"000": 256}) or a vector of amplitudes
(a list, or {"psi": [...]}). Both are read as weights: counts weigh
themselves, an amplitude z weighs |z|^2. One rule therefore covers both.
"""

from __future__ import annotations

import ast
import math
from typing import Any, Callable, Dict


class RuleError(ValueError):
    """The rule is not valid in the axiom rule language."""


def _is_number(x: Any) -> bool:
    return isinstance(x, (int, float, complex)) and not isinstance(x, bool)


def weights(state: Any) -> Dict[Any, float]:
    """Return {key: weight} for a state; raise TypeError if it is not one."""
    if isinstance(state, dict) and "psi" in state:
        state = state["psi"]
    if hasattr(state, "tolist"):  # NumPy arrays, without importing NumPy
        state = state.tolist()
    if isinstance(state, dict):
        # Non-numeric entries (e.g. omega_delta's "op" tag) are metadata.
        return {k: v for k, v in state.items()
                if _is_number(v) and not isinstance(v, complex)}
    if isinstance(state, (list, tuple)):
        out = {}
        for i, z in enumerate(state):
            # JSON has no complex type, so [re, im] is accepted as one.
            if isinstance(z, (list, tuple)) and len(z) == 2 and all(map(_is_number, z)):
                z = complex(z[0], z[1])
            if not _is_number(z):
                raise TypeError("vector states must contain only numbers")
            out[i] = abs(z) ** 2
        return out
    raise TypeError(f"not a state: {type(state).__name__}")


def is_state(x: Any) -> bool:
    try:
        weights(x)
    except TypeError:
        return False
    return True


# Inside a rule, `before` and `after` are already {key: weight} dicts.
FUNCTIONS: Dict[str, Callable[..., Any]] = {
    "total": lambda s: sum(s.values()),
    "keys": lambda s: s.keys(),
    "values": lambda s: s.values(),
    "value": lambda s, k: s.get(k, 0),
    "close": lambda a, b: math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9),
    "abs": abs, "all": all, "any": any, "len": len,
    "max": max, "min": min, "sum": sum,
}

_ALLOWED = (
    ast.Expression, ast.BoolOp, ast.And, ast.Or, ast.UnaryOp, ast.Not, ast.USub,
    ast.BinOp, ast.Add, ast.Sub, ast.Mult, ast.Div, ast.Mod,
    ast.Compare, ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.In, ast.NotIn,
    ast.Call, ast.GeneratorExp, ast.comprehension, ast.Name, ast.Load, ast.Store,
    ast.Constant,
)


def compile_rule(rule: str) -> Callable[[Any, Any], bool]:
    """Validate `rule` and return a predicate(before, after) -> bool."""
    try:
        tree = ast.parse(rule.strip(), mode="eval")
    except (SyntaxError, ValueError) as e:
        raise RuleError(f"rule does not parse: {e}") from e

    nodes = list(ast.walk(tree))
    bound = {n.id for n in nodes if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    if bound & (set(FUNCTIONS) | {"before", "after"}):
        raise RuleError("a loop variable may not reuse a built-in name")
    known = set(FUNCTIONS) | {"before", "after"} | bound
    for n in nodes:
        if not isinstance(n, _ALLOWED):
            raise RuleError(f"'{type(n).__name__}' is not allowed in a rule")
        if isinstance(n, ast.Name) and n.id not in known:
            raise RuleError(f"unknown name '{n.id}'. Known: before, after, "
                            + ", ".join(sorted(FUNCTIONS)))
        if isinstance(n, ast.Call) and (
                not isinstance(n.func, ast.Name) or n.func.id not in FUNCTIONS or n.keywords):
            raise RuleError("only the listed functions can be called")
        if isinstance(n, ast.Constant) and not isinstance(n.value, (bool, int, float, str)):
            raise RuleError("constants must be numbers, strings or booleans")
    if not any(isinstance(n, ast.Name) and n.id in ("before", "after") for n in nodes):
        raise RuleError("rule must refer to `before` or `after`")

    code = compile(tree, "<axiom>", "eval")

    def predicate(before: Any, after: Any) -> bool:
        scope = {"__builtins__": {}, **FUNCTIONS,
                 "before": weights(before), "after": weights(after)}
        result = eval(code, scope)  # noqa: S307 - syntax restricted above
        if not isinstance(result, bool):
            raise RuleError("rule must produce true or false")
        return result

    return predicate
