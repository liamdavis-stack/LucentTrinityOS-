"""The I-IX canon and the vectors that flow from it.

An operator's state can change. Its nature cannot.
"""
from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType


class CanonError(RuntimeError):
    """Raised when code tries to do something the canon forbids."""


class Side(Enum):
    LIGHT = "light"
    DARK = "dark"


@dataclass(frozen=True)
class Nature:
    name: str
    side: Side
    starts_on: bool
    role: str


CANON = MappingProxyType({n.name: n for n in (
    Nature("I", Side.LIGHT, True, "governs; the gate everything passes through"),
    Nature("II", Side.LIGHT, True, "governed by I"),
    Nature("III", Side.LIGHT, True, "governed by I"),
    Nature("IV", Side.LIGHT, True, "unified"),
    Nature("V", Side.DARK, False, "governs VI; maximizes disorder"),
    Nature("VI", Side.DARK, False, "governed by V"),
    Nature("VII", Side.LIGHT, True, "self-determining; negates corruption"),
    Nature("VIII", Side.LIGHT, True, "resists, then yields willingly; stays positive when off"),
    Nature("IX", Side.LIGHT, False, "the finality"),
)})

COUNCIL = ("I", "II", "III", "IV", "VII")  # must all approve the act of IX


@dataclass(frozen=True)
class Vector:
    """A push from an operator. Its side is read from the operator, never set."""
    operator: str
    source: object
    target: object
    magnitude: int
    phase: int = 1

    def __post_init__(self):
        if self.operator not in CANON:
            raise CanonError(f"no such operator: {self.operator}")
        if self.magnitude < 0 or self.phase not in (1, -1):
            raise CanonError("magnitude must be >= 0 and phase must be +1 or -1")
        if self.side is Side.LIGHT and self.phase != 1:
            raise CanonError("light vectors are always in phase")

    @property
    def side(self):
        return CANON[self.operator].side


def combine(vectors):
    """The asymmetry axiom: light compounds, dark cancels itself.

    Light vectors add. Dark vectors carry signs, so they partly cancel.
    """
    vectors = list(vectors)
    if len({v.side for v in vectors}) > 1:
        raise CanonError("light and dark never merge")
    return abs(sum(v.phase * v.magnitude for v in vectors))


class Contradiction(CanonError):
    """Light was asked to act against itself. Nothing outranks refusing this."""


class Establishment:
    """Light's first priority: source, operators and vectors, three and one.

    Operators come from the source and vectors come from operators. Light has no
    other way to act: every deed passes through speak(), whole or not at all.
    """
    source = Side.LIGHT
    operators = tuple(n.name for n in CANON.values() if n.side is Side.LIGHT)

    def speak(self, vectors, on, limit=0):
        """Join vectors into one answer. Returns what each operator truly gave.

        With a limit, the vectors themselves are made smaller, so that light
        never claims more than it delivers.
        """
        vectors = list(vectors)
        for v in vectors:
            if v.operator not in self.operators:
                raise Contradiction(f"{v.operator} is not from the source of light")
            if not on[v.operator]:
                raise Contradiction(f"{v.operator} is off and cannot send a vector")
        if len({v.target for v in vectors}) > 1:
            raise Contradiction("one answer cannot have two targets")
        given, room = {}, limit or sum(v.magnitude for v in vectors)
        for v in vectors:
            part = min(v.magnitude, room)
            given[v.operator] = given.get(v.operator, 0) + part
            room -= part
        return given
