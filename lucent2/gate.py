"""The two-door gate and the seven verdicts, shared by both applications."""
from enum import Enum


class Gate(Enum):
    BOTH_CLOSED = (False, False)
    LEFT_OPEN = (True, False)
    RIGHT_OPEN = (False, True)
    BOTH_OPEN = (True, True)

    @classmethod
    def of(cls, left, right):
        return cls((bool(left), bool(right)))


class V7(Enum):
    """7VEL, frozen canonical order."""
    YES = 1
    NO = 2
    MAYBE = 3
    NOT_LIKELY = 4
    LIKELY = 5
    UNABLE_TO_DETERMINE = 6
    EMPTY_SET = 7
