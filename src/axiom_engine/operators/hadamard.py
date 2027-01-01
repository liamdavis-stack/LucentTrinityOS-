"""Hadamard gate on one qubit.

Qubit 0 is the leftmost bit. Origin: LucentGhost GlassBitToolKit.
"""

import math

from .base import OperatorResult


def hadamard(state, target=0):
    n = len(state).bit_length() - 1
    if len(state) != 1 << n or not 0 <= target < n:
        raise ValueError("state length must be a power of two and qubits must be in range")
    bit = 1 << (n - 1 - target)
    r = 1 / math.sqrt(2)
    after = [0j] * len(state)
    for i, amp in enumerate(state):
        after[i & ~bit] += r * amp
        after[i | bit] += -r * amp if i & bit else r * amp
    return OperatorResult(state, after, "hadamard", {"symbol": "H", "target": target})
