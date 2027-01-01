"""Pauli-X (bit flip) on one qubit.

Qubit 0 is the leftmost bit. Origin: LucentGhost GlassBitToolKit.
"""

from .base import OperatorResult


def pauli_x(state, target=0):
    n = len(state).bit_length() - 1
    if len(state) != 1 << n or not 0 <= target < n:
        raise ValueError("state length must be a power of two and qubits must be in range")
    bit = 1 << (n - 1 - target)
    after = [state[i ^ bit] for i in range(len(state))]
    return OperatorResult(state, after, "pauli_x", {"symbol": "X", "target": target})
