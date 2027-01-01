"""Controlled-NOT on two qubits.

Qubit 0 is the leftmost bit. Origin: LucentGhost GlassBitToolKit.
"""

from .base import OperatorResult


def cnot(state, control=0, target=1):
    n = len(state).bit_length() - 1
    if len(state) != 1 << n or not (0 <= control < n and 0 <= target < n and control != target):
        raise ValueError("state length must be a power of two and qubits must be in range")
    c, t = 1 << (n - 1 - control), 1 << (n - 1 - target)
    after = [state[i ^ t] if i & c else state[i] for i in range(len(state))]
    return OperatorResult(state, after, "cnot", {"symbol": "CNOT", "control": control, "target": target})
