# Operator roster

Generated from `src/axiom_engine/operators/` by `./operator`. Do not edit by hand.

Operators: 9. Ledger receipts: 9. Head: `524e9288abf1`.

- **Contract** is the mathematical definition. It is what the code does.
- **Symbolic** text is metadata. It never changes what an operator does.

## base (base)

Returns the state unchanged, with audit metadata.

- Version: 1.0.0
- Forms: state

## cnot (CNOT)

Controlled-NOT on two qubits of a state vector: flips the target when the control is |1>. Parameters: control (0) and target (1).

- Version: 1.0.0
- Forms: state

## cross (Cross)

8x8 permutation unitary on three qubits: |a b c> becomes |b c a>. Applying it three times restores the input.

- Version: 1.0.0
- Forms: matrix

## hadamard (H)

Hadamard gate on one qubit of a state vector: |0> becomes (|0>+|1>)/√2 and |1> becomes (|0>-|1>)/√2. Parameter: target (0 by default).

- Version: 1.0.0
- Forms: state

## omega_delta (ΩΔ)

Pauli-Z. Without a state it returns the 2x2 matrix diag(1, -1). Given a counts state it only adds the tag op = ΩΔ; the counts do not change.

- Version: 1.0.0
- Forms: matrix, state
- Symbolic: Sealing: closure, marking or covenantal boundary applied to a state transition.

## pauli_x (X)

Pauli-X on one qubit of a state vector: swaps |0> and |1>. Parameter: target (0 by default).

- Version: 1.0.0
- Forms: state

## pauli_z (Z)

Pauli-Z on one qubit of a state vector: negates the |1> amplitudes. This is the action of the ΩΔ matrix. Parameter: target (0 by default).

- Version: 1.0.0
- Forms: state

## theta_entanglement_exchange (Θᴱ)

Swaps subsystems B and C of a four-part state vector A, B, C, D, each of dimension d (2 by default).

- Version: 1.0.0
- Forms: state

## xi_gamma (Ξᴳ)

Lowers part 000 by 16 and raises part 111 by 16. Parts cannot go below zero, so a state with less than 16 in part 000 breaks CONSERVATION and is refused.

- Version: 1.0.0
- Forms: state
