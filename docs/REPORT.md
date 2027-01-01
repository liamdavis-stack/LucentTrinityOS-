# Lucent system report

1 January 2027. Updated after the missing files for HillGenPro and 7VEL were recovered.

## Summary

The axiom engine is usable. Operators can now be developed in a sandbox and
promoted to a roster of nine. LucentGhost is part of this repository, and its
GlassBit circuits run under the axioms. HillGenPro and 7VEL work again.

## 1. Is the axiom engine usable?

Yes. From a fresh clone, with only Python 3, these all worked: adding a guidance
axiom, adding an enforced axiom, the kernel refusing a result that broke it,
retiring it, and rejecting an invalid rule. Each command took about 0.06 seconds.

| Axiom | Meaning | Type |
|---|---|---|
| CONSERVATION | The total before and after an operator is equal | Enforced |
| CONTINUITY | No part of a state disappears or goes negative | Enforced |

What it cannot do:

- **Judge prose.** It finds duplicate statements, not contradictory ones.
- **Enforce guidance axioms.** People and models apply those by judgment.
- **See phases.** Rules see the weight of each part, |z|^2 for an amplitude.
- **Stop direct calls.** Python code that calls an operator function itself
  bypasses the kernel and the axioms.
- **Prove authorship.** Receipts reveal hand edits. They are not signatures.

## 2. Operator sandbox and roster

Drafts live in `sandbox/operators/`, out of the kernel's reach. A draft is
promoted only after a trial. Guide: `docs/operators/sandbox.md`.

| Operator | Symbol | What it does | Origin |
|---|---|---|---|
| base | base | Returns the state unchanged | Already here |
| cross | Cross | Cycles three qubits | Already here |
| omega_delta | ΩΔ | Pauli-Z matrix; only tags a counts state | Already here |
| theta_entanglement_exchange | Θᴱ | Swaps subsystems B and C | Already here |
| xi_gamma | Ξᴳ | Moves 16 from part 000 to part 111 | Already here |
| hadamard | H | Hadamard gate on one qubit | LucentGhost GlassBit |
| pauli_x | X | Bit flip on one qubit | LucentGhost GlassBit |
| pauli_z | Z | Phase flip on one qubit | LucentGhost GlassBit |
| cnot | CNOT | Controlled flip on two qubits | LucentGhost GlassBit |

The trial found one thing worth a decision. `xi_gamma` broke CONSERVATION on 6
of 200 random states: when part 000 holds less than 16, it creates weight from
nothing. The kernel refuses those runs, so nothing wrong gets through, but the
operator could instead move only what is there.

## 3. Graft into LucentGhost

| Module | State | Governed by the axioms |
|---|---|---|
| GlassBitToolKit | Works | Yes. Every gate is checked and listed in the receipt |
| TempleBuilderPlus | Works | Recorded only. Saved receipts name the axioms in force |
| Main menu v0.2 | Works | Every option works. It uses the v0.1 functions for the map randomizers, WAD list, Anathema and Lucent-C |
| Main menu v0.1 (`lucentghost.py`) | Works | No |
| Lucent-C (`bin/lucentc`) | Works | No. It issues 7VEL verdicts |
| HillGenPro | Works | Recorded only. Saved receipts name the axioms in force |
| 7VEL | Works | No. It issues verdicts, and its output format is unchanged |

TempleBuilderPlus produces text and HillGenPro builds vector spaces. Neither is
a state transition, so the two enforced axioms have nothing to test there. Their
receipts say so with an empty `transitions` list.

`lucent_operators.py`, `lucentghost.py`, `bin/lucentc` and the receipts are the
original files from iSH. They had never been committed.

`core/` holds the original files from iSH, unchanged. `bin/7vel` expected a `V7`
object that `core/verdicts.py` does not have, so it could not start even with
them. It now reads the verdict table in `core/verdicts.py`, whose numbering
matches the README.

GlassBit can also run any fitting roster operator with `OP name`, so a newly
promoted operator is available there at once.

## 4. Evidence

- 76 tests pass. Without NumPy and Qiskit, as in iSH, 69 pass and the 2 files
  that need Qiskit are skipped. That was checked on Python 3.9, 3.11 and 3.13.
- With enforcement deliberately switched off, 4 tests fail, as they should.
- 200 random circuits (2,400 gates) gave exactly the same states as the original
  GlassBit code, and matched Qiskit to rounding error (1e-16).
- A governed 14-qubit GHZ circuit took 0.3 seconds on the test machine.

Not tested: iSH itself, and the Lean and Coq files.

## 5. Problems that remain

1. **Eight Python files cannot be parsed**, so they cannot run:
   `Houses/House_XIX/gravity_auditor.py`, `LTOS_Compiled_Core_Enhanced.py`,
   `LucentUX_v4.py`, `OperatorAlgebra.py`, `QuantumCross.py`, `lt_os_quantum.py`,
   `ltos_christos_quantum_kernel.py` and `replay/replay/demo_cli.py`. Some look
   like damaged pastes.
2. **`validation/validator.py` approves everything.** It returns `valid: True`
   without checking. Nothing in the engine uses it.
3. **The formal proofs are incomplete.** `reach_omega.lean` has two `sorry` gaps,
   and `Convergence.lean` contains damaged text and assumes `reach_omega` as an
   axiom. Claims that rest on them are not proven.
4. **Two copies of the project.** The old LucentGhost repository is unchanged.
   Archive it, so that changes go to one place.
5. **The map list resets.** `lucentghost.py` refills the `maps` table from its
   built-in list at every start, so maps added to the database are lost. Saved
   runs and receipts are kept.
6. **Lucent-C stops on an unknown format.** For example, `:out bad`.

## 6. Suggested order

1. Add new axioms and operators.
2. Repair or remove the eight broken files.
3. Archive the old LucentGhost repository.
