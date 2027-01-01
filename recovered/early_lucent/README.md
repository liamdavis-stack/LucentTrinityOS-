# Early Lucent files

Supplied by Liam on 1 January 2027 and filed unchanged. File names were added
when they were filed.

| File | What it is |
|---|---|
| `intelligence_platform.py` | v4.0: 12 houses, 144 operators, proof and conjecture engines |
| `proof_system_v4.py` | v4.0 proof system, the program the report below describes |
| `proof_system_v4_report.txt` | A v4.0 report, dated December 2024. Neither program produces it |
| `resurrection_engine.py` | `M15Manifold` and `ResurrectionEngine`. A complete, simpler version of the damaged `ltos_christos_quantum_kernel.py`. Needs NumPy |
| `M15ManifoldVisualizer.jsx` | React page with charts and dials for the resurrection engine. Needs React, recharts and Tailwind |
| `LucentApp.jsx` | React app for browsing the 144 operators. Needs React, lucide-react and Tailwind |
| `iron_symmetry_prompt.md` | v3.1 oracle prompt |

## The report does not match the program

`proof_system_v4.py` has the same title and layout as the report, but running it
gives different results:

| | Report | Program |
|---|---|---|
| Functor | pass | fail |
| Monad | pass | fail |
| Cyclicity | pass, cycle 6 | fail, cycle 1 |
| Conjectures | 8 | 4 |
| Idempotent operators | 8 | 12 |
| Cyclic generators | 12 | 11 |

The program has no random parts that could explain this. The report was most
likely written by an AI rather than printed by a run.

Its functor and monad checks are real tests that can fail. Over all houses the
functor check passes in 0 of 144 cases, and the monad check passes only for
House XII. `intelligence_platform.py` replaced both with checks that always pass.

## What `intelligence_platform.py` proves

Checked by running it and by testing every combination of houses:

- It produces 4 conjectures, not the 8 in the report. CONJ-001, 004, 006 and 007
  fail their own conditions: there are no fixed points, and Apocalypse∘Genesis
  gives House VIII, not House I.
- House composition is addition modulo 12, and it is associative in all 1,728
  cases. `verify_associativity` has an arithmetic slip and would reject every one.
- `verify_functor`, `verify_monad`, `verify_identity` and `verify_homomorphism`
  always return True without checking. The functor law fails in all 144 cases.
- All 12 houses have the same pattern of properties, so every symmetry between
  houses holds by construction.
- Confidence percentages are typed into the code, not calculated.
- `resurrection_engine.py` always finishes in one step, because the adjustment
  replaces the state with the Omega state.
- In `LucentApp.jsx`, "Verify" marks any conjecture verified after a delay, and
  "Run Analysis" picks a random sentence.

## What `M15ManifoldVisualizer.jsx` does

Its simulation code was run 2,000 times at each of the 20 covenant settings, in
15 dimensions, with up to 100 steps and a target fidelity of 0.99. The page
itself was not run.

- Every run reached Omega, and fidelity never fell between steps.
- The covenant constant sets the speed. Average steps: 25.2 at 0.1, 4.0 at 0.5,
  1.0 at 1.0, 2.8 at 1.5 and 23.6 at 2.0.
- Each step moves the state part of the way to a fixed target, then rescales it
  to length 1. This is ordinary arithmetic, not a quantum computation.
- It always succeeds because nothing pushes back and the target is built in.

## `LTOS_Compiled_Core_Enhanced.py` (repository root)

The copy in the repository was cut off and could not run. Liam supplied the
complete file, which now replaces it with the code unchanged. Checked over all
4,096 codewords:

| Claim | Result |
|---|---|
| Golay [24,12,8] code | No. Its lightest nonzero codeword has weight 4, not 8 |
| Permutations preserve the code | No. They keep 64 and 16 of the 4,096 codewords |
| Projects onto the Leech lattice | No. It rounds to even integers, and 379 of 500 test states came back unchanged |
| Turns text into a repeatable unit vector | Yes |

The file's own last check prints `M24 generator 0 valid: False`, which is correct.

The genuine extended Golay code was built separately for comparison. It has 759
octads, and two different octads share 0, 2 or 4 positions, as
`iron_symmetry_prompt.md` says. `ltos_symmetry24/golay.py` uses the same
incorrect matrix, and its comments warn that it is a placeholder.

`finalize_sovereignty.py` still fails: it needs a `leech_basis` that no version
of this class defines.
