# Recovered from iSH

Work found in the iSH home folder in January 2027 that had never reached GitHub.
The first commit that added this folder holds the originals, unchanged.

| Path | What it is |
|---|---|
| `games/` | `adventure`, `curses_adventure`, `advanced_roguelike`, `chooserpg`, `tron.py` |
| `qiskit_display/` | Bell, GHZ, Grover, QFT, QPE, Shor placeholder, teleportation and VQE circuits. Needs Qiskit |
| `quantum_ascii/` | Text drawings of Bell, GHZ and QFT circuits |
| `modules/axioms/` | An earlier 13-axiom engine (`core.py`, `engine.py`) |
| `modules/operators/`, `equations/` | Liam Davis time travel operator, NumPy and Qiskit versions |
| `lucenttech/` | `lucentspirit` web probe and `hillgenpro` Hilbert space generator |
| `lucent_erss_v01.py` | Entropic Restoration Simulation Sandbox |
| `lucent`, `lucent_demo.py`, `lucent_repl.py` | Lucent-C and LucentGhost prompts |
| `lucenttrinityos_ish/` | FastAPI dashboard. Needs the packages in its `requirements.txt` |
| `lucentghost_bootstrap/` | Original LucentGhost installer, with the 20-map DOOM list |
| `early_lucent/` | 144-operator platform, resurrection engine, React app and v3.1 prompt. See its README |
| `manifests/` | Manifests and glossary from the old `/root` repository |

These files are kept as history. The axiom engine, operators and LucentGhost
elsewhere in this repository are the current versions.

## Repairs

- `qiskit_display/`: line breaks had been saved as the characters `\n`.
- `lucent_erss_v01.py`: a cut-off first draft was pasted above the complete program. The complete one is kept.
- `games/advanced_roguelike`: the ending was cut off. It now ends like `curses_adventure`.
- `lucent_repl.py`: the last lines were missing and have been written new.
- `ld_time_travel.py`: a stray shell command on the first line was removed.

## Still damaged

- `ltos_christos_quantum_kernel.py`: cut off in the middle and at the end.
- `lucentghost_bootstrap/bootstrap_lucentghost.py`: shell commands are mixed into the code.

## Limits of the validators

`validate.py` and `validate_ltos.py` add a number to its own negative, so the
result is always 0. They cannot fail, so they do not test the theory.
