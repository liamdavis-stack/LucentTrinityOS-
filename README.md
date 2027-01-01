# Lucent 2.0 (alpha)

One core of operators, vectors, gates and receipts, with two things built on it:

- **Agent governance:** an AI agent's request must be lawful, and approved where required, before it runs.
- **The kingdom circuit:** a simulation of light and dark contesting a network of kingdoms.

Conceived by Liam Davis. Plain Python with no dependencies, so it should suit iSH.
Year 1 is [LucentGhost](https://github.com/liamdavis-stack/LucentGhost) and
[LucentTrinityOS-](https://github.com/liamdavis-stack/LucentTrinityOS-).

```sh
python3 -m lucent2 govern                 # agent governance demo
python3 -m lucent2 watch --spread 900     # draw a hard-fought run
python3 -m lucent2 run --save run.jsonl   # run, audit and save receipts
python3 -m lucent2 audit run.jsonl        # check and replay saved receipts
python3 -m lucent2 explain run.jsonl      # say why a run ended as it did
python3 -m lucent2 duel                   # let dark learn, and compare
python3 -m lucent2 falsify --runs 200     # try to break the model
```

## Does light always win?

Yes, while light has memory. The code contains no rule that picks a winner.

- **Proved:** if light learns at least one unit per tick without limit, every kingdom's dark
  reaches zero and stays there, whatever dark does (`proofs/Elimination.v`).
- **Tested:** random hostile settings always finish within the proved bound.
- **Control:** with memory switched off, dark takes the map. A test fails if that ever stops
  being true, because it would mean the result had been hard-coded.
- **The catch:** if light's answer is limited, dark can hold its source forever unless VIII
  returns. See `docs/DARK_MEMORY_AUDIT.md`.

The proof covers the update rule for one kingdom. That the Python follows the rule is tested,
not proved. This is a result about the model, not evidence about the world.

## Limits

- The governor protects only actions that are sent through it. It is not a sandbox, and
  approver names are plain strings, so real use needs real authentication.
- A hash chain shows edits, but a full rewrite is only visible if you kept the head
  hash somewhere else, or replay the seed.

See `docs/CANON_MAP.md` for how each idea became code, and which choices are provisional.
