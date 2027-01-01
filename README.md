# Lucent 2.0

**Version 0.1.** The math will be settled for 100% darkness loss and 100% VIII return.

Where that stands in this version:

| Goal | Proved in Coq | Tested | Still to settle |
|---|---|---|---|
| 100% darkness loss | The rule for one kingdom | Every run with light's memory and the guaranteed ending on, including 300 hostile ones | One proof for the whole map |
| 100% VIII return | A countdown that loses at least 1 per tick must end | 100 of 100 runs in each of 6 settings | A proof joining VIII's yield, its return and IX |

That the Python follows the proved rules is tested, not proved.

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
python3 -m lucent2 duel                   # compare canon dark with a mirror of light
python3 -m lucent2 salience               # what sacrifice and restoration add
python3 -m lucent2 council                # help by need against even help
python3 -m lucent2 unity                  # what self-contradiction costs light
python3 -m lucent2 falsify --runs 200     # try to break the model
```

## Does light always win?

In canon, yes. Two different things cause it:

- **Dark undoes itself.** Its cancelled force turns inward. Even with light switched off, it
  cannot complete its hold on the map.
- **IX finishes it.** After judgment, IX binds V and VI, and light sweeps away what is left.
  This part is canon written as a rule, so it is not evidence for itself.
- **VIII always returns,** and IX comes only with it.

Because the ending is guaranteed, winning does not test the other axioms. `experiments/axioms.py`
does: it removes the guarantee, then removes axioms. See `docs/ASYMMETRY_AUDIT.md`.

The proof covers the update rule for one kingdom. That the Python follows the rule is tested,
not proved. This is a result about the model, not evidence about the world.

## Limits

- The governor protects only actions that are sent through it. It is not a sandbox, and
  approver names are plain strings, so real use needs real authentication.
- A hash chain shows edits, but a full rewrite is only visible if you kept the head
  hash somewhere else, or replay the seed.

See `docs/DEVELOPMENT.md` for the full story, including what went wrong, and
`docs/CANON_MAP.md` for how each idea became code, and which choices are provisional.
