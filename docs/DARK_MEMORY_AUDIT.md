# Audit: what happens when dark learns too

20 seeds per row, 1,500 ticks at most, 8x8 map, starting push 600. Every run's receipts
passed the arithmetic audit. Repeat it with `python3 -m lucent2 duel`.

## Finding

1. **With unlimited light, dark's learning never matters.** This is because of a rule, not a
   contest. A kingdom holds 1,000 units, light moves last in each tick, and light's memory has
   no ceiling. Once light can refill a whole kingdom in one tick, a push of any size is erased.
2. **With limited light, dark cannot take the map but can hold its source.** In the saved losing
   run, every other kingdom is clear at the end and the source is not.
3. **VIII's return breaks the siege.** It halves dark's push. At a limit of 500, light never
   won a run without it.
4. **VIII is not enough if dark's strength grows much faster than light can answer.** At the
   fastest learning rate light won 0 of 20, even with VIII back.

## Results

### Light unlimited

| Dark learns | Light won | VIII returned | Won, VIII back | Won, VIII not back | Mean peak dark ground |
|---|---|---|---|---|---|
| nothing | 20/20 | 4 | 4/4 | 16/16 | 39% |
| to push harder | 20/20 | 6 | 6/6 | 14/14 | 42% |
| to push harder, 8x faster | 20/20 | 19 | 19/19 | 1/1 | 53% |
| where to strike | 20/20 | 0 | 0/0 | 20/20 | 15% |
| to coordinate (outside canon) | 20/20 | 20 | 20/20 | 0/0 | 52% |
| all three | 20/20 | 0 | 0/0 | 20/20 | 24% |

### Light limited to 500

| Dark learns | Light won | VIII returned | Won, VIII back | Won, VIII not back | Mean peak dark ground |
|---|---|---|---|---|---|
| nothing | 4/20 | 4 | 4/4 | 0/16 | 39% |
| to push harder | 6/20 | 6 | 6/6 | 0/14 | 42% |
| to push harder, 8x faster | 0/20 | 19 | 0/19 | 0/1 | 53% |
| where to strike | 0/20 | 0 | 0/0 | 0/20 | 15% |
| to coordinate (outside canon) | 20/20 | 20 | 20/20 | 0/0 | 52% |
| all three | 0/20 | 0 | 0/0 | 0/20 | 24% |

### Light limited to 500, VIII returns at 10%

| Dark learns | Light won | VIII returned | Won, VIII back | Won, VIII not back | Mean peak dark ground |
|---|---|---|---|---|---|
| nothing | 20/20 | 20 | 20/20 | 0/0 | 12% |
| to push harder | 20/20 | 20 | 20/20 | 0/0 | 12% |
| to push harder, 8x faster | 0/20 | 20 | 0/20 | 0/0 | 14% |
| where to strike | 18/20 | 18 | 18/18 | 0/2 | 11% |
| to coordinate (outside canon) | 20/20 | 20 | 20/20 | 0/0 | 14% |
| all three | 20/20 | 20 | 20/20 | 0/0 | 13% |

With no dark learning and VIII returning at 10%, light won 0 of 20 at limits of 100, 200 and
300, and 20 of 20 at 400. The source pushes 600, which VIII halves to 300. So light has to
out-push half the source.

## Why the source holds out

The rules form a circle. IX acts only after dark's effects are gone. The source keeps making
effects until IX removes V. If light cannot out-push the source, IX never gets its opening.

VIII would break the circle, but it returns only when dark holds 50% of the map. The source is
one kingdom, so a long siege never triggers it. This is also why dark does better by learning
where to strike: it takes less ground, so it never wakes VIII. Coordinating backfires for the
same reason. It takes more ground, and VIII comes back.

## Evidence from two runs

Same seed, same learning, same limit on light. Only VIII's return threshold differs.

| | `runs/held.jsonl` | `runs/won.jsonl` |
|---|---|---|
| VIII returns at | 50% dark ground | 10% dark ground |
| VIII returned | never | tick 30 |
| Dark's peak | 27% | 11% |
| Result | source still dark at tick 800: push 849, answer 500 | light finished at tick 330 |

```sh
python3 -m lucent2 explain docs/runs/held.jsonl
python3 -m lucent2 audit docs/runs/held.jsonl
```

Push and answer are averages over the last 50 ticks, before the 1,000-unit cap is applied.

## What is proved

In `proofs/Elimination.v`, for the rule of one kingdom:

- `full_answer_wins`: once light can refill a kingdom in one tick, no push survives the tick
- `siege_never_ends`: if light is limited and always out-pushed, that kingdom never clears

## Limits

- These results are about this model and these dials, not real adversaries.
- Dark's learning is simple: steady growth, and a running score for each target.
- Dark learning was tested as an experiment. It is off by default and is not canon.
