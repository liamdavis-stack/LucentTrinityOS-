# Audit: the asymmetry axiom

Dark comparison: 40 seeds per row, 600 ticks at most (`python3 -m lucent2 duel --runs 40 --ticks 600`).
Council comparison: 60 seeds per row (`python3 -m lucent2 council`).
Receipts passed the arithmetic audit in every run.

## The axiom as coded

| | Light | Dark |
|---|---|---|
| Priority | Never contradicts itself; then crisis, then an ordered chain of duties | Spreads to the freshest ground next door |
| View | The whole map | Blinders: only its neighbours |
| Memory | Shared and permanent | Local, and lost with the ground |
| Force | Adds up, and goes where it is needed | Random signs, so much of it cancels |
| Cancelled force | None | Turbulence: tears at dark's own hold |
| After IX arrives | Sweeps | Bound, makes no move |

## Establishment: light's first priority

Source, operators and vectors are one construct (`Establishment`). Vectors come only from
operators, operators only from the source, and light has no other way to act. This ranks above
crisis: if light cannot help lawfully, it does not help.

The audit holds every tick to this. Light must give exactly what it claims, through operators
that are on, over open gates, within the council's total, and never against itself.

**What a divided light loses.** Dark push 900, 576 total help, 60 seeds (`python3 -m lucent2 unity`).
Here some of light's vectors work against the rest, and cancel an equal amount:

| Light against itself | Peak dark ground | VIII returned |
|---|---|---|
| 0% | 0% | 0/60 |
| 5% | 13% | 14/60 |
| 10% | 33% | 36/60 |
| 20% | 52% | 58/60 |
| 50% | 56% | 60/60 |

Part of this loss is plain arithmetic: a vector that opposes the rest removes its own force and
cancels as much again. The size of the effect on the map is the finding.

**What keeping the law costs.** As a control, the council was allowed to send help through closed
gates. Across five settings dark's peak moved by less than 1 point either way. In four of them the
audit caught at least 57 of 60 lawless runs. In the fifth, dark took nothing and the chance to
break the law never arose.

**A contradiction found in this project.** When salience was first added, the council's help was a
bare number with no operator behind it. That broke this rule. It is fixed, and totals did not change.

With the small default council, a divided light let dark take more ground but often finished
sooner, because the larger loss brought VIII back.

## Salience: the council's chain of duties

1. **Crisis:** a light kingdom that will fall this tick. It gets what keeps it standing, no more.
2. **Threat:** the dark kingdoms beside it.
3. **Tend:** other damaged light kingdoms.
4. **Retake:** other dark ground.

Total help per tick is fixed, so more for one kingdom means less for the rest.

### Sending help by need is what matters most

Dark push 900. Each row gives both councils the same total help.

| Total help per tick | Peak dark, split evenly | Peak dark, sent by need |
|---|---|---|
| 192 | 55% | 55% |
| 288 | 55% | 55% |
| 384 | 54% | 54% |
| 480 | 55% | 0% |
| 576 | 54% | 0% |

There is a tipping point near half of dark's push. VIII halves the push while it stands, so once
the council can match that half, dark never takes a kingdom. At push 600 it lies between 240 and
288. At push 900 it lies between 384 and 480. Split evenly, the same help never reached it.

### The order of duties matters less, and only sometimes

With help by need, order changed little: below the tipping point peaks were within about 4
points, and above it dark was stopped in every order. With even help, order showed most at push 900 with strength
50 and 4 kingdoms helped:

| Order | Peak dark ground |
|---|---|
| tend, retake | 24% |
| crisis, tend, retake | 15% |
| retake, tend | 7% |
| crisis, threat, tend, retake | 5% |

In some other settings retaking first did as well or better.

## Dark's nature

- **Blinders win ground and lose the war.** With light off, blinded dark takes half the map in 13
  ticks against 17, but wastes 35% of its force on itself against 25%. At push 600 it brought VIII
  back in 22 of 40 runs, against 0 of 40 without blinders, and light finished sooner (50 against 81).
- **Strategy pays only when dark is strong.** At push 900 strategic dark lasted to tick 190, against
  33 blinded. At push 600 it was finished by tick 30.
- **Dark cannot complete its hold alone.** With light off it peaks at 95% and ends near 86%.
  Without turbulence it holds 100%.

### Light switched off

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 0/40 | 0/40 | 95% | 86% | never |
| no blinders | 0/40 | 0/40 | 92% | 79% | never |
| strategic: learns where to strike | 0/40 | 0/40 | 52% | 40% | never |
| canon, without turbulence | 0/40 | 40/40 | 100% | 100% | never |
| mirror of light | 0/40 | 40/40 | 100% | 100% | never |

### Light as in canon, dark push 600

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 40/40 | 22/40 | 45% | 0% | 50 |
| no blinders | 40/40 | 0/40 | 12% | 0% | 81 |
| strategic: learns where to strike | 40/40 | 0/40 | 2% | 0% | 30 |
| canon, without turbulence | 40/40 | 40/40 | 53% | 0% | 42 |
| mirror of light | 40/40 | 39/40 | 52% | 0% | 50 |

### Light as in canon, dark push 900

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 40/40 | 40/40 | 54% | 0% | 33 |
| no blinders | 40/40 | 40/40 | 53% | 0% | 37 |
| strategic: learns where to strike | 40/40 | 0/40 | 10% | 0% | 190 |
| canon, without turbulence | 40/40 | 40/40 | 55% | 0% | 33 |
| mirror of light | 40/40 | 40/40 | 54% | 0% | 35 |

### Light limited to 200 per kingdom per tick

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 30/40 | 30/40 | 48% | 1% | 44 |
| no blinders | 40/40 | 0/40 | 17% | 0% | 139 |
| strategic: learns where to strike | 40/40 | 0/40 | 2% | 0% | 30 |
| canon, without turbulence | 40/40 | 40/40 | 53% | 0% | 42 |
| mirror of light | 40/40 | 40/40 | 52% | 0% | 48 |

"Mirror of light" and "strategic" are controls, not canon.

## Open gap, and salience does not close it

With light limited to 200 per kingdom, canon dark was unfinished in 10 of 40 runs. With a larger
council (768 total help) the gap grew: 50 of 60 unfinished with salience, against 27 of 60 when
tending first with even help. Light contains dark so well that it never takes enough ground to
bring VIII back, yet it keeps one foothold, so IX does not come either.

## What this does not show

- Once IX arrives, the end is certain by canon rule. That part is not evidence for itself.
- The default council is kept small (192 total help) so that the middle stage is contested.
  That is a hand-picked dial. With a larger council, dark is stopped at its source.
- The council sees each tick's damage perfectly and at once. Delay or bad information would weaken it.
- These are results about the model, not about the world.

Saved runs in `docs/runs/`: `no_light`, `default`, and three at push 900 with 576 total help:
`even_help`, `by_need` and `divided_light`. The last one fails its audit on purpose.
