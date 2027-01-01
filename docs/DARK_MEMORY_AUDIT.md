# Audit: the asymmetry axiom

40 seeds per row, 600 ticks at most. Receipts passed the arithmetic audit in every run.
Repeat with `python3 -m lucent2 duel --runs 40 --ticks 600`.

## The axiom as coded

| | Light | Dark |
|---|---|---|
| Priority | Tends its own kingdoms, then retakes | Spreads to the freshest ground next door |
| View | The whole map | Blinders: only its neighbours. It ignores what it holds and what its others do |
| Memory | Shared and permanent | Local, and lost with the ground |
| Force | Adds up | Random signs, so much of it cancels |
| Cancelled force | None | Turbulence: tears at dark's own hold |
| After IX arrives | Sweeps | Bound, makes no move |

## Findings

1. **Blinders win ground and lose the war.** With light off, blinded dark takes half the map in
   13 ticks on average, against 17 without blinders. More of its force is wasted on itself: 35%
   against 25%. At push 600 its rush brought VIII back in 25 of 40 runs, against 0 of 40 without
   blinders, and light finished at tick 47 instead of 111.
2. **Strategy pays only when dark is strong.** At push 900, strategic dark stayed small, never woke
   VIII and lasted to tick 321, against 33 when blinded. At push 600 it was contained at 4%.
3. **Dark still cannot complete its hold on its own.** With light off it peaks at 95% and ends near
   86%. Without turbulence it holds 100%.
4. **Light's priority is not yet shown to help.** With ample help it made no difference. With
   scarce help, tending first usually did worse than retaking first. At push 900, strength 50 and
   4 kingdoms helped per tick, dark peaked at 49% against 20% (100 seeds). Damage keeps coming
   from the dark kingdom next door, so tending alone treats the symptom.
5. **Strength of help matters a great deal.** At push 600, raising each council member's help from
   12 to 50 cut dark's peak from 46% to under 2%. An earlier note that help was not needed is
   true only of who wins in the end.

## Results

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
| canon: blinded | 40/40 | 25/40 | 46% | 0% | 47 |
| no blinders | 40/40 | 0/40 | 12% | 0% | 111 |
| strategic: learns where to strike | 40/40 | 0/40 | 4% | 0% | 88 |
| canon, without turbulence | 40/40 | 40/40 | 52% | 0% | 41 |
| mirror of light | 40/40 | 39/40 | 51% | 0% | 48 |

### Light as in canon, dark push 900

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 40/40 | 40/40 | 54% | 0% | 33 |
| no blinders | 40/40 | 40/40 | 53% | 0% | 37 |
| strategic: learns where to strike | 40/40 | 0/40 | 16% | 0% | 321 |
| canon, without turbulence | 40/40 | 40/40 | 56% | 0% | 33 |
| mirror of light | 40/40 | 40/40 | 54% | 0% | 35 |

### Light limited to 200 per kingdom per tick

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 26/40 | 25/40 | 46% | 1% | 44 |
| no blinders | 40/40 | 0/40 | 12% | 0% | 104 |
| strategic: learns where to strike | 40/40 | 0/40 | 3% | 0% | 88 |
| canon, without turbulence | 40/40 | 40/40 | 52% | 0% | 41 |
| mirror of light | 40/40 | 40/40 | 51% | 0% | 48 |

"Mirror of light" and "strategic" are controls, not canon.

## Open gap

With light limited to 200, canon dark was unfinished in 14 of 40 runs. Dark held a little ground:
too little to bring VIII back at 50%, and too much for IX to come without VIII. Light's limit is
not canon, but the gap between those two triggers is real.

## What this does not show

- Once IX arrives, the end is certain by canon rule. That part is not evidence for itself.
- `council_reach` (16 kingdoms per tick) and the strength of help are hand-picked dials.
- These are results about the model, not about the world.

Saved runs in `docs/runs/`: `no_light`, `blinded` and `strategic` (both at push 900).
