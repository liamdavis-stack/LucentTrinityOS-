# Audit: the asymmetry axiom

All numbers use light's full order of salience unless a table says otherwise. Receipts passed
the audit in every run, except in controls that break light's law on purpose.
Commands: `salience`, `council`, `unity`, and `duel --runs 40 --ticks 600`.

## The axiom as coded

| | Light | Dark |
|---|---|---|
| Priority | 1 continuity, 2 crisis rescue, 3 sacrifice, 4 restoration | Spreads to the freshest ground next door |
| View | The whole map | Blinders: only its neighbours |
| Memory | Shared and permanent | Local, and lost with the ground |
| Force | Adds up, and goes where it is needed | Random signs, so much of it cancels |
| Cancelled force | None | Turbulence: tears at dark's own hold |
| After IX arrives | Sweeps | Bound, makes no move |

## Light's salience

1. **Continuity:** source, operators and vectors act as one and never contradict themselves.
2. **Crisis rescue:** the council first keeps standing any light kingdom about to fall.
3. **Sacrifice:** if that is not enough, a light neighbour takes the excess darkness on itself,
   even if it falls. Darkness is moved, never made. VIII's seat is exempt, because without it
   the council could reach no one.
4. **Restoration:** every fallen kingdom is rebuilt, those who fell for another first.

Tending minor damage comes last. That step is not in Liam's list; it uses only what is left over.

### What each step adds (40 seeds, up to 4,000 ticks)

| Setting | Light's order | Peak dark ground | VIII forced back by lost ground | Finished |
|---|---|---|---|---|
| Push 600, default council | crisis, then tend, then retake | 46% | 19/40 | 40/40 |
| Push 600, default council | crisis, restoration | 44% | 23/40 | 40/40 |
| Push 600, default council | crisis, sacrifice, restoration | 37% | 9/40 | 40/40 |
| Push 900, council twice the default | crisis, then tend, then retake | 54% | 40/40 | 40/40 |
| Push 900, council twice the default | crisis, restoration | 54% | 40/40 | 40/40 |
| Push 900, council twice the default | crisis, sacrifice, restoration | 26% | 19/40 | 40/40 |
| Foothold: light limited to 200, large council | crisis, then tend, then retake | 29% | 6/40 | 40/40 |
| Foothold: light limited to 200, large council | crisis, restoration | 40% | 18/40 | 40/40 |
| Foothold: light limited to 200, large council | crisis, sacrifice, restoration | 23% | 1/40 | 40/40 |

- **Sacrifice adds the most.** It lowers dark's peak in every setting tested.
- **Restoration alone is mixed.** In the foothold test dark's peak rose, because help went to
  rebuilding before tending.
- Every fallen kingdom rose before finality in every finished run audited.
- **These peaks are fragile.** In the previous version the middle setting peaked at 9%, not 26%.
  The only change was VIII and IX arriving one tick later.

### Help by need against even help (push 900, 60 seeds)

| Total help per tick | Peak dark, split evenly | Peak dark, sent by need |
|---|---|---|
| 192 | 54% | 54% |
| 288 | 54% | 53% |
| 384 | 54% | 24% |
| 480 | 53% | 0% |
| 576 | 54% | 0% |

### A light divided against itself (push 900, 576 total help, 60 seeds)

| Light against itself | Peak dark ground | VIII forced back by lost ground |
|---|---|---|
| 0% | 0% | 0/60 |
| 5% | 3% | 3/60 |
| 10% | 15% | 16/60 |
| 20% | 49% | 54/60 |
| 50% | 57% | 60/60 |

By 20%, almost all of the gain from sending help by need is gone.

## Dark's nature (40 seeds, 600 ticks at most)

### Light switched off

| Dark | Light won | VIII forced back by lost ground | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 0/40 | 0/40 | 95% | 86% | never |
| no blinders | 0/40 | 0/40 | 92% | 79% | never |
| strategic: learns where to strike | 0/40 | 0/40 | 52% | 40% | never |
| canon, without turbulence | 0/40 | 40/40 | 100% | 100% | never |
| mirror of light | 0/40 | 40/40 | 100% | 100% | never |

### Light as in canon, dark push 600

| Dark | Light won | VIII forced back by lost ground | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 40/40 | 9/40 | 37% | 0% | 71 |
| no blinders | 40/40 | 0/40 | 3% | 0% | 25 |
| strategic: learns where to strike | 40/40 | 0/40 | 0% | 0% | 28 |
| canon, without turbulence | 40/40 | 40/40 | 53% | 0% | 40 |
| mirror of light | 40/40 | 40/40 | 52% | 0% | 41 |

### Light as in canon, dark push 900

| Dark | Light won | VIII forced back by lost ground | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 40/40 | 39/40 | 53% | 0% | 31 |
| no blinders | 40/40 | 33/40 | 47% | 0% | 35 |
| strategic: learns where to strike | 40/40 | 0/40 | 0% | 0% | 22 |
| canon, without turbulence | 40/40 | 40/40 | 57% | 0% | 32 |
| mirror of light | 40/40 | 40/40 | 56% | 0% | 33 |

### Light limited to 200 per kingdom per tick

| Dark | Light won | VIII forced back by lost ground | Peak dark ground | Dark ground at the end | Median tick light finished |
|---|---|---|---|---|---|
| canon: blinded | 30/40 | 12/40 | 41% | 0% | 54 |
| no blinders | 40/40 | 0/40 | 7% | 0% | 30 |
| strategic: learns where to strike | 40/40 | 0/40 | 0% | 0% | 28 |
| canon, without turbulence | 40/40 | 40/40 | 54% | 0% | 38 |
| mirror of light | 40/40 | 40/40 | 53% | 0% | 39 |

"Mirror of light" and "strategic" are controls, not canon.

- **Dark cannot complete its hold alone.** With light off it peaks at 95% and ends near 86%.
  Without turbulence it holds 100%.
- **Blinders no longer cost dark the war.** An earlier audit found that strategic dark outlasted
  blinded dark at push 900. Against light's full order that is reversed: strategic dark is stopped at
  once, and the blind rush takes half the map. Blinders still waste more force (35% against 25%
  with light off).

## VIII always returns, and IX never comes alone

VIII returns when dark has taken enough ground, when dark has been contained for 3 ticks, or when
its memory fills. IX comes only with it. In 7 settings of 100 seeds each, VIII returned in every
run. Before this rule, it returned in 18 of 100 at the default.

This is a guarantee by rule (`countdown_ends`), so win rates and the `Finished` column no longer say
anything about the other axioms. The next section tests those without the guarantee.

## Do the axioms matter?

`experiments/axioms.py` switches off the guaranteed ending, then removes axioms one at a time
(40 seeds) and in 900 random combinations. "Cleared" means dark was wiped out within 400 ticks.

```
600 ALL KEPT                                   cleared 40/40 peak  38% avg dark ground   1.5%
600 without light's memory                     cleared  0/40 peak  89% avg dark ground  74.0%
600 without dark cancels itself                cleared 40/40 peak  96% avg dark ground   4.9%
600 without turbulence                         cleared 40/40 peak  61% avg dark ground   2.4%
600 without dark's memory is its own kind      cleared 15/40 peak  42% avg dark ground   1.6%
600 without crisis help by need                cleared 23/40 peak  37% avg dark ground   2.0%
600 without sacrifice                          cleared 40/40 peak  44% avg dark ground   1.9%
600 without light never contradicts itself     cleared 40/40 peak  54% avg dark ground   1.9%
600 without VIII resists and returns           cleared 40/40 peak  50% avg dark ground   2.2%
600 without dark's blinders                    cleared 40/40 peak  11% avg dark ground   0.5%
600 NONE KEPT                                  cleared  0/40 peak 100% avg dark ground  96.4%
900 ALL KEPT                                   cleared 40/40 peak  61% avg dark ground   2.2%
900 without light's memory                     cleared  0/40 peak  90% avg dark ground  77.1%
900 without dark cancels itself                cleared 40/40 peak 100% avg dark ground   7.0%
900 without turbulence                         cleared 40/40 peak 100% avg dark ground   5.2%
900 without dark's memory is its own kind      cleared 40/40 peak  61% avg dark ground   2.3%
900 without crisis help by need                cleared 40/40 peak  61% avg dark ground   2.4%
900 without sacrifice                          cleared 40/40 peak  66% avg dark ground   2.8%
900 without light never contradicts itself     cleared 40/40 peak  74% avg dark ground   3.5%
900 without VIII resists and returns           cleared  0/40 peak  79% avg dark ground   3.8%
900 without dark's blinders                    cleared 37/40 peak  54% avg dark ground   1.6%
900 NONE KEPT                                  cleared  0/40 peak 100% avg dark ground  97.2%
random subsets, by number of axioms kept
0-1 kept n=18 cleared 0% avg dark ground 97%
2-3 kept n=193 cleared 26% avg dark ground 68%
4-5 kept n=458 cleared 38% avg dark ground 50%
6-7 kept n=215 cleared 57% avg dark ground 28%
8-9 kept n=16 cleared 62% avg dark ground 21%
effect of keeping each, averaged over random company
light's memory                     cleared 81% vs 0%  dark ground 6% vs 90%
dark cancels itself                cleared 31% vs 48%  dark ground 47% vs 51%
turbulence                         cleared 33% vs 47%  dark ground 48% vs 50%
dark's memory is its own kind      cleared 43% vs 36%  dark ground 49% vs 49%
crisis help by need                cleared 44% vs 35%  dark ground 47% vs 51%
sacrifice                          cleared 41% vs 38%  dark ground 48% vs 50%
light never contradicts itself     cleared 37% vs 42%  dark ground 48% vs 49%
VIII resists and returns           cleared 43% vs 36%  dark ground 49% vs 49%
dark's blinders                    cleared 41% vs 38%  dark ground 52% vs 46%
memory kept, 0-2 others kept: n=61 avg dark ground 7.9%
memory kept, 3-5 others kept: n=316 avg dark ground 5.9%
memory kept, 6-8 others kept: n=62 avg dark ground 3.6%
memory removed, 0-2 others kept: n=60 avg dark ground 96.9%
memory removed, 3-5 others kept: n=331 avg dark ground 90.7%
memory removed, 6-8 others kept: n=70 avg dark ground 80.2%
at yield:
300 tick 62.0 ground lost 0.0 runs with no kingdom lost 40 dark volume % 0.0
600 tick 12.65 ground lost 0.15625 runs with no kingdom lost 36 dark volume % 2.6
900 tick 7.075 ground lost 2.65625 runs with no kingdom lost 1 dark volume % 5.8
```

- **Light's memory is essential.** No run without it was cleared.
- **The rest add up.** Even with memory removed, keeping more of the other axioms cut dark's average
  ground from 97% to 80%. With memory kept, it fell from 8% to 4%.
- Singly, most effects are small, and dark's blinders help dark take ground.
- This shows the axioms work together in this model. Several were written to weaken dark, so some
  effect is expected. It is not evidence that they are true of the world.

## Open problem: VIII yields before the battle

At the default, VIII yields at about tick 13, when no kingdom has been lost in 36 of 40 runs. At push
300 it yields at tick 62 with no dark left on the map at all. Its reserve drains at a steady rate
from the source, wherever the fighting is. So its sacrifice answers no crisis, and its return often
comes when nothing needs saving. Also, since blinders were added, dark no longer aims at VIII, though
the canon says V and VI attack it from the beginning.

## What this does not show

- Once IX arrives, the end is certain by canon rule. That part is not evidence for itself.
- With its memory and the ending both removed, light fails. A test checks this.
- Turbulence, sacrifice and finality are rules chosen from the canon. These results show what
  follows from them, not that they are true of the world.

Saved runs in `docs/runs/`: `no_light`, `default`, and three at push 900 with 576 total help:
`even_help`, `by_need` and `divided_light`. The last one fails its audit on purpose.
