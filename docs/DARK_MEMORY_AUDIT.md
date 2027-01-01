# Audit: dark's memory and the asymmetry axiom

20 seeds per row, 1,000 ticks at most. Receipts passed the arithmetic audit in every run.
Repeat with `python3 -m lucent2 duel`.

## Finding

**With no light at all, canon dark still cannot complete its hold on the map.** It spreads to
about 92% of kingdoms, then its own chaos keeps tearing ground loose. Without turbulence it
takes 100% and keeps it. So dark's limit comes from its own nature, not from light's strength.

Turbulence also destroys dark's memory. Dark kept about 11 ticks of learning per kingdom, against
about 990 without turbulence. Both learned at the same rate. Only one could keep it.

## Results

### Light switched off

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Ticks of memory kept per dark kingdom |
|---|---|---|---|---|---|
| canon | 0/20 | 0/20 | 92% | 78% | 11 |
| canon, without turbulence | 0/20 | 20/20 | 100% | 100% | 989 |
| mirror of light | 0/20 | 20/20 | 100% | 100% | 991 |

### Light as in canon

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Ticks of memory kept per dark kingdom |
|---|---|---|---|---|---|
| canon | 20/20 | 0/20 | 15% | 0% | 0 |
| canon, without turbulence | 20/20 | 7/20 | 40% | 0% | 0 |
| mirror of light | 20/20 | 18/20 | 51% | 0% | 0 |

### Light limited to 200 per kingdom per tick

| Dark | Light won | VIII returned | Peak dark ground | Dark ground at the end | Ticks of memory kept per dark kingdom |
|---|---|---|---|---|---|
| canon | 20/20 | 0/20 | 15% | 0% | 0 |
| canon, without turbulence | 7/20 | 7/20 | 40% | 2% | 2 |
| mirror of light | 20/20 | 20/20 | 52% | 0% | 0 |

"Mirror of light" is a control, not canon. Its memory is shared and permanent, its pushes are
coordinated, and it has no turbulence. It wakes VIII by taking more ground, which is why light
still beats it when limited.

## The rules behind it

| | Light | Dark |
|---|---|---|
| Memory | Shared by all, permanent | Local to ground it holds; lost when the ground is lost |
| Force | Adds up | Carries random signs, so much of it cancels |
| Force that cancels | None | Turns inward and tears at dark's own hold (turbulence) |
| After IX arrives | Sweeps, with no chance involved | Bound: makes no move |

Turbulence is exactly the force that cancelled, so it adds no new tuned number.

## Corrections to the first version

The first audit blamed the canon for a siege at dark's source. That was wrong. The errors were in
the code, and its conclusions are withdrawn:

1. Judgment had no effect. Now it is what allows IX to come.
2. IX waited for dark's effects to vanish. Now IX binds V and VI, and the effects are swept away.
3. VIII returned alone. Now VIII and IX come together. If dark holds no kingdom after judgment,
   IX comes without waiting for VIII.
4. Dark's memory was a copy of light's. Now it is its own kind.

## What this does not show

- **Light's win is now partly canon by design.** Once IX arrives, dark is bound and the end is
  certain. What can still fail is IX arriving.
- **It can fail.** In 150 random runs with light limited and turbulence on, 3 had not finished by
  tick 4,000. In all 3, VIII was set to return only above 94% dark ground, so IX never came.
- At the default push of 600, canon dark peaks near 15% and VIII does not need to return. At 900
  it returned in 20 of 20 runs.
- These are results about the model, not about the world.

Saved runs in `docs/runs/`: `no_light_turbulence`, `no_light_calm` and `canon` (push 900).
