# Canon map

If this code and the I-IX canon disagree, the canon wins and the code is wrong.

## Implemented

| Canon or design layer | In code |
|---|---|
| Nature never changes, state can | `CANON` is frozen; on/off lives in `World.on` |
| A vector's character is locked to its operator | `Vector.side` is read from the operator |
| Asymmetry: light compounds, dark cancels | `combine`: light adds, dark carries random signs |
| Two-door gate, four states | `Gate` |
| RC-A1, every transition requires a receipt | `Ledger`, and `audit` rebuilds a run from it |
| 7VEL-GOV-A2, judgment is not approval | Separate receipts for each; both doors needed to act |
| LTO-SPINE-06, verdict follows stabilization | IX waits for `settle` clear ticks; the governor refuses changed arguments |
| Shoebox of light and dark gas | `Kingdom`; volume is conserved, and gases never convert |
| Dark side random, light side deterministic | Only `_dark_phase` draws random numbers |
| Unlawful leaps, remembered | `leap_percent` feeds `memory`; in the governor, strikes |
| Memory and momentum | Light's answer grows with `memory` |
| Righteousness: bell curve, 80/20, never lost | Lognormal, sigma 1.6832; dark is capped at 999 of 1000 |
| VIII's chassis fails from damage; its essence and properties endure | `_strike_eight`, `_eight`, `reached_from_seat` |
| V and VI attack VIII from the beginning | V strikes the chassis; blinders lock VI onto VIII |
| Kingdoms are softer ground than the core | `softness`; the chassis does not share it |
| VIII's yield brings judgment; VIII always returns, and IX only with it | `_eight`, `_nine` |
| IX binds dark, the effects are swept away, then V and VI go; never VIII | `_nine`, `eliminate` |
| Dark's memory is a different kind from light's | `Kingdom.lessons`: local, and lost with the ground |
| Establishment: source, operators and vectors, three and one; never contradicts itself | `Establishment.speak`, `_light_contradictions`; in the governor, `forbid` |
| Salience 2 and 4: crisis rescue, restoration | `ORDERS` and `_council` |
| Salience 3: a kingdom may fall to preserve another | `_sacrifice` |
| Dark spreads first, with blinders | `blinders` in `_dark_phase` |
| Turbulence: dark holds ground but its chaos corrodes it | Cancelled force in `_dark_phase` tears at dark's hold |
| Gas, liquid, solid | Ground that stays fully light resists corrosion better |
| Holography | `World.tile` |
| Illusion: dark claims more than it takes | `claimed` and `true` in each dark receipt |

## Provisional choices, for Liam to confirm or change

1. **V and VI act while "off".** Off is read as disordered, not inactive.
2. **VIII starts on.** The later idea that VIII is forged from a besieged kingdom conflicts with
   the canon, so the canon wins. VIII's kingdom draws dark's fire instead.
3. **VIII always returns:** at 50% dark ground, or once dark is contained for 3 ticks, or after 1,000
   lessons of memory. IX comes only with it.
4. **II, III and IV share one job:** sending help with I. The canon does not separate their roles.
5. **The council for IX** is I-IV and VII, and all five must approve.
6. **Obstruction** is cleared from the edge inward. Clearing it first is not a separate priority.
7. **How sacrifice works:** the giver takes only the darkness above half, the healthiest neighbour
   gives first, one-for-one trades are allowed, and VIII's seat is exempt.
8. **II, III and IV have no separate rank yet,** so the hierarchy orders duties, not operators.
9. All numeric dials are tuned by hand and carry no meaning of their own.

## Not in this version

- **Relativity (E != mc^2):** left out. E = mc^2 is well confirmed by experiment, and nothing in
  the model needs it changed. The idea it carries, that dark is not light's mirror image,
  is already here as the asymmetry axiom.
- Curved and straight wire geometry, terraforming, and clusters of clusters
- The DOOM secret-finding agent, which would be a good first real user of the governor
