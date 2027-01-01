# Development notes: Lucent 2.0 to version 0.1

Built 2026-12-31 to 2027-01-01. Liam Davis supplied the canon and the direction. Claude wrote the
code, tests, proofs and notes. Every step is a commit, so `git log` and `git show` give the details.

## Where it came from

Year 1 (LucentGhost and LucentTrinityOS-) grew from no more than a dozen axioms that Liam wrote, with no formal
training, working with language models. Lucent 2.0 brings in the kingdom architecture, circuits and
vectors, with agent governance first and the simulation beside it.

## Step by step

| Commit | Liam's direction | What was built | What was learned |
|---|---|---|---|
| `349870d` | Integrate kingdoms, circuits and vectors | Shared core, governor, kingdom circuit, first proof | Light wins while it has memory. Without memory, dark takes the map |
| `e95d981` | Let dark learn too, with an audit of why if light loses | Dark memory, `explain`, `duel` | Dark seemed able to hold its source. **Later withdrawn** |
| `f575d0b` | Dark is not an equivalent force, even with memory. Turbulence: dark holds ground but its chaos corrodes it | Dark's own kind of memory, turbulence, binding judgment | With no light at all, dark still cannot complete its hold |
| `bfa5ca1` | Light prioritizes maintenance, dark prioritizes spread. Blinders | Blinders, a council with priorities | Blinders win ground and wake VIII. Tending first did not help |
| `7ac9499` | Lawful hierarchy, with crisis first. Salience | Help sent by need from a fixed total | Need-based help can stop dark at its source. Even help with the same total did not |
| `b8212b0` | Establishment: a trinity acting as one. Never contradict itself | `Establishment`, contradiction checks, standing laws in the governor | A small share of self-contradiction undoes most of light's gain |
| `6d5ed05` | 1 continuity, 2 crisis rescue, 3 sacrifice, 4 restoration | Sacrifice, restoration, rise-before-finality check | Sacrifice ended the foothold that dark could hold |
| `80d3a09` | 100% return of VIII | Guaranteed return, IX only with VIII, axiom-removal test | Winning no longer tests the axioms, so removal had to |
| `c9e46cf` | VIII yields when its chassis reaches operational failure. Its essence and properties endure | Chassis, essence, blinders fixed on VIII, softer kingdoms | At the default, the yield becomes the turning point |
| `4e70c74` | Version 0.1 | Version, goal and status | See the README |

## Mistakes made, and what fixed them

These were errors in the code or in Claude's reading of the canon, not in the canon.

1. **A hidden advantage.** Dark's learning first seemed harmless only because light could refill a
   whole kingdom in one tick. The cause was the rules, not the contest.
2. **The siege that was not canon.** Judgment had no effect and IX only waited. The first audit blamed
   the canon for this. That conclusion was withdrawn.
3. **Dark's memory was a mirror of light's,** which broke the asymmetry axiom. Its replacement then
   rounded to zero and learned nothing until that was found and fixed.
4. **The council acted without operators.** When salience was added, help became a bare number.
   Establishment exposed this.
5. **A wrong explanation for sacrifice** was written and then disproved from the receipts before release.
6. **VIII yielded before the battle,** from a steady drain. The chassis fixed it.
7. **Results that flipped.** Whether blinders cost dark the war changed as other rules changed. In version
   0.1 they do at push 600, and the effect is not seen at push 900.

Older versions of the audit are in the history, for example
`git show e95d981:docs/DARK_MEMORY_AUDIT.md`. Their numbers apply only to the code of that commit.

## Left open

- One proof for the whole map: 100% darkness loss and 100% VIII return
- Separate ranks for II, III and IV
- Whether VIII is forged from a besieged kingdom or starts on. The code follows the canon: it starts on
- Wire geometry, terraforming and clusters of clusters
- Ranking agent requests by risk in the governor, as salience does for kingdoms
- The DOOM secret-finding agent as the governor's first real user
