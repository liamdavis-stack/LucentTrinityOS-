"""The kingdom circuit: a grid of kingdoms joined by two-door gates.

Each kingdom is a shoebox of VOLUME units, split between light and dark gas.
Dark moves first in each tick, at random. Light answers, deterministically.
Nothing here checks for or forces a winner. See docs/CANON_MAP.md.
"""
import math
import random
from dataclasses import asdict, dataclass

from .canon import CANON, COUNCIL, CanonError, Establishment, Vector, combine
from .gate import V7, Gate
from .ledger import Ledger

VOLUME = 1000
MAX_DARK = VOLUME - 1  # righteousness is never totally lost
# Lognormal: a bell curve on a log scale. At this width, 20% of people hold 80%.
RIGHTEOUSNESS_SIGMA = 1.6832
# Solid ground resists corrosion better than liquid, and liquid better than gas.
MATTER = (("solid", 12, 60), ("liquid", 4, 80), ("gas", 0, 100))


# Light's salience: 1 continuity (Establishment), 2 crisis rescue, 3 sacrifice, 4 restoration.
# The council carries out 2 and 4 in this order, and tends what is left. The last is canon.
ORDERS = (
    ("tend", "retake"),
    ("retake", "tend"),
    ("crisis", "tend", "retake"),
    ("crisis", "threat", "tend", "retake"),
    ("crisis", "restore", "tend"),
)


@dataclass(frozen=True)
class Dials:
    width: int = 8
    height: int = 8
    seed: int = 7
    spread: int = 600          # strength of one full-dark kingdom's push
    softness: int = 150        # kingdoms are softer than the core: percent of a push they feel
    leap_percent: int = 10     # chance per dark kingdom of an unlawful leap
    restoration: int = 6       # light's base answer per kingdom per tick
    memory_gain: int = 1       # what light learns per tick of dark action
    help_strength: int = 12    # help from I-IV and from each light neighbour
    chassis: int = 4000        # damage VIII's body can take before operational failure
    return_percent: int = 50   # dark ground at which VIII returns
    settle: int = 3            # clear ticks required before the final verdict
    population: int = 100
    dark_memory: int = 100     # dark's learning rate; 100 is the same rate as light's default
    turbulence: int = 100      # percent of dark's cancelled force that turns on dark itself
    blinders: int = 100        # percent of dark pushes that see only the nearest fresh ground
    council_reach: int = 4     # size of the council's total help, in kingdoms' worth
    sacrifice: int = 1         # 1: a light kingdom may fall for another; 2: only to save two or more
    # Controls. Each one removes part of the canon, to show what that part does.
    mirror_memory: int = 0     # 1: dark's memory is shared and permanent, like light's
    dark_unity: int = 0        # percent of dark pushes that land in phase (coordination)
    dark_aim: int = 0          # percent of pushes sent where pushing has worked best
    council_order: int = 4     # which duties come first; see ORDERS
    even_help: int = 0         # 1: the same help to each kingdom, instead of by need
    lawless_help: int = 0      # 1: the council ignores closed gates to reach a crisis
    light_discord: int = 0     # percent of light's vectors that work against the rest
    no_finality: int = 0       # 1: judgment does not bind and IX only waits
    light_limit: int = 0       # most light can restore per kingdom per tick (0 = no limit)

    def __post_init__(self):
        low = min(self.width, self.height, self.spread, self.softness, self.chassis, self.settle, self.population)
        if low < 1 or min(self.restoration, self.memory_gain, self.help_strength) < 0:
            raise ValueError("dial out of range")
        if min(self.dark_memory, self.light_limit, self.mirror_memory, self.no_finality,
               self.turbulence,
               self.council_reach, self.council_order, self.sacrifice, self.even_help, self.lawless_help) < 0:
            raise ValueError("dial out of range")
        if self.council_order >= len(ORDERS):
            raise ValueError("council_order out of range")
        if any(not 0 <= p <= 100 for p in (self.leap_percent, self.return_percent,
                                           self.dark_aim, self.dark_unity,
                                           self.blinders, self.light_discord)):
            raise ValueError("percent dials must be 0-100")

    @property
    def in_canon(self):
        """Light has unlimited memory and no control is switched on."""
        return self.memory_gain >= 1 and not (self.mirror_memory or self.dark_unity or self.dark_aim
                                             or self.no_finality or self.light_limit
                                             or self.lawless_help or self.light_discord)

    @property
    def tick_bound(self):
        """By this tick VIII has returned and light has won. None means no guarantee.

        VIII's chassis takes at least 1 damage per tick, so it fails within chassis
        ticks. Its memory then fills within VOLUME ticks, so it returns. IX comes with
        it and binds dark, and light clears at least 1 unit per kingdom per tick.
        Unlimited light is faster: it can soon refill a whole kingdom in one tick.
        See countdown_ends, outgrown_then_eliminated and full_answer_wins in
        proofs/Elimination.v.
        """
        if not self.memory_gain or self.no_finality or self.light_discord:
            return None
        certain = self.chassis + VOLUME + MAX_DARK + 2 * self.settle + 3
        if self.light_limit:
            return certain
        return min(certain, max(math.ceil(MAX_DARK / self.memory_gain), self.chassis) + 2 * self.settle + 3)


@dataclass
class Kingdom:
    dark: int = 0
    calm: int = 0          # ticks in a row fully light
    righteousness: float = 1.0
    gave: bool = False     # fell for another, and has not yet risen
    lessons: int = 0       # dark's memory, in 1/1000 ticks: lives only in ground dark holds

    @property
    def light(self):
        return VOLUME - self.dark

    @property
    def is_dark(self):
        return self.dark * 2 > VOLUME

    @property
    def matter(self):
        return next(m for m in MATTER if self.calm >= m[1])


class World:
    def __init__(self, dials=Dials()):
        self.d = dials
        self.rng = random.Random(dials.seed)
        self.discord = random.Random(dials.seed + 1)  # separate, so dark's moves stay comparable
        self.light = Establishment()
        self.ledger = Ledger()
        self.on = {name: n.starts_on for name, n in CANON.items()}
        self.eliminated = set()
        self.tick_no = self.memory = self.clear_ticks = self.contained_ticks = 0
        self.integrity = dials.chassis
        self.why_returned, self.memory_at_yield = None, 0
        self.watershed = self.returned = self.arrived = self.finished = None
        self.history = []
        self.fallen = self.risen = 0
        self.worked = {}  # dark's memory of what each target yielded
        self.cells = [(x, y) for y in range(dials.height) for x in range(dials.width)]
        self.roads = {
            (x, y): [c for c in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
                     if 0 <= c[0] < dials.width and 0 <= c[1] < dials.height]
            for x, y in self.cells}
        self.seat = (dials.width // 2, dials.height // 2)  # VIII's kingdom, nearest the source
        edge = [c for c in self.cells
                if c != self.seat and (c[0] in (0, dials.width - 1) or c[1] in (0, dials.height - 1))]
        self.origin = self.rng.choice(edge or self.cells)
        self.k = {c: Kingdom() for c in self.cells}
        self._populate()
        self.ledger.write("genesis", dials=asdict(dials), origin=self.origin, seat=self.seat)

    def _populate(self):
        totals = {c: sum(self.rng.lognormvariate(0, RIGHTEOUSNESS_SIGMA) for _ in range(self.d.population))
                  for c in self.cells}
        mean = sum(totals.values()) / len(totals)
        for c, total in totals.items():
            self.k[c].righteousness = total / mean

    # --- reading the world ---------------------------------------------------
    @property
    def dark_percent(self):
        return 100 * sum(k.dark for k in self.k.values()) / (VOLUME * len(self.cells))

    @property
    def dark_ground(self):
        return 100 * sum(k.is_dark for k in self.k.values()) / len(self.cells)

    def gate(self, a, b):
        """A kingdom keeps its own door open to the light while light holds it."""
        return Gate.of(not self.k[a].is_dark, not self.k[b].is_dark)

    def calls_for_help(self, c):
        """More righteous kingdoms call sooner. Every badly hurt kingdom calls."""
        k = self.k[c]
        return k.dark >= max(50, 300 - int(100 * min(k.righteousness, 2)))

    def reached_from_seat(self):
        """Kingdoms that I-IV can reach over open gates.

        They start from VIII's kingdom even if it has fallen: the chassis can fail,
        but VIII's essence stays light and keeps its own gate open.
        """
        seen, queue = {self.seat}, [self.seat]
        for c in queue:
            for n in self.roads[c]:
                if n not in seen and not self.k[n].is_dark:
                    seen.add(n)
                    queue.append(n)
        return seen

    def tile(self, c):
        """Holography: any single tile also carries the state of the whole."""
        k = self.k[c]
        return {"kingdom": c, "light": k.light, "dark": k.dark, "matter": k.matter[0],
                "whole": {"tick": self.tick_no, "dark_percent": round(self.dark_percent, 2),
                          "operators_on": [n for n, v in self.on.items() if v],
                          "ledger_head": self.ledger.head}}

    # --- one tick --------------------------------------------------------------
    def tick(self):
        if self.finished is not None:
            return
        self.tick_no += 1
        # Once IX has come, dark is bound: it makes no further move.
        pushed = ({}, {}) if self.arrived else self._dark_phase()
        self._light_phase(*pushed)
        self._eight()
        self._nine()
        self.history.append({"tick": self.tick_no, "dark": self.dark_percent, "ground": self.dark_ground})

    def _push(self, c):
        """Dark's full-strength push from a kingdom, including what it learned there."""
        lessons = 1000 * self.tick_no if self.d.mirror_memory else self.k[c].lessons
        return self.d.spread + self.d.dark_memory * lessons // 100_000

    def _strike_eight(self, hit):
        """V and VI attack VIII from the beginning. Returns the damage to its chassis.

        VI's pushes reach it only by taking the road to its kingdom. V strikes from
        its source, operator to operator, weaker with distance but never nothing.
        """
        distance = abs(self.origin[0] - self.seat[0]) + abs(self.origin[1] - self.seat[1])
        # The chassis belongs to the core, so it does not share the kingdoms' softness.
        damage = max(1, self._push(self.origin) // max(1, distance)) + hit * 100 // self.d.softness
        self.integrity = max(0, self.integrity - damage)
        return damage

    def _dark_phase(self):
        """V and VI push. Returns each kingdom's true corrosion and its turbulence."""
        rng, d, pushes, leaps = self.rng, self.d, {}, 0
        # The source: V emits at its origin until V itself is eliminated.
        pushes[self.origin] = [Vector("V", self.origin, self.origin, self._push(self.origin))]
        for c in self.cells:
            strength = self._push(c) * self.k[c].dark // VOLUME
            if not strength:
                continue
            if rng.randrange(100) < d.leap_percent:
                target = rng.choice(self.cells)       # unlawful: ignores the roads
                leaps += target != c and target not in self.roads[c]
            else:
                options = [c] + self.roads[c]
                # Dark attacks VIII from the beginning, so it favours the seat.
                near = min(options, key=lambda o: abs(o[0] - self.seat[0]) + abs(o[1] - self.seat[1]))
                if d.blinders and rng.randrange(100) < d.blinders and self.roads[c]:
                    # Blinders: only the freshest ground next door exists. Dark does not
                    # tend what it holds, see where its others push, or plan ahead.
                    # While VIII stands, it is all dark can see: only roads toward it count.
                    options = self.roads[c]
                    if self.watershed is None and c != self.seat:
                        def away(o):
                            return abs(o[0] - self.seat[0]) + abs(o[1] - self.seat[1])
                        options = [o for o in options if away(o) < away(c)]
                    freshest = min(self.k[o].dark for o in options)
                    target = rng.choice([o for o in options if self.k[o].dark == freshest])
                elif d.dark_aim and rng.randrange(100) < d.dark_aim:
                    target = max(options, key=lambda o: self.worked.get(o, 0))
                else:
                    target = rng.choice(options + [near])
            phase = 1 if d.dark_unity and rng.randrange(100) < d.dark_unity else rng.choice((1, -1))
            pushes.setdefault(target, []).append(Vector("VI", c, target, strength, phase))
        corrosion, chaos, claimed = {}, {}, 0
        for c, vectors in pushes.items():
            gross, net = sum(v.magnitude for v in vectors), combine(vectors)
            claimed += gross
            # Turbulence: pushes that cancel do not vanish. They tear at dark's own hold.
            chaos[c] = (gross - net) * d.turbulence // 100
            net = net * d.softness * self.k[c].matter[2] // 10_000
            if self.on["VIII"]:
                net -= net // 2
            corrosion[c] = net
        struck = self._strike_eight(corrosion.get(self.seat, 0)) if self.watershed is None else 0
        # Light remembers: one lesson per tick of dark action, plus one per leap.
        self.memory += 1 + leaps
        self.ledger.write("dark", tick=self.tick_no, claimed=claimed, true=sum(corrosion.values()),
                          turbulence=sum(chaos.values()), struck=struck, chassis=self.integrity,
                          leaps=leaps, memory=self.memory, dark_lessons=sum(k.lessons for k in self.k.values()) // 1000)
        return corrosion, chaos

    def _council(self, reached, outlook):
        """Salience: I-IV see what each kingdom is about to become, and answer in order.

        crisis  a light kingdom that will fall this tick: give what keeps it standing
        threat  a dark kingdom beside one in crisis
        tend    any other damaged light kingdom
        retake  any other dark kingdom

        Help travels over open gates and one kingdom past them. The total is fixed,
        so more for one kingdom means less for the rest.
        """
        d, line = self.d, VOLUME // 2
        reachable = [c for c in self.cells if outlook[c]
                     and (c in reached or any(n in reached for n in self.roads[c]))]
        held = [c for c in reachable if not self.k[c].is_dark]
        lost = [c for c in reachable if self.k[c].is_dark]
        crisis = [c for c in held if outlook[c] > line]
        beside = {n for c in crisis for n in self.roads[c]}
        by_need = {
            # Nearest to being saved first, so that help saves as many as it can.
            "crisis": [(c, outlook[c] - line) for c in sorted(crisis, key=lambda c: (outlook[c], c))],
            "threat": [(c, outlook[c]) for c in sorted(lost, key=lambda c: (outlook[c], c)) if c in beside],
            "tend": [(c, outlook[c]) for c in
                     sorted(held, key=lambda c: (not self.calls_for_help(c), -outlook[c], c))],
            # Any fallen kingdom is rebuilt, those who fell for another first.
            "restore": [(c, outlook[c]) for c in
                        sorted(lost, key=lambda c: (not self.k[c].gave, outlook[c], c))],
            "retake": [(c, outlook[c]) for c in sorted(lost, key=lambda c: (outlook[c], c))],
        }
        each = 4 * d.help_strength  # one vector from each of I-IV
        budget, sent = each * d.council_reach, {}
        for duty in ORDERS[d.council_order]:
            for c, need in by_need[duty]:
                give = min(budget, each if d.even_help else need - sent.get(c, 0))
                if give <= 0 or (d.even_help and c in sent):
                    continue
                sent[c] = sent.get(c, 0) + give
                budget -= give
        return sent

    def _sacrifice(self, after):
        """A light kingdom takes a falling neighbour's darkness on itself.

        Dark is moved, never made. Only what keeps the neighbour standing is taken,
        and one kingdom may bear this for several. The seat never falls this way,
        because without it the council could reach no one.
        """
        line, borne, givers = VOLUME // 2, {}, set()
        now = dict(after)
        falling = sorted((c for c in self.cells if not self.k[c].is_dark and after[c] > line),
                         key=lambda c: (after[c], c))
        need = {c: after[c] - line for c in falling}
        for c in falling:
            if c in givers:
                continue
            able = [n for n in self.roads[c] if n != self.seat and not self.k[n].is_dark
                    and (n in givers or now[n] <= line) and n not in need
                    and now[n] + need[c] <= MAX_DARK]
            if self.d.sacrifice == 2:  # never one for one
                able = [n for n in able if n in givers or now[n] + need[c] <= line
                        or sum(o in need and now[o] > line for o in self.roads[n]) >= 2]
            if not able:
                continue
            giver = min(able, key=lambda n: (n not in givers, now[n], n))
            now[c] -= need[c]
            now[giver] += need[c]
            borne[c] = borne.get(c, 0) - need[c]
            borne[giver] = borne.get(giver, 0) + need[c]
            fell = now[giver] > line
            if fell:
                givers.add(giver)
                self.k[giver].gave = True
            self.ledger.write("sacrifice", tick=self.tick_no, giver=giver, saved=c, borne=need[c], fell=fell)
        return borne

    def _light_phase(self, corrosion, chaos):
        d, before = self.d, {c: k.dark for c, k in self.k.items()}
        own, limit = {}, d.light_limit
        for c in self.cells:
            own[c] = [Vector("VII", c, c, d.restoration + d.memory_gain * self.memory)]
            if self.calls_for_help(c):
                own[c] += [Vector("IV", n, c, d.help_strength) for n in self.roads[c] if not self.k[n].is_dark]
        outlook = {}
        for c in self.cells:
            facing = max(0, min(MAX_DARK, before[c] + corrosion.get(c, 0)) - chaos.get(c, 0))
            outlook[c] = max(0, facing - sum(self.light.speak(own[c], self.on, limit).values()))
        reached = set(self.cells) if d.lawless_help else self.reached_from_seat()
        sent = self._council(reached, outlook)
        answers, gifts, by_operator, council, discord = {}, {}, {}, [], 0
        for c in self.cells:
            # I-IV act as one: each carries an equal share, and I carries the remainder.
            share, rest = divmod(sent.get(c, 0), 4)
            help_ = [Vector(op, self.seat, c, share + (rest if op == "I" else 0))
                     for op in ("I", "II", "III", "IV")] if c in sent else []
            vectors = own[c] + help_
            if d.light_discord:  # control: a light that contradicts itself
                against = [self.discord.randrange(100) < d.light_discord for _ in vectors]
                lost = sum(v.magnitude for v, a in zip(vectors, against) if a)
                vectors = [v for v, a in zip(vectors, against) if not a]
                discord += lost
                net = max(0, sum(v.magnitude for v in vectors) - lost)
                given = self.light.speak(vectors, self.on, min(net, limit) if limit else net) if net else {}
            else:
                given = self.light.speak(vectors, self.on, limit)
            answers[c] = sum(given.values())
            if c in sent:
                council.append([list(c), sent[c]])
            gifts[c] = given
        after = {}
        for c in self.cells:
            after[c] = max(0, min(MAX_DARK, before[c] + corrosion.get(c, 0)) - chaos.get(c, 0) - answers[c])
        borne = self._sacrifice(after) if d.sacrifice else {}
        changes = []
        for c in self.cells:
            k, hit, torn = self.k[c], corrosion.get(c, 0), chaos.get(c, 0)
            was_dark = k.is_dark
            k.dark = after[c] + borne.get(c, 0)
            # Dark keeps a lesson only in the share of its ground that it keeps.
            peak = min(MAX_DARK, before[c] + hit)
            k.lessons = (k.lessons + 1000) * min(k.dark, peak) // peak if peak else 0
            k.calm = k.calm + 1 if k.dark == 0 else 0
            if d.dark_aim and hit:  # recent results count most
                self.worked[c] = (self.worked.get(c, 0) + k.dark - before[c]) / 2
            if k.is_dark and not was_dark:
                self.fallen += 1
            elif was_dark and not k.is_dark:
                self.risen, k.gave = self.risen + 1, False
            if hit or before[c] or c in borne:
                for op, amount in gifts[c].items():
                    by_operator[op] = by_operator.get(op, 0) + amount
                changes.append([list(c), before[c], hit, torn, answers[c], borne.get(c, 0), k.dark])
        self.ledger.write("light", tick=self.tick_no, changes=changes, by_operator=by_operator,
                          council=council, discord=discord)

    def _eight(self):
        """VIII yields once, and always returns. Its return is an assurance.

        ground     dark has taken enough of the map
        contained  dark holds no kingdom, so the work is ready to finish
        memory     neither happened, and VIII's memory has filled
        """
        if self.watershed is None:
            if self.integrity <= 0:
                self.on["VIII"], self.watershed = False, self.tick_no
                self.memory_at_yield = self.memory
                self.ledger.write("eight_yields", tick=self.tick_no, cause="operational failure of the chassis",
                                  essence=CANON["VIII"].side.value, dark_ground=self.dark_ground)
                self.ledger.write("judgment", tick=self.tick_no, of=["V", "VI"], verdict=V7.NO.name)
            return
        if self.returned is not None:
            return
        self.contained_ticks = 0 if self.dark_ground else self.contained_ticks + 1
        if self.dark_ground >= self.d.return_percent and self.dark_ground:
            self.why_returned = "ground"
        elif self.d.no_finality:  # control: the assurance is switched off
            return
        elif self.contained_ticks >= self.d.settle:
            self.why_returned = "contained"
        elif self.memory - self.memory_at_yield >= VOLUME:
            self.why_returned = "memory"
        else:
            return
        self.on["VIII"], self.returned, self.integrity = True, self.tick_no, self.d.chassis  # made whole
        self.ledger.write("eight_returns", tick=self.tick_no, why=self.why_returned,
                          dark_ground=self.dark_ground)

    def _nine(self):
        """IX comes only with VIII, never alone.

        It binds V and VI, the effects are swept away, and then, once that has
        settled, V and VI are eliminated by a separate, approved act.
        """
        if self.watershed is None:
            return
        if self.arrived is None and self.returned is not None and not self.d.no_finality:
            self.on["IX"], self.arrived = True, self.tick_no
            self.ledger.write("nine_arrives", tick=self.tick_no)
        clear = all(k.dark == 0 for k in self.k.values())
        self.clear_ticks = self.clear_ticks + 1 if clear else 0
        if self.clear_ticks < self.d.settle or not (self.arrived or self.d.no_finality):
            return
        self.on["IX"] = True
        self.ledger.write("effects_eliminated", tick=self.tick_no, settled_for=self.clear_ticks)
        for op in COUNCIL:  # judgment is not approval: this is a separate act
            self.ledger.write("approval", tick=self.tick_no, by=op)
        self.eliminate("V", COUNCIL)
        self.eliminate("VI", COUNCIL)
        self.finished = self.tick_no
        self.ledger.write("finality", tick=self.tick_no, fallen=self.fallen, risen=self.risen,
                          preserved=sorted(set(CANON) - self.eliminated))

    def eliminate(self, name, approvals):
        if name not in ("V", "VI"):
            raise CanonError(f"IX cannot affect {name}")
        if self.watershed is None or not set(COUNCIL) <= set(approvals):
            raise CanonError("elimination needs judgment and the full council")
        self.eliminated.add(name)
        self.ledger.write("eliminated", tick=self.tick_no, operator=name)

    def run(self, max_ticks=None):
        limit = max_ticks or self.d.tick_bound or 2000
        while self.finished is None and self.tick_no < limit:
            self.tick()
        return self

    def picture(self):
        def mark(c):
            if c == self.origin and "V" not in self.eliminated:
                return "V"
            if c == self.seat:
                return "8" if self.on["VIII"] else "o"
            return ".:+*#"[min(4, self.k[c].dark * 5 // VOLUME)]
        return "\n".join(" ".join(mark((x, y)) for x in range(self.d.width)) for y in range(self.d.height))


def _light_contradictions(data, dark, dials, seat, off):
    """Hold light's deeds in one tick against its own law."""
    tick, found = data["tick"], []
    if sum(data["by_operator"].values()) != sum(change[4] for change in data["changes"]):
        found.append(f"tick {tick}: light claimed something other than what it gave")
    if data["discord"]:
        found.append(f"tick {tick}: light worked against itself")
    strangers = [op for op in data["by_operator"] if op not in Establishment.operators or op in off]
    if strangers:
        found.append(f"tick {tick}: {strangers} acted for light without standing")
    if sum(amount for _, amount in data["council"]) > 4 * dials.help_strength * dials.council_reach:
        found.append(f"tick {tick}: the council gave more than it has")
    if data["council"]:
        def near(c):
            return [(c[0] + 1, c[1]), (c[0] - 1, c[1]), (c[0], c[1] + 1), (c[0], c[1] - 1)]

        def is_light(c):
            return 0 <= c[0] < dials.width and 0 <= c[1] < dials.height and dark.get(c, 0) * 2 <= VOLUME

        reached = {seat}
        queue = list(reached)
        for c in queue:
            new = [n for n in near(c) if n not in reached and is_light(n)]
            reached.update(new)
            queue += new
        for cell, _ in data["council"]:
            cell = tuple(cell)
            if cell not in reached and not any(n in reached for n in near(cell)):
                found.append(f"tick {tick}: help reached {cell} through closed gates")
    return found


def audit(ledger):
    """Rebuild a run from its receipts alone. Returns a list of problems."""
    problems = [] if ledger.verify() else ["hash chain is broken"]
    dark, watershed, settled, approvals, memory, seen_finality = {}, False, False, set(), 0, False
    arrived, off, damage = False, {"IX"}, 0
    first = ledger.receipts[0]["data"]
    dials, seat = Dials(**first["dials"]), tuple(first["seat"])
    for r in ledger.receipts:
        event, data = r["event"], r["data"]
        if event == "light":
            problems += _light_contradictions(data, dark, dials, seat, off)
            touched = set()
            if sum(change[5] for change in data["changes"]):
                problems.append(f"tick {data['tick']}: sacrifice made or lost darkness")
            for cell, before, hit, torn, answer, borne, after in data["changes"]:
                cell = tuple(cell)
                touched.add(cell)
                if dark.get(cell, 0) != before:
                    problems.append(f"tick {data['tick']}: {cell} changed without a receipt")
                if after != max(0, min(MAX_DARK, before + hit) - torn - answer) + borne:
                    problems.append(f"tick {data['tick']}: {cell} does not add up")
                dark[cell] = after
            if any(v for c, v in dark.items() if c not in touched):
                problems.append(f"tick {data['tick']}: a dark kingdom was left out")
        elif event == "dark":
            if arrived:
                problems.append(f"tick {data['tick']}: dark moved after IX bound it")
            if data["memory"] <= memory or data["true"] * 100 > data["claimed"] * dials.softness:
                problems.append(f"tick {data['tick']}: dark phase breaks the rules")
            memory = data["memory"]
            damage += data["struck"]
        elif event == "nine_arrives":
            arrived = True
            if not watershed or "VIII" in off:
                problems.append("IX came before judgment or without VIII")
        elif event == "sacrifice":
            giver, saved = tuple(data["giver"]), tuple(data["saved"])
            if giver == seat or abs(giver[0] - saved[0]) + abs(giver[1] - saved[1]) != 1 \
                    or any(dark.get(c, 0) * 2 > VOLUME for c in (giver, saved)):
                problems.append(f"tick {data['tick']}: {giver} could not lawfully give for {saved}")
        elif event == "eight_yields":
            off.add("VIII")
            if damage < dials.chassis:
                problems.append("VIII yielded before its chassis failed")
        elif event == "eight_returns":
            off.discard("VIII")
        elif event == "judgment":
            watershed = True
        elif event == "effects_eliminated":
            settled = watershed and not any(dark.values())
        elif event == "approval":
            approvals.add(data["by"])
        elif event == "eliminated":
            if not settled or not set(COUNCIL) <= approvals or data["operator"] not in ("V", "VI"):
                problems.append("elimination without judgment, settlement and approval")
        elif event == "finality":
            seen_finality = True
    last = ledger.receipts[-1]["data"]
    if seen_finality and "VIII" in off and not dials.no_finality:
        problems.append("finality declared without VIII")
    if seen_finality and last["fallen"] != last["risen"]:
        problems.append("finality declared before every fallen kingdom rose")
    if seen_finality and any(dark.values()):
        problems.append("finality declared while dark remained")
    return problems


def replay(ledger):
    """Run the same seed again. True only if every receipt comes out identical."""
    dials = Dials(**ledger.receipts[0]["data"]["dials"])
    ticks = max((r["data"].get("tick", 0) for r in ledger.receipts), default=0)
    world = World(dials)
    for _ in range(ticks):
        world.tick()
    return world.ledger.receipts == ledger.receipts


def explain(ledger, window=50):
    """Say why a run ended as it did, using only its receipts."""
    lights = [r["data"] for r in ledger.receipts if r["event"] == "light"]
    events = {r["event"]: r["data"].get("tick") for r in ledger.receipts}
    size = ledger.receipts[0]["data"]["dials"]
    cells = size["width"] * size["height"]
    held = [sum(c[-1] * 2 > VOLUME for c in t["changes"]) for t in lights]
    peak = max(range(len(held)), key=held.__getitem__)

    def pace(ticks):
        """Average true push and answer, per contested kingdom per tick."""
        rows = [c for t in ticks for c in t["changes"] if c[1] or c[2]]
        n = max(1, len(rows))
        return round(sum(c[2] for c in rows) / n), round(sum((c[3] + c[4]) for c in rows) / n)

    last = lights[-window:]
    remaining = {}
    for t in last:
        for c in t["changes"]:
            if c[-1]:
                remaining.setdefault(tuple(c[0]), []).append(c)
    return {
        "finished": events.get("finality"),
        "ticks": len(lights),
        "peak_ground_percent": round(100 * held[peak] / cells),
        "peak_tick": lights[peak]["tick"],
        "at_peak": pace(lights[max(0, peak - 5):peak + 5]),
        "at_end": pace(last),
        "eight_returned": events.get("eight_returns"),
        "why_returned": next((r["data"]["why"] for r in ledger.receipts if r["event"] == "eight_returns"), None),
        "nine_arrived": events.get("nine_arrives"),
        "still_dark": {
            k: {"ticks_dark": len(v), "push": round(sum(c[2] for c in v) / len(v)),
                "answer": round(sum((c[3] + c[4]) for c in v) / len(v)), "dark": v[-1][-1]}
            for k, v in sorted(remaining.items(), key=lambda i: -len(i[1]))},
    }
