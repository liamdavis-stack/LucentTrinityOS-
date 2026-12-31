"""The kingdom circuit: a grid of kingdoms joined by two-door gates.

Each kingdom is a shoebox of VOLUME units, split between light and dark gas.
Dark moves first in each tick, at random. Light answers, deterministically.
Nothing here checks for or forces a winner. See docs/CANON_MAP.md.
"""
import math
import random
from dataclasses import asdict, dataclass

from .canon import CANON, COUNCIL, CanonError, Vector, combine
from .gate import V7, Gate
from .ledger import Ledger

VOLUME = 1000
MAX_DARK = VOLUME - 1  # righteousness is never totally lost
# Lognormal: a bell curve on a log scale. At this width, 20% of people hold 80%.
RIGHTEOUSNESS_SIGMA = 1.6832
# Solid ground resists corrosion better than liquid, and liquid better than gas.
MATTER = (("solid", 12, 60), ("liquid", 4, 80), ("gas", 0, 100))


@dataclass(frozen=True)
class Dials:
    width: int = 8
    height: int = 8
    seed: int = 7
    spread: int = 600          # strength of one full-dark kingdom's push
    leap_percent: int = 10     # chance per dark kingdom of an unlawful leap
    restoration: int = 6       # light's base answer per kingdom per tick
    memory_gain: int = 1       # what light learns per tick of dark action
    help_strength: int = 12    # help from I-IV and from each light neighbour
    eight_reserve: int = 6000  # what VIII can absorb before yielding
    return_percent: int = 50   # dark ground at which VIII returns
    settle: int = 3            # clear ticks required before the final verdict
    population: int = 100

    def __post_init__(self):
        low = min(self.width, self.height, self.spread, self.eight_reserve, self.settle, self.population)
        if low < 1 or min(self.restoration, self.memory_gain, self.help_strength) < 0:
            raise ValueError("dial out of range")
        if not 0 <= self.leap_percent <= 100 or not 0 <= self.return_percent <= 100:
            raise ValueError("percent dials must be 0-100")

    @property
    def in_canon(self):
        """Light must have memory. Without it the guarantee does not apply."""
        return self.memory_gain >= 1

    @property
    def max_pressure(self):
        """The most dark can add to one kingdom in one tick.

        Every dark kingdom sends one push, and at worst all land in phase on one
        target, together with the source's own emission.
        """
        return self.spread * (self.width * self.height + 1)

    @property
    def tick_bound(self):
        """By this tick every in-canon run has ended. Proved in proofs/Elimination.v."""
        if not self.in_canon:
            return None
        outgrown = math.ceil((self.max_pressure + 1) / self.memory_gain)
        return max(outgrown + VOLUME, self.eight_reserve) + self.settle + 2


@dataclass
class Kingdom:
    dark: int = 0
    calm: int = 0          # ticks in a row fully light
    righteousness: float = 1.0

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
        self.ledger = Ledger()
        self.on = {name: n.starts_on for name, n in CANON.items()}
        self.eliminated = set()
        self.tick_no = self.memory = self.clear_ticks = 0
        self.reserve = dials.eight_reserve
        self.watershed = self.returned = self.finished = None
        self.history = []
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
        """Kingdoms that I-IV can reach over open gates."""
        if self.k[self.seat].is_dark:
            return set()
        seen, queue = {self.seat}, [self.seat]
        for c in queue:
            for n in self.roads[c]:
                if n not in seen and self.gate(c, n) is Gate.BOTH_OPEN:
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
        pushed = self._dark_phase()
        self._light_phase(pushed)
        self._eight()
        self._nine()
        self.history.append({"tick": self.tick_no, "dark": self.dark_percent, "ground": self.dark_ground})

    def _dark_phase(self):
        """V and VI push. Returns the true corrosion of each kingdom."""
        rng, d, pushes, leaps = self.rng, self.d, {}, 0
        # The source: V emits at its origin until V itself is eliminated.
        pushes[self.origin] = [Vector("V", self.origin, self.origin, d.spread)]
        for c in self.cells:
            strength = d.spread * self.k[c].dark // VOLUME
            if not strength:
                continue
            if rng.randrange(100) < d.leap_percent:
                target = rng.choice(self.cells)       # unlawful: ignores the roads
                leaps += target != c and target not in self.roads[c]
            else:
                options = [c] + self.roads[c]
                # Dark attacks VIII from the beginning, so it favours the seat.
                near = min(options, key=lambda o: abs(o[0] - self.seat[0]) + abs(o[1] - self.seat[1]))
                target = rng.choice(options + [near])
            pushes.setdefault(target, []).append(Vector("VI", c, target, strength, rng.choice((1, -1))))
        corrosion, claimed = {}, 0
        for c, vectors in pushes.items():
            claimed += sum(v.magnitude for v in vectors)
            net = combine(vectors) * self.k[c].matter[2] // 100
            if self.on["VIII"]:
                net -= net // 2
            corrosion[c] = net
        if self.on["VIII"] and self.returned is None:
            self.reserve -= max(1, sum(corrosion.values()))
        # Light remembers: one lesson per tick of dark action, plus one per leap.
        self.memory += 1 + leaps
        self.ledger.write("dark", tick=self.tick_no, claimed=claimed, true=sum(corrosion.values()),
                          leaps=leaps, memory=self.memory)
        return corrosion

    def _light_phase(self, corrosion):
        d, before = self.d, {c: k.dark for c, k in self.k.items()}
        reached = self.reached_from_seat()
        answers = {}
        for c in self.cells:
            vectors = [Vector("VII", c, c, d.restoration + d.memory_gain * self.memory)]
            if self.calls_for_help(c):
                # Council help travels over open gates, and reaches one kingdom
                # past them. So a blocked region is reopened from its edge inward.
                if c in reached or any(n in reached for n in self.roads[c]):
                    vectors += [Vector(op, self.seat, c, d.help_strength) for op in ("I", "II", "III", "IV")]
                vectors += [Vector("IV", n, c, d.help_strength) for n in self.roads[c] if not self.k[n].is_dark]
            answers[c] = combine(vectors)
        changes = []
        for c in self.cells:
            k, hit = self.k[c], corrosion.get(c, 0)
            k.dark = max(0, min(MAX_DARK, before[c] + hit) - answers[c])
            k.calm = k.calm + 1 if k.dark == 0 else 0
            if hit or before[c]:
                changes.append([list(c), before[c], hit, answers[c], k.dark])
        self.ledger.write("light", tick=self.tick_no, changes=changes)

    def _eight(self):
        if self.watershed is None and self.reserve <= 0:
            self.on["VIII"], self.watershed = False, self.tick_no
            self.ledger.write("eight_yields", tick=self.tick_no)
            self.ledger.write("judgment", tick=self.tick_no, of=["V", "VI"], verdict=V7.NO.name)
        elif self.watershed is not None and self.returned is None and self.dark_ground >= self.d.return_percent:
            self.on["VIII"], self.returned = True, self.tick_no
            self.ledger.write("eight_returns", tick=self.tick_no, dark_ground=self.dark_ground)

    def _nine(self):
        """IX acts only after judgment, once the effects have stayed gone."""
        clear = all(k.dark == 0 for k in self.k.values())
        self.clear_ticks = self.clear_ticks + 1 if clear and self.watershed is not None else 0
        if self.clear_ticks < self.d.settle:
            return
        self.on["IX"] = True
        self.ledger.write("effects_eliminated", tick=self.tick_no, settled_for=self.clear_ticks)
        for op in COUNCIL:  # judgment is not approval: this is a separate act
            self.ledger.write("approval", tick=self.tick_no, by=op)
        self.eliminate("V", COUNCIL)
        self.eliminate("VI", COUNCIL)
        self.finished = self.tick_no
        self.ledger.write("finality", tick=self.tick_no, preserved=sorted(set(CANON) - self.eliminated))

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


def audit(ledger):
    """Rebuild a run from its receipts alone. Returns a list of problems."""
    problems = [] if ledger.verify() else ["hash chain is broken"]
    dark, watershed, settled, approvals, memory, seen_finality = {}, False, False, set(), 0, False
    for r in ledger.receipts:
        event, data = r["event"], r["data"]
        if event == "light":
            touched = set()
            for cell, before, hit, answer, after in data["changes"]:
                cell = tuple(cell)
                touched.add(cell)
                if dark.get(cell, 0) != before:
                    problems.append(f"tick {data['tick']}: {cell} changed without a receipt")
                if after != max(0, min(MAX_DARK, before + hit) - answer):
                    problems.append(f"tick {data['tick']}: {cell} does not add up")
                dark[cell] = after
            if any(v for c, v in dark.items() if c not in touched):
                problems.append(f"tick {data['tick']}: a dark kingdom was left out")
        elif event == "dark":
            if data["memory"] <= memory or data["true"] > data["claimed"]:
                problems.append(f"tick {data['tick']}: dark phase breaks the rules")
            memory = data["memory"]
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
