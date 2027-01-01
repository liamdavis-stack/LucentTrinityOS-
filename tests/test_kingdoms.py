import copy
import random

import pytest

from lucent2.__main__ import random_dials
from lucent2.canon import CANON, COUNCIL, CanonError, Side
from lucent2.kingdoms import MAX_DARK, VOLUME, Dials, World, audit, explain, replay
from lucent2.ledger import Ledger


def test_hostile_in_canon_runs_end_in_light_within_the_bound():
    rng = random.Random(1)
    for _ in range(25):
        dials = random_dials(rng)
        world = World(dials).run()
        assert world.finished is not None and world.finished <= dials.tick_bound, dials
        assert audit(world.ledger) == [], dials


def test_the_model_can_fail():
    """If these ever finish, light's win has been hard-coded."""
    weak = World(Dials(memory_gain=0, no_finality=1)).run(1500)
    assert weak.finished is None


def test_order_of_events():
    world = World(Dials(return_percent=10)).run()
    events = [r["event"] for r in world.ledger.receipts]
    order = ["eight_yields", "judgment", "eight_returns", "nine_arrives", "effects_eliminated", "approval", "eliminated", "finality"]
    positions = [events.index(e) for e in order]
    assert positions == sorted(positions)
    assert world.eliminated == {"V", "VI"}
    assert world.ledger.receipts[-1]["data"]["preserved"] == ["I", "II", "III", "IV", "IX", "VII", "VIII"]


def test_nine_cannot_touch_eight_or_act_early():
    world = World()
    with pytest.raises(CanonError):
        world.eliminate("VIII", COUNCIL)
    with pytest.raises(CanonError):
        world.eliminate("V", COUNCIL)


def test_same_seed_same_ledger():
    assert World(Dials(seed=3)).run().ledger.head == World(Dials(seed=3)).run().ledger.head
    assert World(Dials(seed=3)).run().ledger.head != World(Dials(seed=4)).run().ledger.head


def test_righteousness_is_80_20():
    from lucent2.kingdoms import RIGHTEOUSNESS_SIGMA
    rng = random.Random(0)
    people = sorted((rng.lognormvariate(0, RIGHTEOUSNESS_SIGMA) for _ in range(400_000)), reverse=True)
    assert sum(people[:80_000]) / sum(people) == pytest.approx(0.8, abs=0.02)
    assert min(people) > 0


def test_total_dark_is_unreachable():
    world = World(Dials(width=3, height=3, memory_gain=0, restoration=0, help_strength=0, spread=1000)).run(300)
    assert all(k.dark <= MAX_DARK and k.light >= 1 for k in world.k.values())


def test_audit_catches_a_forged_history():
    """Rewrite one result and rebuild every hash: the arithmetic still gives it away."""
    receipts = copy.deepcopy(World(Dials(width=4, height=4)).run().ledger.receipts)
    target = next(r for r in receipts if r["event"] == "light" and any(c[-1] for c in r["data"]["changes"]))
    next(c for c in target["data"]["changes"] if c[-1])[-1] = 0
    forged = Ledger()
    for r in receipts:
        forged.write(r["event"], **r["data"])
    assert forged.verify() and audit(forged)


def test_a_tile_shows_the_whole():
    world = World(Dials(width=4, height=4))
    for _ in range(20):
        world.tick()
    assert len({str(world.tile(c)["whole"]) for c in world.cells}) == 1


def test_replay_catches_a_history_that_adds_up_but_never_happened():
    real = World(Dials(width=4, height=4, seed=1)).run().ledger
    other = World(Dials(width=4, height=4, seed=2)).run().ledger
    fake = Ledger()
    for r in other.receipts:
        data = dict(r["data"])
        if r["event"] == "genesis":
            data["dials"] = {**data["dials"], "seed": 1}
        fake.write(r["event"], **data)
    assert audit(fake) == [] and not replay(fake)
    assert replay(real)


def test_unlimited_light_wins_however_fast_dark_learns():
    dials = Dials(width=4, height=4, dark_memory=5000, dark_aim=100, dark_unity=100, mirror_memory=1)
    world = World(dials).run()
    assert world.finished is not None and world.finished <= dials.tick_bound


NO_LIGHT = {"memory_gain": 0, "restoration": 0, "help_strength": 0, "no_finality": 1,
            "chassis": 1, "return_percent": 100, "sacrifice": 0}


def test_turbulence_stops_dark_even_with_no_light():
    """Dark holds ground, but cannot complete its hold by its own means."""
    torn, calm = (World(Dials(**NO_LIGHT, turbulence=t)).run(600) for t in (100, 0))
    assert calm.dark_ground == 100
    late = [h["ground"] for h in torn.history[-200:]]
    assert max(late) < 100 and min(late) > 20
    assert sum(k.lessons for k in torn.k.values()) < sum(k.lessons for k in calm.k.values()) / 20


def test_dark_learns_only_in_ground_it_holds():
    world = World(Dials(**NO_LIGHT)).run(100)
    assert any(k.lessons >= 1000 for k in world.k.values())
    assert all(k.lessons == 0 for k in world.k.values() if k.dark == 0)


def test_dark_is_bound_once_nine_arrives():
    receipts = World(Dials()).run().ledger.receipts
    events = [r["event"] for r in receipts]
    arrival = events.index("nine_arrives")
    assert events.index("judgment") < arrival and "dark" not in events[arrival:]


def test_eight_and_nine_come_together():
    world = World(Dials(return_percent=10)).run()
    assert world.returned == world.arrived


def test_explain_reads_an_unfinished_run():
    world = World(Dials(no_finality=1, light_limit=200)).run(400)
    why = explain(world.ledger)
    assert world.finished is None and world.origin in why["still_dark"]
    assert audit(world.ledger) == [] and replay(world.ledger)


def test_blinders_bring_speed_and_waste():
    def rush(blinders):
        ticks = wasted = claimed = 0
        for seed in range(20):
            world = World(Dials(**NO_LIGHT, blinders=blinders, seed=seed)).run(60)
            ticks += next(h["tick"] for h in world.history if h["ground"] >= 50)
            for r in world.ledger.receipts:
                if r["event"] == "dark":
                    wasted, claimed = wasted + r["data"]["turbulence"], claimed + r["data"]["claimed"]
        return ticks, wasted / claimed

    (fast, much), (slow, little) = rush(100), rush(0)
    assert fast < slow and much > little


def _crisis_world(**dials):
    world = World(Dials(council_reach=1, **dials))
    threat, falling, minor = world.roads[world.seat][:3]
    world.k[threat].dark = 900
    outlook = {c: 0 for c in world.cells}
    outlook.update({threat: 900, falling: VOLUME // 2 + 20, minor: 30})
    return world, outlook, threat, falling, minor


def test_crisis_comes_before_everything():
    world, outlook, threat, falling, minor = _crisis_world()
    sent = world._council(world.reached_from_seat(), outlook)
    assert sent[falling] >= 20 and outlook[falling] - sent[falling] <= VOLUME // 2
    # The crisis takes only what it needs; the rest goes down the chain of duties.
    assert sum(sent.values()) == 4 * world.d.help_strength


def test_total_help_is_fixed():
    for order in range(4):
        for even in (0, 1):
            world, outlook, *_ = _crisis_world(council_order=order, even_help=even)
            sent = world._council(world.reached_from_seat(), outlook)
            assert sum(sent.values()) <= 4 * world.d.help_strength


def test_help_by_need_beats_even_help_with_the_same_total():
    def lost(even):
        return sum(h["ground"] for s in range(6)
                   for h in World(Dials(seed=s, council_reach=12, even_help=even)).run().history)

    assert lost(0) == 0 < lost(1)


def test_every_command_runs():
    import subprocess
    import sys
    from pathlib import Path
    root = Path(__file__).resolve().parents[1]
    for cmd in (["govern"], ["run", "--width", "3", "--height", "3"], ["watch", "--width", "3", "--height", "3"],
                ["council", "--runs", "1"], ["unity", "--runs", "1"],
                ["salience", "--runs", "1", "--ticks", "50"], ["duel", "--runs", "1", "--ticks", "30"], ["falsify", "--runs", "2"],
                ["audit", "docs/runs/default.jsonl"], ["explain", "docs/runs/default.jsonl"]):
        out = subprocess.run([sys.executable, "-m", "lucent2", *cmd], cwd=root, capture_output=True, text=True)
        assert out.returncode == 0, (cmd, out.stderr)


def test_light_never_contradicts_itself_and_the_audit_would_know():
    assert audit(World(Dials(spread=900)).run().ledger) == []
    lawless = audit(World(Dials(lawless_help=1)).run().ledger)
    assert lawless and all("closed gates" in p for p in lawless)
    divided = audit(World(Dials(light_discord=20)).run().ledger)
    assert any("worked against itself" in p for p in divided)


def test_every_unit_of_light_comes_from_an_operator():
    for r in World(Dials(light_limit=300)).run(200).ledger.receipts:
        if r["event"] == "light":
            assert sum(r["data"]["by_operator"].values()) == sum(c[4] for c in r["data"]["changes"])
            assert set(r["data"]["by_operator"]) <= {"I", "II", "III", "IV", "VII"}


def test_self_contradiction_undoes_salience():
    def peak(discord):
        dials = [Dials(seed=s, council_reach=12, light_discord=discord) for s in range(8)]
        return sum(max(h["ground"] for h in World(d).run().history) for d in dials) / len(dials)

    assert peak(0) == 0 and peak(20) > 30


def test_sacrifice_moves_darkness_and_makes_none():
    world = World(Dials())
    saved = world.roads[world.seat][0]
    after = {c: 0 for c in world.cells}
    after[saved] = VOLUME // 2 + 300
    borne = world._sacrifice(after)
    assert sum(borne.values()) == 0 and borne[saved] == -300
    assert world.seat not in borne  # the seat never falls for another


def test_one_kingdom_may_fall_for_another():
    world = World(Dials())
    saved = world.roads[world.seat][0]
    after = {c: 400 for c in world.cells}
    after[saved] = VOLUME // 2 + 300
    giver = next(c for c, v in world._sacrifice(after).items() if v > 0)
    assert 400 + 300 > VOLUME // 2 and world.k[giver].gave


def test_every_fallen_kingdom_rises():
    for seed in range(8):
        world = World(Dials(seed=seed, spread=900)).run()
        last = world.ledger.receipts[-1]["data"]
        assert last["fallen"] == last["risen"] > 0
        assert not any(k.gave for k in world.k.values())


def test_sacrifice_spares_ground():
    def lost(given):
        return sum(h["ground"] for s in range(12)
                   for h in World(Dials(seed=s, council_reach=8, sacrifice=given)).run().history)

    assert lost(1) < lost(0)


def test_audit_catches_false_sacrifice():
    receipts = copy.deepcopy(World(Dials()).run().ledger.receipts)
    next(r for r in receipts if r["event"] == "sacrifice")["data"]["giver"] = list(World(Dials()).seat)
    forged = Ledger()
    for r in receipts:
        forged.write(r["event"], **r["data"])
    assert any("could not lawfully give" in p for p in audit(forged))


@pytest.mark.parametrize("dials", [
    {}, {"spread": 1}, {"spread": 300}, {"spread": 900}, {"spread": 900, "council_reach": 12},
    {"light_limit": 200, "council_reach": 16}, {"blinders": 0, "dark_aim": 100}, {"return_percent": 100},
])
def test_eight_always_returns_and_nine_never_comes_alone(dials):
    for seed in range(5):
        world = World(Dials(seed=seed, **dials)).run()
        assert world.returned is not None and world.returned == world.arrived
        assert world.finished is not None and world.finished <= world.d.tick_bound


def test_eight_returns_by_memory_when_nothing_else_brings_it():
    """Light nearly powerless, and dark never reaching the mark."""
    world = World(Dials(light_limit=1, return_percent=100)).run()
    assert world.why_returned == "memory" and world.finished <= world.d.tick_bound
    assert audit(world.ledger) == []


def test_audit_rejects_nine_without_eight():
    forged = Ledger()
    for r in World(Dials()).run().ledger.receipts:
        if r["event"] != "eight_returns":
            forged.write(r["event"], **r["data"])
    assert any("without VIII" in p for p in audit(forged))


def test_eight_yields_only_when_its_chassis_fails():
    for seed in range(10):
        world = World(Dials(seed=seed))
        while world.watershed is None:
            assert world.on["VIII"]
            world.tick()
        struck = sum(r["data"]["struck"] for r in world.ledger.receipts if r["event"] == "dark")
        assert world.integrity == 0 and struck >= world.d.chassis
        assert world.fallen > 0  # the yield answers a real crisis


def test_essence_endures_when_the_chassis_fails():
    world = World(Dials())
    while world.watershed is None:
        world.tick()
    memory = world.memory
    world.k[world.seat].dark = MAX_DARK  # even if its kingdom is overrun
    assert CANON["VIII"].side is Side.LIGHT
    assert world.seat in world.reached_from_seat()  # its gate stays open to I-IV
    world.tick()
    assert world.memory > memory
    world.run()
    assert world.on["VIII"] and world.integrity == world.d.chassis and "VIII" not in world.eliminated


def test_the_surge_follows_the_yield():
    before = after = 0
    for seed in range(20):
        world = World(Dials(seed=seed)).run()
        ground = [h["ground"] for h in world.history]
        before += max(ground[:world.watershed])
        after += max(ground[world.watershed:])
    assert after > 1.5 * before


def test_audit_rejects_an_early_yield():
    forged = Ledger()
    for r in World(Dials()).run().ledger.receipts:
        data = dict(r["data"])
        if r["event"] == "dark":
            data["struck"] = data["struck"] // 2
        forged.write(r["event"], **data)
    assert any("before its chassis failed" in p for p in audit(forged))
