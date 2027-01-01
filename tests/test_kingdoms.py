import copy
import random

import pytest

from lucent2.__main__ import random_dials
from lucent2.canon import COUNCIL, CanonError
from lucent2.kingdoms import MAX_DARK, Dials, World, audit, explain, replay
from lucent2.ledger import Ledger


def test_hostile_in_canon_runs_end_in_light_within_the_bound():
    rng = random.Random(1)
    for _ in range(25):
        dials = random_dials(rng)
        world = World(dials).run()
        assert world.finished is not None and world.finished <= dials.tick_bound, dials
        assert audit(world.ledger) == [], dials


def test_the_model_can_lose_without_memory():
    """If this ever fails, light's win has been hard-coded."""
    world = World(Dials(memory_gain=0)).run(1500)
    assert world.finished is None and world.dark_ground > 90


def test_order_of_events():
    world = World(Dials(spread=900)).run()
    events = [r["event"] for r in world.ledger.receipts]
    order = ["eight_yields", "judgment", "eight_returns", "effects_eliminated", "approval", "eliminated", "finality"]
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
    target = next(r for r in receipts if r["event"] == "light" and any(c[4] for c in r["data"]["changes"]))
    next(c for c in target["data"]["changes"] if c[4])[4] = 0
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
    dials = Dials(width=4, height=4, dark_memory=5000, dark_aim=100, dark_unity=100)
    world = World(dials).run()
    assert world.finished is not None and world.finished <= dials.tick_bound


def test_limited_light_is_held_at_the_source_until_eight_returns():
    learning = {"light_limit": 500, "dark_memory": 50, "dark_aim": 100}
    held = World(Dials(**learning)).run(800)
    why = explain(held.ledger)
    assert held.finished is None and held.returned is None
    assert list(why["still_dark"]) == [held.origin]
    push, answer = why["at_end"]
    assert push > answer == 500
    assert audit(held.ledger) == [] and replay(held.ledger)
    assert World(Dials(**learning, return_percent=10)).run(800).finished is not None
