import copy
import dataclasses
import random

import pytest

from lucent2.canon import CANON, COUNCIL, CanonError, Contradiction, Establishment, Side, Vector, combine
from lucent2.gate import V7, Gate
from lucent2.governor import Governor, Refused
from lucent2.ledger import Ledger


def test_nature_cannot_change():
    with pytest.raises(dataclasses.FrozenInstanceError):
        CANON["VIII"].side = Side.DARK
    with pytest.raises(TypeError):
        CANON["VIII"] = None


def test_vector_inherits_its_operator():
    assert Vector("VI", 0, 1, 5).side is Side.DARK
    with pytest.raises(CanonError):
        Vector("I", 0, 1, 5, phase=-1)


def test_light_compounds_and_dark_cancels():
    rng = random.Random(0)
    light = combine(Vector("II", 0, 1, 10) for _ in range(100))
    dark = [combine(Vector("VI", 0, 1, 10, rng.choice((1, -1))) for _ in range(100)) for _ in range(500)]
    assert light == 1000
    assert sum(dark) / len(dark) < 100  # about the square root of the light total
    with pytest.raises(CanonError):
        combine([Vector("I", 0, 1, 1), Vector("V", 0, 1, 1)])


def test_ledger_catches_tampering(tmp_path):
    ledger = Ledger()
    for i in range(5):
        ledger.write("e", i=i)
    ledger.save(tmp_path / "l")
    assert Ledger.load(tmp_path / "l").verify(ledger.head)
    edited = Ledger(copy.deepcopy(ledger.receipts))
    edited.receipts[2]["data"]["i"] = 9
    cut = Ledger(ledger.receipts[:-1])
    assert not edited.verify()
    assert cut.verify() and not cut.verify(ledger.head)


@pytest.fixture
def gov():
    g = Governor(["liam"])
    g.grant("liam", "bot", "read", "maps", needs_approval=False)
    g.grant("liam", "bot", "write", "report")
    return g


def test_judgment_is_not_approval(gov):
    r = gov.request("bot", "write", "report", "v1")
    assert gov.ledger.receipts[-1]["data"]["verdict"] == V7.YES.name
    assert gov.gate(r) is Gate.LEFT_OPEN
    with pytest.raises(Refused):
        gov.execute(r, lambda a: a, "v1")
    gov.approve("liam", r)
    assert gov.execute(r, lambda a: a, "v1") == "v1"
    with pytest.raises(Refused):  # single use
        gov.execute(r, lambda a: a, "v1")


def test_changed_arguments_are_refused(gov):
    r = gov.request("bot", "read", "maps", "E1M1")
    with pytest.raises(Refused):
        gov.execute(r, lambda a: a, "E1M2")


def test_agents_cannot_approve_themselves_or_the_unlawful(gov):
    with pytest.raises(Refused):
        gov.approve("bot", gov.request("bot", "write", "report"))
    with pytest.raises(Refused):
        gov.approve("liam", gov.request("bot", "delete", "maps"))
    both = Governor(["bot"])
    with pytest.raises(Refused):
        both.grant("bot", "bot", "write", "report")


def test_repeated_leaps_end_unsupervised_access(gov):
    assert gov.gate(gov.request("bot", "read", "maps")) is Gate.BOTH_OPEN
    for _ in range(3):
        gov.request("bot", "delete", "maps")
    assert gov.gate(gov.request("bot", "read", "maps")) is Gate.LEFT_OPEN


def test_failures_leave_receipts(gov):
    r = gov.request("bot", "read", "maps")
    with pytest.raises(ZeroDivisionError):
        gov.execute(r, lambda _: 1 / 0)
    assert [x["event"] for x in gov.ledger.receipts[-2:]] == ["started", "failed"]


def test_establishment_is_the_only_way_light_speaks():
    light, on = Establishment(), {n: nature.starts_on for n, nature in CANON.items()}
    three = [Vector(op, 0, 1, 10) for op in ("I", "II", "III")]
    assert light.speak(three, on) == {"I": 10, "II": 10, "III": 10}
    assert sum(light.speak(three, on, limit=15).values()) == 15  # smaller, never overstated
    for bad in (Vector("V", 0, 1, 1), Vector("IX", 0, 1, 1), Vector("I", 0, 2, 1)):
        with pytest.raises(Contradiction):
            light.speak(three + [bad], on)


def test_governor_never_contradicts_a_standing_law(gov):
    with pytest.raises(Refused):  # bot may still write: revoke first
        gov.forbid("liam", "write", "report")
    waiting = gov.request("bot", "write", "report", "v1")
    gov.approve("liam", waiting)
    gov.revoke("liam", "bot", "write", "report")
    with pytest.raises(Refused):  # an approved request dies with its road
        gov.execute(waiting, lambda a: a, "v1")
    gov.forbid("liam", "write", "report")
    with pytest.raises(Refused):
        gov.grant("liam", "bot", "write", "report")
    gov.lift("liam", "write", "report")
    gov.grant("liam", "bot", "write", "report")
