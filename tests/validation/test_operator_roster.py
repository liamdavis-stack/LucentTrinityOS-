import json

import pytest

from src.axiom_engine.injection import Canon
from src.axiom_engine.roster import Roster, RosterError
from src.axiom_engine.roster_cli import main


@pytest.fixture
def roster(tmp_path):
    canon = Canon(tmp_path)
    source = Canon().get("CONSERVATION")
    canon.inject({k: v for k, v in source.items() if k not in ("version", "status")})
    r = Roster(tmp_path)
    r.dir.mkdir(parents=True)
    return r


def draft(roster, body, name="shift"):
    path = roster.new(name, example={"a": 5, "b": 5})
    path.write_text(f"def {name}(state):\n    after = dict(state)\n{body}    return after\n")
    info = path.with_suffix(".json")
    data = json.loads(info.read_text())
    data.update(symbol="S", category="count_operator", contract="Moves one unit from a to b.")
    info.write_text(json.dumps(data))


GOOD = "    after['a'] -= 1\n    after['b'] += 1\n"


def test_repository_roster_is_intact_and_passes_its_trials():
    roster = Roster()
    assert roster.verify() == []
    for name in roster.names():
        assert roster.trial(name).passed, name


def test_draft_to_roster_and_back(roster):
    draft(roster, GOOD)
    assert roster.names() == []
    roster.promote("shift")
    assert roster.names() == ["shift"] and roster.drafts() == []
    assert "## shift (S)" in roster.page_path.read_text(encoding="utf-8")
    assert roster.verify() == []
    roster.withdraw("shift")
    assert roster.names() == [] and roster.drafts() == ["shift"]
    assert roster.verify() == [] and len(roster.chain.entries()) == 2


@pytest.mark.parametrize("body, reason", [
    ("    after['b'] += 1\n", "CONSERVATION"),
    ("    state['a'] = 0\n", "input left unchanged"),
    ("    import random\n    after = {'a': (x := random.random()), 'b': 10 - x}\n", "repeatable"),
    ("    after = None\n", "returns a state"),
    ("    1 / 0\n", "crashes: ZeroDivisionError"),
])
def test_bad_drafts_stay_in_the_sandbox(roster, body, reason):
    draft(roster, body)
    assert any(reason in text for ok, text in roster.trial("shift").checks if not ok)
    with pytest.raises(RosterError):
        roster.promote("shift")
    assert roster.names() == [] and roster.chain.entries() == []


def test_untouched_draft_is_not_ready(roster):
    roster.new("blank")
    assert not roster.trial("blank").passed


def test_trial_reports_states_the_kernel_would_refuse(roster):
    draft(roster, "    n = after['a']\n    after['a'] = max(0, n - 3)\n    after['b'] += 3\n")
    trial = roster.trial("shift")
    assert trial.passed
    assert any("break CONSERVATION" in note for note in trial.notes)


def test_edits_need_a_new_version_and_a_receipt(roster):
    draft(roster, GOOD)
    roster.promote("shift")
    path = roster.dir / "shift.py"
    path.write_text(path.read_text() + "# edited\n")
    assert roster.verify(check_page=False) == ["shift was edited without a receipt"]
    with pytest.raises(RosterError, match="raise the version"):
        roster.adopt("shift")
    info = roster.dir / "shift.json"
    info.write_text(info.read_text().replace("1.0.0", "1.0.1"))
    roster.adopt("shift")
    assert roster.verify() == []


def test_cannot_withdraw_an_operator_an_axiom_names(roster, monkeypatch):
    draft(roster, GOOD)
    roster.promote("shift")
    monkeypatch.setattr(roster.canon, "active", lambda: [{"id": "AX", "applies_to": ["shift"]}])
    with pytest.raises(RosterError, match="AX"):
        roster.withdraw("shift")


@pytest.mark.parametrize("name", ["../evil", "Bad", "class", ""])
def test_names_are_restricted(roster, name):
    with pytest.raises(RosterError):
        roster.new(name)


def test_cli(roster, capsys):
    draft(roster, GOOD)
    assert main(["try", "shift"], roster) == 0
    assert main(["try", "shift", "--state", '{"a": 1, "b": 0}'], roster) == 0
    assert main(["promote", "shift"], roster) == 0
    assert main(["promote", "shift"], roster) == 1
    assert "REFUSED" in capsys.readouterr().err
