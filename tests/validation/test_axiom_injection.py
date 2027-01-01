import json

import pytest

from os_stack.kernel import KernelPanic, TrinityKernel
from src.axiom_engine.cli import main
from src.axiom_engine.injection import AxiomRejected, AxiomViolation, Canon, run_governed
from src.axiom_engine.rules import RuleError, compile_rule

GROWTH = {
    "id": "NO-GROWTH", "title": "No growth", "statement": "The total never increases.",
    "rule": "total(after) <= total(before)",
    "holds": [[{"a": 2}, {"a": 1}]], "breaks": [[{"a": 1}, {"a": 2}]],
}


@pytest.fixture
def canon(tmp_path):
    return Canon(tmp_path)


def test_repository_canon_is_intact():
    assert Canon().verify() == []


def test_injected_axiom_is_enforced_and_published(canon):
    grow = lambda state: {"a": state["a"] + 1}  # noqa: E731
    assert run_governed("base", grow, {"a": 1}, canon=canon) == {"a": 2}
    canon.inject(GROWTH)
    with pytest.raises(AxiomViolation, match="NO-GROWTH"):
        run_governed("base", grow, {"a": 1}, canon=canon)
    assert "NO-GROWTH" in canon.page_path.read_text(encoding="utf-8")
    assert canon.verify() == []


def test_guidance_axiom_needs_no_rule(canon):
    canon.inject({"id": "G-1", "title": "T", "statement": "Judge with care."})
    assert "Type: guidance" in canon.page_path.read_text(encoding="utf-8")


@pytest.mark.parametrize("change, gate", [
    ({"id": "../evil"}, "A"),
    ({"statement": ""}, "A"),
    ({"nonsense": 1}, "A"),
    ({"applies_to": ["nope"]}, "A"),
    ({"rule": "total(after) <="}, "A"),
    ({"breaks": []}, "B"),
    ({"holds": [[{"a": 1}, {"a": 2}]]}, "B"),
    ({"breaks": [[{"a": 2}, {"a": 1}]]}, "B"),
    # xi_gamma lowers "000" in normal use
    ({"rule": "value(after, '000') >= value(before, '000')",
      "holds": [[{"000": 1}, {"000": 1}]], "breaks": [[{"000": 1}, {"000": 0}]]}, "B"),
])
def test_gates_reject_and_save_nothing(canon, change, gate):
    with pytest.raises(AxiomRejected) as e:
        canon.inject({**GROWTH, **change})
    assert e.value.gate == gate
    assert canon.all() == [] and canon.ledger() == []


def test_duplicates_are_rejected(canon):
    canon.inject(GROWTH)
    for change in ({}, {"id": "B-1", "statement": "the total NEVER increases"},
                   {"id": "B-2", "statement": "Different words."}):
        with pytest.raises(AxiomRejected) as e:
            canon.inject({**GROWTH, **change})
        assert e.value.gate == "C"


def test_amend_and_retire_keep_receipts(canon):
    canon.inject(GROWTH)
    canon.amend("NO-GROWTH", {"title": "Renamed"})
    assert canon.get("NO-GROWTH")["version"] == 2
    canon.retire("NO-GROWTH")
    assert canon.active() == [] and len(canon.ledger()) == 3
    assert canon.verify() == []


def test_hand_edit_is_detected_and_blocks_injection(canon):
    canon.inject(GROWTH)
    path = canon.dir / "NO-GROWTH.json"
    path.write_text(path.read_text().replace("No growth", "Hacked"))
    assert "NO-GROWTH was edited without a receipt" in canon.verify()
    with pytest.raises(AxiomRejected):
        canon.inject({"id": "G-1", "title": "T", "statement": "S"})


@pytest.mark.parametrize("rule", [
    "__import__('os').system('true')", "before.__class__", "open('x')", "before[0]",
    "(lambda: after)()", "9 ** 9 ** 9 > total(after)", "True", "[x for x in keys(after)]",
])
def test_rules_cannot_run_arbitrary_code(rule):
    with pytest.raises(RuleError):
        compile_rule(rule)


def test_kernel_refuses_violation_and_records_it(tmp_path):
    kernel = TrinityKernel()
    kernel.ledger_path = tmp_path / "ledger.log"
    good = kernel.dispatch_operator("xi_gamma", {"000": 256, "111": 256})
    assert good.after == {"000": 240, "111": 272}
    # Clamping at zero would create weight from nothing; so would an empty state.
    for state in ({"000": 1, "111": 0}, {}):
        with pytest.raises(KernelPanic, match="CONSERVATION"):
            kernel.dispatch_operator("xi_gamma", state)
    last = json.loads(kernel.ledger_path.read_text(encoding="utf-8").splitlines()[-1])
    assert last["axioms"] == {"CONSERVATION": False, "CONTINUITY": True}


def test_kernel_handles_matrices_and_complex_vectors(tmp_path):
    kernel = TrinityKernel()
    kernel.ledger_path = tmp_path / "ledger.log"
    assert len(kernel.dispatch_operator("cross")) == 8
    kernel.dispatch_operator("theta_entanglement_exchange", [1j] + [0] * 15)
    assert kernel.status()["canon_problems"] == []


def test_cli_round_trip(canon, tmp_path, capsys):
    f = tmp_path / "ax.json"
    f.write_text(json.dumps(GROWTH))
    assert main(["inject", "--file", str(f), "--dry-run"], canon) == 0
    assert canon.all() == []
    assert main(["inject", "--file", str(f)], canon) == 0
    assert main(["check", "base", '{"a": 1}', '{"a": 2}'], canon) == 1
    assert main(["inject", "--file", str(f)], canon) == 1
    assert "REJECTED at Gate C" in capsys.readouterr().err
