import json
import shutil

import pytest

from os_stack.kernel import KernelPanic, TrinityKernel
from src.axiom_engine.cli import main
from src.axiom_engine.injection import REPO_ROOT, judge


def test_unified_system(tmp_path):
    """Every layer as one system, on a copy of the real canon."""
    shutil.copytree(REPO_ROOT / "axioms", tmp_path / "axioms")
    shutil.copy(REPO_ROOT / "AXIOMS.md", tmp_path)
    kernel = TrinityKernel(tmp_path)
    canon = kernel.axioms
    page = lambda: canon.page_path.read_text(encoding="utf-8")  # noqa: E731
    receipts = lambda: [json.loads(x) for x in  # noqa: E731
                        kernel.ledger_path.read_text(encoding="utf-8").splitlines()]
    start = len(canon.ledger())

    # 1. The kernel boots on an intact canon.
    assert kernel.boot()["status"] == "ok"
    assert kernel.status()["canon_problems"] == []
    assert {"CONSERVATION", "CONTINUITY"} <= set(kernel.status()["axioms"])

    # 2. Counts flow through three operators; a vector flows through two.
    state = kernel.dispatch_operator("base", {"000": 20, "111": 20}).after
    state = kernel.dispatch_operator("omega_delta", state)
    state = kernel.dispatch_operator("xi_gamma", state).after
    assert (state["000"], state["111"], state["op"]) == (4, 36, "ΩΔ")

    psi = [0.6, 0.8j] + [0] * 14
    psi = kernel.dispatch_operator("theta_entanglement_exchange", psi).after
    matrix = kernel.dispatch_operator("cross")
    ket = [0.6, 0.8j] + [0] * 6
    turned = [sum(m * z for m, z in zip(row, ket)) for row in matrix]
    assert turned != ket and all(judge("cross", ket, turned, canon).values())

    # 3. A new axiom changes what the running kernel allows, with no restart.
    small = {"000": 300, "111": 0}
    kernel.dispatch_operator("xi_gamma", small)
    assert main(["inject", "CEILING", "--title", "Ceiling",
                 "--statement", "No part of a state exceeds 280.",
                 "--rule", "max(values(after)) <= 280", "--applies-to", "xi_gamma",
                 "--holds", '[{"a": 1}, {"a": 280}]',
                 "--breaks", '[{"a": 1}, {"a": 281}]'], canon) == 0
    assert "CEILING" in page()
    with pytest.raises(KernelPanic, match="CEILING"):
        kernel.dispatch_operator("xi_gamma", small)
    assert receipts()[-1]["axioms"]["CEILING"] is False

    # 4. The original axioms still hold alongside it.
    with pytest.raises(KernelPanic, match="CONSERVATION"):
        kernel.dispatch_operator("xi_gamma", state)

    # 5. Retiring it restores the earlier behaviour and keeps the history.
    assert main(["retire", "CEILING"], canon) == 0
    assert kernel.dispatch_operator("xi_gamma", small).after["000"] == 284
    assert "CEILING" not in receipts()[-1]["axioms"]
    assert len(canon.ledger()) == start + 2
    assert main(["verify"], canon) == 0

    # 6. One receipt per dispatch, refusals included.
    assert len(receipts()) == 9
