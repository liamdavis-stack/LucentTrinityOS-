import ast
import subprocess
import sys

import pytest

DAMAGED = {"ltos_christos_quantum_kernel.py", "bootstrap_lucentghost.py"}


@pytest.fixture
def folder(request):
    return request.config.rootpath / "recovered"


def test_recovered_programs_parse(folder):
    checked = 0
    for path in folder.rglob("*"):
        if not path.is_file() or path.name in DAMAGED:
            continue
        text = path.read_text(encoding="utf-8")
        if path.suffix == ".py" or text.startswith("#!/usr/bin/env python3"):
            ast.parse(text, str(path))
            checked += 1
    assert checked > 25


def test_repaired_repl_runs_each_line_once(folder):
    done = subprocess.run(
        [sys.executable, str(folder / "lucent_repl.py")], text=True, capture_output=True,
        input="x = []\nx.append(1)\nlen(x)\n1/0\n:quit\n", timeout=30)
    assert ">>> 1\n" in done.stdout and "ZeroDivisionError" in done.stderr


def test_repaired_erss_runs(folder):
    done = subprocess.run([sys.executable, str(folder / "lucent_erss_v01.py")],
                          text=True, capture_output=True, timeout=30)
    assert done.returncode == 0 and "BOSS1111 preserved Agent I." in done.stdout


def test_recovered_circuits_run(folder):
    pytest.importorskip("qiskit")
    for path in sorted((folder / "qiskit_display").glob("*.py")):
        scope = {"print": lambda *a: None}
        exec(compile(path.read_text(encoding="utf-8"), str(path), "exec"), scope)
        assert scope["qc"].num_qubits >= 2


def test_early_platform_runs(folder):
    done = subprocess.run(
        [sys.executable, "-W", "ignore", str(folder / "early_lucent" / "intelligence_platform.py")],
        text=True, capture_output=True, timeout=30, encoding="utf-8")
    assert done.returncode == 0, done.stderr
    assert "144 operators loaded" in done.stdout and "4 conjectures generated" in done.stdout


def test_early_proof_system_reports_its_failures(folder):
    done = subprocess.run(
        [sys.executable, "-W", "ignore", str(folder / "early_lucent" / "proof_system_v4.py")],
        text=True, capture_output=True, timeout=30, encoding="utf-8")
    assert done.returncode == 0, done.stderr
    assert "[1] Functor: ✗" in done.stdout and "Generated 4 conjectures" in done.stdout


def test_compiled_core_runs_and_rejects_its_permutation(request):
    pytest.importorskip("numpy")
    done = subprocess.run(
        [sys.executable, str(request.config.rootpath / "LTOS_Compiled_Core_Enhanced.py")],
        text=True, capture_output=True, timeout=60, encoding="utf-8")
    assert done.returncode == 0, done.stderr
    assert "Initial state norm: 1.000000" in done.stdout
    assert "M24 generator 0 valid: False" in done.stdout
