import json
import shutil
import sqlite3
import subprocess
import sys

import pytest

from src.axiom_engine.injection import REPO_ROOT, Canon


def _run(root, script, keys):
    return subprocess.run([sys.executable, "-B", str(root / "lucentghost" / script)], input=keys,
                          cwd=root.parent, capture_output=True, text=True, timeout=60)


@pytest.fixture
def root(tmp_path):
    for part in ("lucentghost", "src", "axioms", "registry"):
        shutil.copytree(REPO_ROOT / part, tmp_path / "repo" / part)
    return tmp_path / "repo"


def test_menu_opens_temple_and_hillgen(root):
    done = _run(root, "lucentghost_v0_2.py", "7\n1\n7\nq\n4\n3\n\nq\n0\n")
    assert done.returncode == 0, done.stderr
    assert "TEMPLEBUILDERPLUS OUTPUT" in done.stdout
    assert "HILLGENPRO" in done.stdout and "Accepted" in done.stdout


def test_menu_names_a_missing_file(root):
    (root / "lucentghost" / "lucent_operators.py").unlink()
    done = _run(root, "lucentghost_v0_2.py", "4\n0\n")
    assert done.returncode == 0, done.stderr
    assert "'lucent_operators' is not in this repository" in done.stdout


def test_hillgen_receipt(root):
    folder = root / "lucentghost" / "receipts"
    before = set(folder.iterdir())
    done = _run(root, "hillgenpro.py", "4\n2\ns\nq\n")
    assert done.returncode == 0, done.stderr
    (saved,) = set(folder.iterdir()) - before
    receipt = json.loads(saved.read_text())
    assert receipt["circuit"]["accepted"] and receipt["orthogonality"]["orthonormal"]
    assert [b["vectors_in_block"] for b in receipt["direct_sum_blocks"]] == [2, 2]
    assert receipt["governance"]["axioms_in_force"] == [a["id"] for a in Canon(root).active()]


def test_temple_receipt_records_the_axioms_in_force(root):
    saves = root / "lucentghost" / "saves"
    before = set(saves.iterdir())
    done = _run(root, "templebuilderplus.py", "1\n7\ns\nq\n")
    assert done.returncode == 0, done.stderr
    (new,) = set(saves.iterdir()) - before
    stamp = json.loads(new.read_text())["governance"]
    assert stamp["axioms_in_force"] == [a["id"] for a in Canon(root).active()]
    assert stamp["transitions"] == []


def test_glassbit_runs_governed_circuits(root):
    keys = "3\n4\n\nH 0\nCNOT 0 1\nCNOT 1 2\nCNOT 2 3\nOP theta_entanglement_exchange\n\n0\n"
    done = _run(root, "lucentghost_v0_2.py", "8\n" + keys + "0\n")
    assert done.returncode == 0, done.stderr
    receipt = json.loads(done.stdout[done.stdout.index("{\n"):done.stdout.index("\n}") + 2])
    assert receipt["fidelity_to_ghz_same_n"] == 1.0
    checks = receipt["governance"]["transitions"]
    assert [c["operator"] for c in checks] == ["hadamard"] + ["cnot"] * 3 + ["theta_entanglement_exchange"]
    assert all(all(c["axioms"].values()) and c["axioms"] for c in checks)


def test_a_new_axiom_governs_glassbit(root):
    Canon(root).inject({
        "id": "SHARE", "title": "Share", "applies_to": ["cnot"],
        "statement": "No part holds more than seven tenths of the weight.",
        "rule": "max(values(after)) <= 0.7 * total(after)",
        "holds": [[[1, 0], [0.6, 0.8]]], "breaks": [[[1, 0], [0, 1]]],
    })
    done = _run(root, "lucentghost_v0_2.py", "8\n3\n2\n\nX 0\nCNOT 0 1\n\n0\n0\n")
    assert done.returncode == 0, done.stderr
    assert "Refused: operator 'cnot' breaks SHARE. State unchanged." in done.stdout
    assert '"10": 1.0' in done.stdout


@pytest.mark.parametrize("label, value", [
    ("yes", 1), ("no", 2), ("maybe", 3), ("not_likely", 4), ("likely", 5), ("unable", 6), ("empty", 7)])
def test_7vel_verdicts_match_the_readme_numbering(label, value):
    done = subprocess.run([sys.executable, "-B", str(REPO_ROOT / "lucentghost/bin/7vel"), label, "why"],
                          capture_output=True, text=True, timeout=30)
    assert done.returncode == 0, done.stderr
    verdict = json.loads(done.stdout)["verdict"]
    assert verdict == {"value": value, "label": label.upper(), "reason": "why", "basis": "evidence"}


def test_7vel_formats_stdin_and_invalid_verdicts():
    def run(*args, text=""):
        return subprocess.run([sys.executable, "-B", str(REPO_ROOT / "lucentghost/bin/7vel"), *args],
                              input=text, capture_output=True, text=True, timeout=30)
    assert "verdict: LIKELY (5) basis=inference" in run("likely", "--basis", "inference", "--out", "lucent").stdout
    assert json.loads(run("yes", "-", "--compact", text="piped\n").stdout)["verdict"]["reason"] == "piped"
    bad = run("perhaps")
    assert bad.returncode == 1 and json.loads(bad.stdout)["payload"]["error"] == "invalid_verdict"


def test_v0_2_menu_has_no_placeholders(root):
    done = _run(root, "lucentghost_v0_2.py", "1\n2\n3\n5\n6\n1\nhello\nexit\n0\n")
    assert done.returncode == 0, done.stderr
    for text in ("777 CHALLENGE", "21 secrets", "WAD LIST", "ANATHEMA", "hath been received: hello"):
        assert text in done.stdout
    assert "placeholder" not in done.stdout


def test_v0_1_menu_runs_from_any_folder(root):
    done = _run(root, "lucentghost.py", "1\n\n4\n\n7\n1\n7\nq\n0\n")
    assert done.returncode == 0, done.stderr
    assert "Receipt written:" in done.stdout and "TEMPLEBUILDERPLUS OUTPUT" in done.stdout


def test_lucentc_runs_7vel(root):
    done = _run(root, "bin/lucentc", "7vel likely strong evidence\n:exit\n")
    assert done.returncode == 0, done.stderr
    assert "verdict: LIKELY (5)" in done.stdout and "reason : strong evidence" in done.stdout


def test_map_list_survives_restarts(root):
    def maps(sql="SELECT wad_name FROM maps"):
        conn = sqlite3.connect(root / "lucentghost" / "lucentghost.db")
        with conn:
            rows = conn.execute(sql).fetchall()
        conn.close()
        return rows
    assert _run(root, "lucentghost.py", "0\n").returncode == 0
    assert len(maps()) == 14
    maps("DELETE FROM maps WHERE wad_name = 'Valiant'")
    maps("INSERT INTO maps (wad_name, map_code, map_name, est_min, difficulty, secrets, blind_friendly)"
         " VALUES ('My WAD', 'MAP01', 'Mine', 5, 1, 1, 1)")
    done = _run(root, "lucentghost_v0_2.py", "3\n0\n")
    assert done.returncode == 0, done.stderr
    assert "My WAD" in done.stdout and "Valiant" not in done.stdout
    maps("DELETE FROM maps")
    assert _run(root, "lucentghost.py", "0\n").returncode == 0
    assert maps() == []
