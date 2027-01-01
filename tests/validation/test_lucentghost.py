import shutil
import subprocess
import sys

from src.axiom_engine.injection import REPO_ROOT


def _run(folder, script, keys):
    return subprocess.run([sys.executable, script], input=keys, cwd=folder.parent,
                          capture_output=True, text=True, timeout=30)


def test_lucentghost_runs_from_any_location(tmp_path):
    ghost = tmp_path / "lucentghost"
    shutil.copytree(REPO_ROOT / "lucentghost", ghost)
    before = set((ghost / "saves").iterdir())

    menu = _run(ghost, "lucentghost/lucentghost_v0_2.py", "0\n")
    assert menu.returncode == 0 and "Exiting LucentGhost." in menu.stdout

    temple = _run(ghost, "lucentghost/templebuilderplus.py", "1\n7\ns\nq\n")
    assert temple.returncode == 0, temple.stdout + temple.stderr
    assert len(set((ghost / "saves").iterdir()) - before) == 1
