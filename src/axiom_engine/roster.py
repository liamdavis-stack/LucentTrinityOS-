"""
Operator roster and development sandbox.

    sandbox/operators/NAME.{py,json}            drafts, unknown to the kernel
    src/axiom_engine/operators/NAME.{py,json}   the roster the kernel runs
    registry/operators.jsonl                    hash-chained receipts
    OPERATORS.md                                generated; the page to read

A draft joins the roster only when its trial passes. Drafts are ordinary
Python run on this machine: the sandbox keeps them out of the kernel, it is
not a security boundary.
"""

from __future__ import annotations

import copy
import json
import keyword
import random
import re
import sys
import types
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

from .chain import Chain, digest
from .injection import REPO_ROOT, Canon, judge
from .rules import is_state

TODO = "TODO"
STRESS_STATES = 200
_REQUIRED = ("id", "name", "symbol", "version", "layer", "category", "status", "contract", "forms")

_TEMPLATE = '''"""{name}: describe what it does to a state."""

from .base import OperatorResult


def {name}(state, **meta):
    after = {copy}
    # Change `after` here. Do not change `state`.
    return OperatorResult(state, after, "{name}", dict(meta))
'''
_MATRIX_TEMPLATE = '''"""{name}: describe the matrix."""


def {name}():
    return [[1 + 0j, 0j],
            [0j, 1 + 0j]]
'''


class RosterError(ValueError):
    """The roster change was refused."""


class Trial:
    def __init__(self) -> None:
        self.checks: List[Tuple[bool, str]] = []
        self.notes: List[str] = []

    def check(self, ok: bool, text: str) -> bool:
        self.checks.append((bool(ok), text))
        return bool(ok)

    @property
    def passed(self) -> bool:
        return bool(self.checks) and all(ok for ok, _ in self.checks)


def _after(result: Any) -> Any:
    return getattr(result, "after", result)


def _to_python(state: Any) -> Any:
    """Examples are JSON, where a complex amplitude is written [re, im]."""
    if isinstance(state, list):
        return [complex(*z) if isinstance(z, list) else z for z in state]
    return state


def _random_like(example: Any, rng: random.Random) -> Any:
    if isinstance(example, dict):
        top = 2 * max([v for v in example.values() if isinstance(v, (int, float))] or [1])
        return {k: rng.randint(0, int(top) or 1) for k in example}
    raw = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in example]
    size = sum(abs(z) ** 2 for z in raw) ** 0.5
    return [z / size for z in raw]


def _is_unitary(m: Any) -> bool:
    n = len(m)
    if not n or any(len(row) != n for row in m):
        return False
    return all(abs(sum(complex(m[k][i]).conjugate() * m[k][j] for k in range(n)) - (i == j)) < 1e-9
               for i in range(n) for j in range(n))


class Roster:
    def __init__(self, root: Optional[Path] = None) -> None:
        self.root = Path(root or REPO_ROOT)
        self.dir = self.root / "src" / "axiom_engine" / "operators"
        self.sandbox = self.root / "sandbox" / "operators"
        self.chain = Chain(self.root / "registry" / "operators.jsonl", "operator")
        self.page_path = self.root / "OPERATORS.md"
        self.canon = Canon(self.root)

    # --- reading ---------------------------------------------------------
    @staticmethod
    def _names(folder: Path) -> List[str]:
        return sorted(p.stem for p in folder.glob("*.py") if not p.stem.startswith("_"))

    def names(self) -> List[str]:
        return self._names(self.dir)

    def drafts(self) -> List[str]:
        return self._names(self.sandbox)

    def _home(self, name: str) -> Path:
        for folder in (self.sandbox, self.dir):
            if name in self._names(folder):
                return folder
        raise RosterError(f"no operator or draft named '{name}'")

    def info(self, name: str, folder: Optional[Path] = None) -> Dict[str, Any]:
        path = (folder or self._home(name)) / f"{name}.json"
        if not path.exists():
            raise RosterError(f"{name} has no {name}.json")
        return json.loads(path.read_text(encoding="utf-8"))

    def load(self, name: str, folder: Optional[Path] = None) -> Callable[..., Any]:
        path = (folder or self._home(name)) / f"{name}.py"
        # exec rather than importlib.util, which can be missing in iSH. The
        # package name lets drafts use `from .base import OperatorResult`.
        module = types.ModuleType(f"src.axiom_engine.operators._trial_{name}")
        module.__package__ = "src.axiom_engine.operators"
        module.__file__ = str(path)
        sys.modules[module.__name__] = module  # dataclasses look their module up
        exec(compile(path.read_text(encoding="utf-8"), str(path), "exec"), module.__dict__)
        fn = getattr(module, name, None)
        if not callable(fn):
            raise RosterError(f"{name}.py must define a function called {name}")
        return fn

    def probes(self) -> Dict[str, List[tuple]]:
        """Known-good transitions, used to test new axioms."""
        out: Dict[str, List[tuple]] = {}
        for name in self.names():
            info = self.info(name, self.dir)
            if "state" in info["forms"]:
                fn = self.load(name, self.dir)
                out[name] = []
                for example in map(_to_python, info["examples"]):
                    out[name].append((example, _after(fn(copy.deepcopy(example)))))
        return out

    # --- trial -----------------------------------------------------------
    def trial(self, name: str) -> Trial:
        t = Trial()
        folder = self._home(name)
        info = self.info(name, folder)
        missing = [k for k in _REQUIRED if not info.get(k) or info[k] == TODO]
        t.check(not missing, "description complete" if not missing
                else f"description is missing: {', '.join(missing)}")
        if info.get("name") != name:
            t.check(False, f"name in {name}.json must be {name}")
        try:
            fn = self.load(name, folder)
        except Exception as e:
            t.check(False, f"does not load: {e}")
            return t
        t.check(True, "loads")
        forms = info.get("forms") or []
        if not set(forms) <= {"state", "matrix"}:
            t.check(False, "forms may contain only state and matrix")
        if "matrix" in forms:
            try:
                t.check(_is_unitary(fn()), "matrix is unitary")
                t.check(fn() == fn(), "matrix is repeatable")
            except Exception as e:
                t.check(False, f"matrix form fails: {e}")
        if "state" in forms:
            self._trial_states(name, fn, info, t)
        return t

    def _trial_states(self, name: str, fn: Callable[..., Any], info: Dict[str, Any],
                      t: Trial) -> None:
        examples = [_to_python(x) for x in info.get("examples") or []]
        if not t.check(examples and all(x and is_state(x) for x in examples),
                       "has at least one example state"):
            return
        for i, example in enumerate(examples, 1):
            given = copy.deepcopy(example)
            try:
                after = _after(fn(given))
                again = _after(fn(copy.deepcopy(example)))
            except Exception as e:
                t.check(False, f"example {i} crashes: {type(e).__name__}: {e}")
                return
            t.check(given == example, f"example {i}: input left unchanged")
            t.check(is_state(after), f"example {i}: returns a state")
            t.check(after == again, f"example {i}: repeatable")
            for axiom_id, ok in judge(name, example, after, self.canon).items():
                t.check(ok, f"example {i}: {axiom_id}")
            if after == example:
                t.notes.append(f"example {i} comes out unchanged")
        rng = random.Random(0)
        refused: Dict[str, int] = {}
        crashed = 0
        for _ in range(STRESS_STATES):
            state = _random_like(examples[0], rng)
            try:
                after = _after(fn(copy.deepcopy(state)))
            except Exception:
                crashed += 1
                continue
            for axiom_id, ok in judge(name, state, after, self.canon).items():
                if not ok:
                    refused[axiom_id] = refused.get(axiom_id, 0) + 1
        # Not a failure: the kernel refuses these at run time. Worth knowing.
        t.notes.append(f"{STRESS_STATES} random states: {crashed} crashed, "
                       + (", ".join(f"{n} break {a}" for a, n in sorted(refused.items()))
                          or "none break an axiom"))

    # --- changes ---------------------------------------------------------
    def new(self, name: str, form: str = "state", example: Any = None) -> Path:
        if not re.fullmatch(r"[a-z][a-z0-9_]*", name) or keyword.iskeyword(name):
            raise RosterError("name must be lowercase letters, digits and underscores")
        if name in self.names() or name in self.drafts():
            raise RosterError(f"'{name}' already exists")
        example = {"a": 2, "b": 2} if example is None else example
        if not is_state(example):
            raise RosterError("the example must be a state: counts or a vector")
        info = {
            "id": "LTO." + "".join(w.capitalize() for w in name.split("_")) + ".v1",
            "name": name, "version": "1.0.0", "symbol": TODO, "layer": "axiom_engine",
            "category": TODO, "status": "draft", "kind": "operator", "dispatch_name": name,
            "entrypoint": f"src.axiom_engine.operators.{name}:{name}",
            "forms": [form], "contract": TODO, "symbolic": "",
            "examples": [example] if form == "state" else [],
        }
        self.sandbox.mkdir(parents=True, exist_ok=True)
        path = self.sandbox / f"{name}.py"
        template = _TEMPLATE if form == "state" else _MATRIX_TEMPLATE
        path.write_text(template.format(
            name=name, copy="dict(state)" if isinstance(example, dict) else "list(state)"),
            encoding="utf-8")
        self._write_info(path.with_suffix(".json"), info)
        return path

    @staticmethod
    def _write_info(path: Path, info: Dict[str, Any]) -> None:
        path.write_text(json.dumps(info, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    def _digest(self, name: str) -> str:
        return digest([(self.dir / f"{name}{ext}").read_text(encoding="utf-8")
                       if (self.dir / f"{name}{ext}").exists() else None for ext in (".py", ".json")])

    def _require_intact(self, adopting: str = "") -> None:
        problems = self.verify(check_page=False)
        if adopting:
            # Several operators may be waiting for a receipt; take them one by one.
            problems = [p for p in problems if not p.startswith(f"{adopting} ")
                        and not p.endswith("has no receipt")]
        if problems:
            raise RosterError("the roster is not intact: " + "; ".join(problems))

    def _seal(self, action: str, name: str) -> Dict[str, Any]:
        receipt = self.chain.append(action, name, self.info(name, self.dir)["version"],
                                    self._digest(name))
        self.page_path.write_text(self.render(), encoding="utf-8")
        return receipt

    def promote(self, name: str) -> Dict[str, Any]:
        """Move a draft into the roster after a passing trial."""
        if name not in self.drafts():
            raise RosterError(f"no draft named '{name}'")
        if name in self.names():
            raise RosterError(f"'{name}' is already on the roster")
        self._require_intact()
        if not self.trial(name).passed:
            raise RosterError(f"the trial of '{name}' fails; run ./operator try {name}")
        info = self.info(name, self.sandbox)
        info["status"] = "canonical"
        self._write_info(self.dir / f"{name}.json", info)
        (self.sandbox / f"{name}.py").replace(self.dir / f"{name}.py")
        (self.sandbox / f"{name}.json").unlink()
        return self._seal("promote", name)

    def adopt(self, name: str) -> Dict[str, Any]:
        """Give a receipt to an operator already in the roster folder, or to
        one changed there. A changed operator needs a new version."""
        if name not in self.names():
            raise RosterError(f"no roster operator named '{name}'")
        if name in self.drafts():
            raise RosterError(f"a draft also named '{name}' is in the sandbox")
        self._require_intact(adopting=name)
        past = [e for e in self.chain.entries() if e["operator"] == name and e["digest"]]
        if past and past[-1]["digest"] == self._digest(name):
            raise RosterError(f"'{name}' already has a current receipt")
        if past and past[-1]["version"] == self.info(name, self.dir)["version"]:
            raise RosterError(f"raise the version in {name}.json first")
        if not self.trial(name).passed:
            raise RosterError(f"the trial of '{name}' fails; run ./operator try {name}")
        return self._seal("adopt", name)

    def withdraw(self, name: str) -> Dict[str, Any]:
        """Move a roster operator back to the sandbox."""
        if name not in self.names():
            raise RosterError(f"no roster operator named '{name}'")
        if name == "base":
            raise RosterError("'base' defines OperatorResult, which the others need")
        users = [a["id"] for a in self.canon.active() if name in a["applies_to"]]
        if users:
            raise RosterError(f"active axioms name '{name}': {', '.join(users)}")
        self._require_intact()
        info = self.info(name, self.dir)
        info["status"] = "draft"
        self.sandbox.mkdir(parents=True, exist_ok=True)
        self._write_info(self.sandbox / f"{name}.json", info)
        (self.dir / f"{name}.py").replace(self.sandbox / f"{name}.py")
        (self.dir / f"{name}.json").unlink()
        receipt = self.chain.append("withdraw", name, info["version"], "")
        self.page_path.write_text(self.render(), encoding="utf-8")
        return receipt

    # --- integrity and publishing ------------------------------------------
    def verify(self, check_page: bool = True) -> List[str]:
        problems = self.chain.verify({n: self._digest(n) for n in self.names()})
        if check_page:
            page = self.page_path.read_text(encoding="utf-8") if self.page_path.exists() else ""
            if page != self.render():
                problems.append("OPERATORS.md is out of date; run ./operator render")
        return problems

    def render(self) -> str:
        names = self.names()
        lines = [
            "# Operator roster", "",
            "Generated from `src/axiom_engine/operators/` by `./operator`. Do not edit by hand.", "",
            f"Operators: {len(names)}. Ledger receipts: {len(self.chain.entries())}. "
            f"Head: `{self.chain.head()}`.", "",
            "- **Contract** is the mathematical definition. It is what the code does.",
            "- **Symbolic** text is metadata. It never changes what an operator does.", "",
        ]
        for name in names:
            path = self.dir / f"{name}.json"
            if not path.exists():
                lines += [f"## {name}", "", "No description yet.", ""]
                continue
            info = self.info(name, self.dir)
            lines += [f"## {name} ({info['symbol']})", "", info["contract"], "",
                      f"- Version: {info['version']}", f"- Forms: {', '.join(info['forms'])}"]
            if info.get("symbolic"):
                lines.append(f"- Symbolic: {info['symbolic']}")
            lines.append("")
        return "\n".join(lines)
