"""
Axiom injection engine.

Canon layout (plain files, so any reader of the repository can use them):
    axioms/canon/<ID>.json   one axiom each, the source of truth
    axioms/ledger.jsonl      append-only, hash-chained receipts
    AXIOMS.md                generated from the canon; the page to read

A candidate passes the Lucent Circuit before it is registered:
    Gate A  structure   fields are well-formed and the rule is valid
    Gate B  coherence   the rule agrees with its own examples and with the
                        known-good behaviour of the operators it governs
    Gate C  comparison  it does not duplicate an active axiom

Limit: statements are prose. The engine cannot tell whether two statements
contradict each other; only rules are machine-checked.
"""

from __future__ import annotations

import copy
import hashlib
import json
import re
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from .rules import RuleError, compile_rule, is_state

REPO_ROOT = Path(__file__).resolve().parents[2]
_ID = re.compile(r"[A-Z0-9]+(-[A-Z0-9]+)*")
_TEXT = ("title", "statement", "rule", "symbolic")
_FIELDS = {"id", "version", "status", "applies_to", "holds", "breaks", *_TEXT}


class AxiomRejected(ValueError):
    """A candidate failed a gate."""

    def __init__(self, gate: str, reason: str) -> None:
        super().__init__(f"Gate {gate}: {reason}")
        self.gate = gate


class AxiomViolation(RuntimeError):
    """An operator result broke one or more active axioms."""


def _probes() -> Dict[str, tuple]:
    """Known-good (before, after) pair for every operator that maps states."""
    from .operators.base import base
    from .operators.omega_delta import omega_delta
    from .operators.theta_entanglement_exchange import theta_entanglement_exchange
    from .operators.xi_gamma import xi_gamma

    counts = {"000": 256, "111": 256}
    psi = [0.5, 0.5j, 0, 0.5, 0.5] + [0] * 11
    out = {}
    for name, fn, state in (("base", base, counts), ("omega_delta", omega_delta, counts),
                            ("theta_entanglement_exchange", theta_entanglement_exchange, psi),
                            ("xi_gamma", xi_gamma, counts)):
        result = fn(copy.deepcopy(state))
        out[name] = (state, getattr(result, "after", result))
    return out


def _digest(obj: Any) -> str:
    text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _norm(text: str) -> str:
    return " ".join(re.sub(r"[^\w\s]", " ", text.lower()).split())


def governs(axiom: Dict[str, Any], operator: str) -> bool:
    return "*" in axiom["applies_to"] or operator in axiom["applies_to"]


class Canon:
    def __init__(self, root: Optional[Path] = None) -> None:
        self.root = Path(root or REPO_ROOT)
        self.dir = self.root / "axioms" / "canon"
        self.ledger_path = self.root / "axioms" / "ledger.jsonl"
        self.page_path = self.root / "AXIOMS.md"

    # --- reading ---------------------------------------------------------
    def all(self) -> List[Dict[str, Any]]:
        return [json.loads(p.read_text(encoding="utf-8")) for p in sorted(self.dir.glob("*.json"))]

    def active(self) -> List[Dict[str, Any]]:
        return [a for a in self.all() if a["status"] == "active"]

    def get(self, axiom_id: str) -> Dict[str, Any]:
        for a in self.all():
            if a["id"] == axiom_id:
                return a
        raise KeyError(f"no axiom '{axiom_id}' in the canon")

    def ledger(self) -> List[Dict[str, Any]]:
        if not self.ledger_path.exists():
            return []
        return [json.loads(x) for x in self.ledger_path.read_text(encoding="utf-8").splitlines() if x]

    # --- gates -----------------------------------------------------------
    def examine(self, candidate: Dict[str, Any], replacing: bool = False) -> Dict[str, Any]:
        """Run gates A-C. Return the normalized axiom or raise AxiomRejected."""
        # Gate A: structure
        if not isinstance(candidate, dict):
            raise AxiomRejected("A", "an axiom must be a JSON object")
        unknown = set(candidate) - _FIELDS
        if unknown:
            raise AxiomRejected("A", f"unknown fields: {', '.join(sorted(unknown))}")
        ax: Dict[str, Any] = {"id": candidate.get("id", ""), "version": candidate.get("version", 1),
                              "status": "active"}
        for field in _TEXT:
            value = candidate.get(field) or ""
            if not isinstance(value, str):
                raise AxiomRejected("A", f"{field} must be text")
            # One line each: AXIOMS.md is generated from these.
            ax[field] = " ".join(value.split())
        if not isinstance(ax["id"], str) or not _ID.fullmatch(ax["id"]):
            raise AxiomRejected("A", "id must be capitals, digits and single hyphens, e.g. RC-A1")
        for field in ("title", "statement"):
            if not ax[field]:
                raise AxiomRejected("A", f"{field} is required")

        probes = _probes()
        for field, default in (("applies_to", ["*"]), ("holds", []), ("breaks", [])):
            ax[field] = candidate.get(field) or default
            if not isinstance(ax[field], list):
                raise AxiomRejected("A", f"{field} must be a list")
        bad = [o for o in ax["applies_to"] if o != "*" and o not in probes]
        if bad:
            raise AxiomRejected("A", f"applies_to has unknown operators {bad}. "
                                     f"Use * or: {', '.join(probes)}")
        for pair in ax["holds"] + ax["breaks"]:
            if not (isinstance(pair, list) and len(pair) == 2 and all(map(is_state, pair))):
                raise AxiomRejected("A", "each example must be [before, after], both states")

        # Gate B: coherence
        if ax["rule"]:
            try:
                predicate = compile_rule(ax["rule"])
            except RuleError as e:
                raise AxiomRejected("A", str(e)) from e
            if not ax["holds"] or not ax["breaks"]:
                raise AxiomRejected("B", "a rule needs at least one example that holds and one "
                                         "that breaks, or nothing shows it can fail")

            def run(before: Any, after: Any, label: str) -> bool:
                try:
                    return predicate(before, after)
                except Exception as e:
                    raise AxiomRejected("B", f"rule failed on {label}: {e}") from e

            for before, after in ax["holds"]:
                if not run(before, after, "a holds example"):
                    raise AxiomRejected("B", f"rule is false for holds example {before} -> {after}")
            for before, after in ax["breaks"]:
                if run(before, after, "a breaks example"):
                    raise AxiomRejected("B", f"rule is true for breaks example {before} -> {after}")
            for name, (before, after) in probes.items():
                if governs(ax, name) and not run(before, after, name):
                    raise AxiomRejected("B", f"rule forbids normal behaviour of operator '{name}'. "
                                             "Change the rule or narrow applies_to")
        elif ax["holds"] or ax["breaks"]:
            raise AxiomRejected("B", "examples were given without a rule to test them against")

        # Gate C: comparison
        for other in self.all():
            if other["id"] == ax["id"]:
                if not replacing:
                    raise AxiomRejected("C", f"{ax['id']} already exists; amend it instead")
                continue
            if other["status"] != "active":
                continue
            if _norm(other["statement"]) == _norm(ax["statement"]):
                raise AxiomRejected("C", f"same statement as {other['id']}")
            if ax["rule"] and ax["rule"] == other["rule"] and ax["applies_to"] == other["applies_to"]:
                raise AxiomRejected("C", f"same rule as {other['id']}")
        return ax

    # --- writing ---------------------------------------------------------
    def inject(self, candidate: Dict[str, Any]) -> Dict[str, Any]:
        return self._register("inject", self.examine({**candidate, "version": 1})
                              if isinstance(candidate, dict) else self.examine(candidate))

    def amend(self, axiom_id: str, changes: Dict[str, Any]) -> Dict[str, Any]:
        old = self.get(axiom_id)
        if changes.get("id", axiom_id) != axiom_id:
            raise AxiomRejected("A", "an amendment cannot change the id")
        new = self.examine({**old, **changes, "version": old["version"] + 1}, replacing=True)
        return self._register("amend", new)

    def retire(self, axiom_id: str) -> Dict[str, Any]:
        old = self.get(axiom_id)
        if old["status"] == "retired":
            raise AxiomRejected("C", f"{axiom_id} is already retired")
        return self._register("retire", {**old, "version": old["version"] + 1, "status": "retired"})

    def _register(self, action: str, ax: Dict[str, Any]) -> Dict[str, Any]:
        problems = self.verify(check_page=False)
        if problems:
            raise AxiomRejected("C", "the canon is not intact: " + "; ".join(problems))
        entries = self.ledger()
        receipt = {
            "seq": len(entries) + 1,
            "ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "action": action, "axiom": ax["id"], "version": ax["version"],
            "digest": _digest(ax),
            "prev": entries[-1]["hash"] if entries else "",
        }
        receipt["hash"] = _digest(receipt)
        self.dir.mkdir(parents=True, exist_ok=True)
        (self.dir / f"{ax['id']}.json").write_text(
            json.dumps(ax, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        with self.ledger_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(receipt, ensure_ascii=False) + "\n")
        self.page_path.write_text(self.render(), encoding="utf-8")
        return receipt

    # --- integrity and publishing ------------------------------------------
    def verify(self, check_page: bool = True) -> List[str]:
        """Return every mismatch between the ledger, the canon and AXIOMS.md."""
        problems: List[str] = []
        prev, latest = "", {}
        for i, entry in enumerate(self.ledger(), 1):
            body = {k: v for k, v in entry.items() if k != "hash"}
            if entry["seq"] != i or entry["prev"] != prev or entry["hash"] != _digest(body):
                problems.append(f"ledger receipt {i} is broken")
            prev = entry["hash"]
            latest[entry["axiom"]] = entry["digest"]
        found = {a["id"]: _digest(a) for a in self.all()}
        for axiom_id in sorted(set(found) | set(latest)):
            if axiom_id not in latest:
                problems.append(f"{axiom_id} has no receipt")
            elif axiom_id not in found:
                problems.append(f"{axiom_id} has a receipt but no file")
            elif found[axiom_id] != latest[axiom_id]:
                problems.append(f"{axiom_id} was edited without a receipt")
        if check_page:
            page = self.page_path.read_text(encoding="utf-8") if self.page_path.exists() else ""
            if page != self.render():
                problems.append("AXIOMS.md is out of date; run ./axiom render")
        return problems

    def render(self) -> str:
        active = self.active()
        entries = self.ledger()
        lines = [
            "# Axiom canon", "",
            "Generated from `axioms/canon/` by `./axiom`. Do not edit by hand.", "",
            f"Active axioms: {len(active)}. Ledger receipts: {len(entries)}. "
            f"Head: `{entries[-1]['hash'][:12] if entries else 'none'}`.", "",
            "- **Enforced** axioms have a rule. The kernel checks it on every state-changing "
            "operator run and refuses a result that breaks it.",
            "- **Guidance** axioms are statements only. Nothing checks them automatically; "
            "apply them by judgment and say so.",
            "- **Symbolic** text is metadata. It never changes what a rule does.", "",
        ]
        for a in active:
            lines += [f"## {a['id']}: {a['title']}", "", a["statement"], "",
                      f"- Type: {'enforced' if a['rule'] else 'guidance'}",
                      f"- Version: {a['version']}"]
            if a["rule"]:
                scope = "all operators" if "*" in a["applies_to"] else ", ".join(a["applies_to"])
                lines += [f"- Applies to: {scope}", f"- Rule: `{a['rule']}`"]
            if a["symbolic"]:
                lines.append(f"- Symbolic: {a['symbolic']}")
            lines.append("")
        retired = [a["id"] for a in self.all() if a["status"] == "retired"]
        if retired:
            lines += ["## Retired", "", "No longer in force: " + ", ".join(retired) + ".", ""]
        return "\n".join(lines)


def judge(operator: str, before: Any, after: Any, canon: Optional[Canon] = None) -> Dict[str, bool]:
    """Check one transition. Return {axiom id: passed} for each axiom that applies."""
    verdicts: Dict[str, bool] = {}
    for ax in (canon or Canon()).active():
        if ax["rule"] and governs(ax, operator):
            try:
                verdicts[ax["id"]] = compile_rule(ax["rule"])(before, after)
            except Exception:
                verdicts[ax["id"]] = False  # a rule that cannot decide does not pass
    return verdicts


def run_governed(operator: str, fn: Callable[..., Any], *args: Any,
                 canon: Optional[Canon] = None,
                 on_verdict: Optional[Callable[[Dict[str, bool]], None]] = None,
                 **kwargs: Any) -> Any:
    """Call fn and refuse its result if it breaks an active axiom.

    Calls that take no state, such as cross() returning a matrix, are not
    transitions, so no axiom applies and the verdict is empty.
    """
    source = args[0] if args else kwargs.get("state")
    before = copy.deepcopy(source)
    result = fn(*args, **kwargs)
    after = getattr(result, "after", result)
    verdicts = judge(operator, before, after, canon) if is_state(before) else {}
    if on_verdict:
        on_verdict(verdicts)
    broken = [i for i, ok in verdicts.items() if not ok]
    if broken:
        raise AxiomViolation(f"operator '{operator}' breaks {', '.join(broken)}")
    return result
