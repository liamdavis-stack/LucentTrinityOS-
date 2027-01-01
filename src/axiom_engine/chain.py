"""Append-only, hash-chained receipts, shared by the axiom canon and operator roster."""

from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path
from typing import Any, Dict, List


def digest(obj: Any) -> str:
    text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


class Chain:
    def __init__(self, path: Path, subject: str) -> None:
        self.path = path
        self.subject = subject  # receipt field naming the item, e.g. "axiom"

    def entries(self) -> List[Dict[str, Any]]:
        if not self.path.exists():
            return []
        return [json.loads(x) for x in self.path.read_text(encoding="utf-8").splitlines() if x]

    def head(self) -> str:
        entries = self.entries()
        return entries[-1]["hash"][:12] if entries else "none"

    def append(self, action: str, name: str, version: Any, item_digest: str) -> Dict[str, Any]:
        entries = self.entries()
        receipt = {
            "seq": len(entries) + 1,
            "ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "action": action, self.subject: name, "version": version,
            "digest": item_digest,
            "prev": entries[-1]["hash"] if entries else "",
        }
        receipt["hash"] = digest(receipt)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        with self.path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(receipt, ensure_ascii=False) + "\n")
        return receipt

    def verify(self, found: Dict[str, str]) -> List[str]:
        """Compare {name: digest} on disk with the receipts. An empty receipt
        digest means the item was taken away."""
        problems: List[str] = []
        prev, latest = "", {}
        for i, entry in enumerate(self.entries(), 1):
            body = {k: v for k, v in entry.items() if k != "hash"}
            if entry["seq"] != i or entry["prev"] != prev or entry["hash"] != digest(body):
                problems.append(f"ledger receipt {i} is broken")
            prev = entry["hash"]
            latest[entry[self.subject]] = entry["digest"]
        latest = {k: v for k, v in latest.items() if v}
        for name in sorted(set(found) | set(latest)):
            if name not in latest:
                problems.append(f"{name} has no receipt")
            elif name not in found:
                problems.append(f"{name} has a receipt but no file")
            elif found[name] != latest[name]:
                problems.append(f"{name} was edited without a receipt")
        return problems
