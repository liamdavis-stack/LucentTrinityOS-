"""RC-A1: every transition requires a receipt. Receipts form a hash chain."""
import hashlib
import json


def _digest(body):
    text = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


class Ledger:
    GENESIS = "0" * 64

    def __init__(self, receipts=()):
        self.receipts = list(receipts)

    @property
    def head(self):
        return self.receipts[-1]["hash"] if self.receipts else self.GENESIS

    def write(self, event, **data):
        body = {"n": len(self.receipts), "event": event, "data": json.loads(json.dumps(data)),
                "prev": self.head}
        receipt = {**body, "hash": _digest(body)}
        self.receipts.append(receipt)
        return receipt

    def verify(self, expected_head=None):
        """Check the chain. Save the head elsewhere to also catch a full rewrite."""
        prev = self.GENESIS
        for n, r in enumerate(self.receipts):
            body = {k: r[k] for k in ("n", "event", "data", "prev")}
            if r["n"] != n or r["prev"] != prev or r["hash"] != _digest(body):
                return False
            prev = r["hash"]
        return expected_head is None or prev == expected_head

    def save(self, path):
        with open(path, "w", encoding="utf-8") as f:
            f.writelines(json.dumps(r, ensure_ascii=False) + "\n" for r in self.receipts)

    @classmethod
    def load(cls, path):
        with open(path, encoding="utf-8") as f:
            return cls(json.loads(line) for line in f if line.strip())
