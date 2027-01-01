from dataclasses import dataclass

LABEL_TO_VALUE = {
    "yes": 1,
    "no": 2,
    "maybe": 3,
    "not_likely": 4,
    "likely": 5,
    "unable": 6,
    "empty": 7
}

VALUE_TO_LABEL = {v:k.upper() for k,v in LABEL_TO_VALUE.items()}

@dataclass
class Verdict:
    value:int
    reason:str=""
    basis:str="evidence"

    def to_dict(self):
        return {
            "value": self.value,
            "label": VALUE_TO_LABEL.get(self.value,"UNKNOWN"),
            "reason": self.reason,
            "basis": self.basis
        }

    @classmethod
    def from_string(cls, label, reason="", basis="evidence"):
        label = label.lower()
        if label not in LABEL_TO_VALUE:
            raise ValueError(f"Unknown verdict: {label}")
        return cls(LABEL_TO_VALUE[label], reason, basis)
