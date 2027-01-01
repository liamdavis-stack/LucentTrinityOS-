#!/usr/bin/env python3
import math
import json
from collections import Counter

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"

def alpha_map_1_26(n):
    if isinstance(n, int) and 1 <= n <= 26:
        return ALPHABET[n - 1]
    return None

def invert_1_26(n):
    if isinstance(n, int) and 1 <= n <= 26:
        return 27 - n
    return None

def is_number(x):
    return isinstance(x, (int, float)) and not isinstance(x, bool)

def is_vector(v):
    return isinstance(v, list) and all(is_number(x) for x in v)

def vector_dimension(v):
    if is_vector(v):
        return len(v)
    return None
def inner_product(v1, v2):
    if not (is_vector(v1) and is_vector(v2)):
        return None
    if len(v1) != len(v2):
        return None
    return sum(a * b for a, b in zip(v1, v2))

def vector_norm(v):
    if not is_vector(v):
        return None
    ip = inner_product(v, v)
    if ip is None:
        return None
    return math.sqrt(ip)

def normalize_vector(v):
    n = vector_norm(v)
    if n in (None, 0):
        return None
    return [x / n for x in v]

def canonical_basis(n):
    if not isinstance(n, int) or n <= 0:
        return None
    basis = []
    for i in range(n):
        row = [0.0] * n
        row[i] = 1.0
        basis.append(row)
    return basis
def gram_matrix(vectors):
    if not isinstance(vectors, list) or not vectors:
        return None
    if not all(is_vector(v) for v in vectors):
        return None
    dim = len(vectors[0])
    if any(len(v) != dim for v in vectors):
        return None

    out = []
    for v1 in vectors:
        row = []
        for v2 in vectors:
            row.append(inner_product(v1, v2))
        out.append(row)
    return out

def orthogonality_report(vectors, tol=1e-9):
    gm = gram_matrix(vectors)
    if gm is None:
        return None

    n = len(gm)
    off_diag_zero = True
    diag_nonzero = True

    for i in range(n):
        if abs(gm[i][i]) <= tol:
            diag_nonzero = False
        for j in range(n):
            if i != j and abs(gm[i][j]) > tol:
                off_diag_zero = False

    return {
        "gram_matrix": gm,
        "orthogonal": off_diag_zero,
        "nonzero_diagonal": diag_nonzero,
        "orthonormal": off_diag_zero and all(abs(gm[i][i] - 1.0) <= tol for i in range(n)),
    }
def structural_check(candidate):
    report = {
        "well_formed": False,
        "type": type(candidate).__name__,
        "notes": []
    }

    if isinstance(candidate, dict):
        report["well_formed"] = True
        report["notes"].append("candidate is dictionary-like")
        return report

    if is_vector(candidate):
        report["well_formed"] = True
        report["notes"].append("candidate is numeric vector")
        return report

    if isinstance(candidate, list) and candidate and all(is_vector(v) for v in candidate):
        same_dim = len({len(v) for v in candidate}) == 1
        report["well_formed"] = same_dim
        if same_dim:
            report["notes"].append("candidate is vector family with shared dimension")
        else:
            report["notes"].append("vector family has inconsistent dimensions")
        return report

    report["notes"].append("candidate failed supported structure checks")
    return report

def invariant_check(candidate, invariants=None, tol=1e-9):
    invariants = invariants or []
    report = {
        "passed": True,
        "checks": []
    }

    for inv in invariants:
        if inv == "nonempty":
            ok = candidate not in (None, [], {}, "")
        elif inv == "vector_family_same_dim":
            ok = isinstance(candidate, list) and candidate and all(is_vector(v) for v in candidate) and len({len(v) for v in candidate}) == 1
        elif inv == "orthogonal_basis":
            r = orthogonality_report(candidate, tol=tol)
            ok = bool(r and r["orthogonal"] and r["nonzero_diagonal"])
        else:
            ok = False

        report["checks"].append({"invariant": inv, "passed": ok})
        if not ok:
            report["passed"] = False

    return report
def alignment_check(candidate, reference):
    report = {
        "aligned": False,
        "metric": None,
        "score": None,
        "notes": []
    }

    if is_vector(candidate) and is_vector(reference) and len(candidate) == len(reference):
        dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(candidate, reference)))
        report["metric"] = "euclidean_distance"
        report["score"] = dist
        report["aligned"] = dist == 0
        report["notes"].append("vector alignment evaluated")
        return report

    if isinstance(candidate, list) and isinstance(reference, list):
        if all(is_vector(v) for v in candidate) and all(is_vector(v) for v in reference):
            same_shape = len(candidate) == len(reference) and all(len(a) == len(b) for a, b in zip(candidate, reference))
            report["metric"] = "shape_match"
            report["score"] = 1.0 if same_shape else 0.0
            report["aligned"] = same_shape
            report["notes"].append("vector-family shape alignment evaluated")
            return report

    if isinstance(candidate, dict) and isinstance(reference, dict):
        keys_overlap = len(set(candidate.keys()) & set(reference.keys()))
        report["metric"] = "key_overlap"
        report["score"] = keys_overlap
        report["aligned"] = keys_overlap == len(set(reference.keys()))
        report["notes"].append("dictionary key alignment evaluated")
        return report

    report["notes"].append("no supported alignment metric")
    return report

def lucent_circuit(candidate, reference=None, invariants=None):
    gate_a = structural_check(candidate)
    if not gate_a["well_formed"]:
        return {
            "accepted": False,
            "registry": False,
            "stage": "Gate A",
            "gate_a": gate_a,
            "feedback": "Refine structure and retry."
        }

    gate_b = invariant_check(candidate, invariants=invariants or [])
    if not gate_b["passed"]:
        return {
            "accepted": False,
            "registry": False,
            "stage": "Gate B",
            "gate_a": gate_a,
            "gate_b": gate_b,
            "feedback": "Refine invariants/coherence and retry."
        }
    gate_c = None
    accepted = True

    if reference is not None:
        gate_c = alignment_check(candidate, reference)
        accepted = bool(gate_c["aligned"])

    result = {
        "accepted": accepted,
        "registry": accepted,
        "stage": "Accepted" if accepted else "Gate C",
        "gate_a": gate_a,
        "gate_b": gate_b,
        "gate_c": gate_c,
        "feedback": None if accepted else "Refine alignment and retry."
    }
    return result

def evaluate_text(text, mode="guided"):
    if not isinstance(text, str):
        return {
            "word_count": 0,
            "char_count": 0,
            "repetition_detected": False,
            "verdict": "invalid"
        }

    words = text.replace(".", "").replace(",", "").replace("|", "").replace("/", "").split()
    unique = set(words)
    repetition = len(words) != len(unique)

    if mode == "chaos":
        verdict = "unstable"
    elif len(words) >= 8:
        verdict = "coherent"
    else:
        verdict = "minimal"

    return {
        "word_count": len(words),
        "char_count": len(text),
        "repetition_detected": repetition,
        "verdict": verdict
    }

def trend_update(counter, record, key):
    if not isinstance(counter, Counter):
        counter = Counter()
    value = record.get(key, "NONE")
    counter[value] += 1
    return counter
def demo():
    basis = canonical_basis(3)
    ortho = orthogonality_report(basis)
    circuit = lucent_circuit(
        basis,
        reference=canonical_basis(3),
        invariants=["nonempty", "vector_family_same_dim", "orthogonal_basis"]
    )

    payload = {
        "alpha_map_7": alpha_map_1_26(7),
        "invert_7": invert_1_26(7),
        "basis": basis,
        "orthogonality": ortho,
        "circuit": circuit
    }
    print(json.dumps(payload, indent=2))

if __name__ == "__main__":
    demo()
