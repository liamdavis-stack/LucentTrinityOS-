#!/usr/bin/env python3
import json
import math
import random

def random_positive_definite_matrix(n):
    A = [[random.uniform(-1, 1) for _ in range(n)] for _ in range(n)]
    G = [[0.0 for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            G[i][j] = sum(A[k][i] * A[k][j] for k in range(n))
            if i == j:
                G[i][j] += n
    return G

def matvec(G, v):
    return [sum(G[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]

def inner_product(G, x, y):
    Gy = matvec(G, y)
    return sum(x[i] * Gy[i] for i in range(len(x)))

def norm(G, v):
    return math.sqrt(inner_product(G, v, v))

def random_vector(n):
    return [random.uniform(-1, 1) for _ in range(n)]

def random_unit_vector(G, n):
    v = random_vector(n)
    nrm = norm(G, v)
    if nrm == 0:
        return random_unit_vector(G, n)
    return [x / nrm for x in v]

def generate_hilbert_space(dim=4, num_samples=5, space_id=None):
    basis = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
    G = random_positive_definite_matrix(dim)

    if dim == 4:
        levels = {"L1": [0], "L2": [1], "L3": [2], "L4": [3]}
    else:
        levels = {"L_all": list(range(dim))}

    samples = {
        "unit_vectors": [random_unit_vector(G, dim) for _ in range(num_samples)]
    }

    trace_G = sum(G[i][i] for i in range(dim))
    avg_offdiag = sum(
        G[i][j] for i in range(dim) for j in range(dim) if i != j
    ) / (dim * (dim - 1))

    hilbert_obj = {
        "id": space_id,
        "dimension": dim,
        "basis": basis,
        "metric": G,
        "levels": levels,
        "traits": {
            "trace_metric": trace_G,
            "avg_offdiag": avg_offdiag
        },
        "samples": samples
    }
    return hilbert_obj

def describe_space(H):
    tid = H["id"]
    dim = H["dimension"]
    trace_val = H["traits"]["trace_metric"]
    offdiag = H["traits"]["avg_offdiag"]

    print(f"\n=== Hilbert Space {tid} ===")
    print(f"Dimension: {dim}")
    print(f"Metric trace: {trace_val:.6f}")
    print(f"Average off-diagonal coupling: {offdiag:.6f}")

    if offdiag < 0.2:
        print("Interpretation: This space is nearly orthogonal; levels are mostly independent.")
    elif offdiag < 0.6:
        print("Interpretation: Moderate coupling; levels influence each other in structured ways.")
    else:
        print("Interpretation: Strong coupling; this space has high cross-level entanglement potential.")

    print("\nMetric matrix (inner-product structure):")
    for row in H["metric"]:
        print("  " + "  ".join(f"{x:.6f}" for x in row))

    print("\nSample unit vectors (geometric samples):")
    for v in H["samples"]["unit_vectors"]:
        print("  [" + ", ".join(f"{x:.6f}" for x in v) + "]")

def generate_many(num_spaces=5, dim=4, num_samples=5):
    spaces = []
    for k in range(num_spaces):
        sid = f"H_{k}"
        H = generate_hilbert_space(dim=dim, num_samples=num_samples, space_id=sid)
        spaces.append(H)
        describe_space(H)
    return spaces

if __name__ == "__main__":
    spaces = generate_many(num_spaces=5, dim=4, num_samples=8)

