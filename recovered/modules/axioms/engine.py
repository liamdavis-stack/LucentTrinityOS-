import os, json
from modules.axioms.core import *

def evaluate(a2: int):
    A1 = axiom_1()
    A2 = axiom_2(a2)
    A4 = axiom_4(A2)
    A5 = axiom_5()
    A3 = axiom_3(A2)
    A8 = axiom_8(A2)
    A9 = axiom_9(A8)
    A10 = axiom_10(A2, A8)
    A11 = axiom_11(A2, A8)
    A12 = axiom_12(A2)
    A13 = axiom_13(A2)
    A6 = axiom_6(A2)
    A7 = axiom_7(A6)
    return {
      "A1": A1, "A2": A2, "A3_active": A3, "A4": A4, "A5_active": A5,
      "A6": A6, "A7": A7, "A8": A8, "A9": A9,
      "A10_active": A10, "A11_active": A11, "A12_summary": A12, "A13": A13
    }

def emit(root: str, data: dict):
    out_dir = os.path.join(root, "modules/axioms/outputs")
    os.makedirs(out_dir, exist_ok=True)
    jp = os.path.join(out_dir, "axioms_summary.json")
    mp = os.path.join(out_dir, "axioms_summary.md")
    with open(jp, "w") as f: json.dump(data, f, indent=2)
    lines = []
    lines.append("# Axiom evaluation summary\n")
    for k, v in data.items():
        if isinstance(v, dict):
            lines.append(f"## {k}")
            for kk, vv in v.items(): lines.append(f"- **{kk}:** {vv}")
        else:
            lines.append(f"- **{k}:** {v}")
    with open(mp, "w") as f: f.write("\n".join(lines))
    print(f"Wrote: {jp}\nWrote: {mp}")
