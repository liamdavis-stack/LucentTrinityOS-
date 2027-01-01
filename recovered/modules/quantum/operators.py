from qiskit import QuantumCircuit

def build_axiom_controlled_circuit(a_eval: dict):
    qc = QuantumCircuit(2, 2)
    # Example controls:
    # If A3_active (A2 <= 12): apply H on q0
    if a_eval["A3_active"]:
        qc.h(0)
    # If A10_active (A2 + A8 >= 24): apply CX
    if a_eval["A10_active"]:
        qc.cx(0,1)
    # If A11_active (A2 + A8 <= 24): apply X on q1
    if a_eval["A11_active"]:
        qc.x(1)
    qc.measure([0,1],[0,1])
    return qc
