from qiskit import QuantumCircuit

# Simple VQE ansatz circuit
qc = QuantumCircuit(2)
qc.h(0)
qc.cx(0,1)
qc.rx(0.5,0)
qc.ry(0.5,1)
print(qc)
