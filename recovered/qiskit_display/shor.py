from qiskit import QuantumCircuit

# Placeholder for Shor's factoring routine
qc = QuantumCircuit(4)
qc.h([0,1,2])
qc.cx(0,3)
qc.cx(1,3)
qc.cx(2,3)
qc.measure_all()
print(qc)
