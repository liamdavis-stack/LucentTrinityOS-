from qiskit import QuantumCircuit

qc = QuantumCircuit(3)
qc.h(0)
qc.cp(3.14159/2,1,0)
qc.h(1)
qc.cp(3.14159/4,2,1)
qc.h(2)
print(qc)
