from qiskit import QuantumCircuit

# QPE with 3 counting qubits + 1 target
qc = QuantumCircuit(4)
qc.h([0,1,2])
qc.x(3)
qc.cp(3.14159/2,0,3)
qc.cp(3.14159/4,1,3)
qc.cp(3.14159/8,2,3)
qc.measure_all()
print(qc)
