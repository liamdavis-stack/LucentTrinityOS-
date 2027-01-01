#!/usr/bin/env python3
from qiskit import QuantumCircuit
from qiskit.quantum_info import Operator, Statevector
import numpy as np, json, os
from datetime import datetime

def matrix_exp(A):
    vals, vecs = np.linalg.eig(A)
    return vecs @ np.diag(np.exp(vals)) @ np.linalg.inv(vecs)

def P(name, default):
    v = os.environ.get(name)
    try: return float(v) if v is not None else default
    except: return default

alpha = P("ALPHA",1.0); beta = P("BETA",1.0); gamma = P("GAMMA",1.0)
lam = P("LAMBDA",1.0); omega = P("OMEGA",1.0); phi = P("PHI",0.3)
kappa = P("KAPPA",0.5); Delta_t = P("DELTA_T",0.2); hbar = P("HBAR",1.0)

sx = np.array([[0,1],[1,0]],dtype=complex)
sy = np.array([[0,-1j],[1j,0]],dtype=complex)
sz = np.array([[1,0],[0,-1]],dtype=complex)
I2 = np.eye(2,dtype=complex)

H0 = (omega/2.0)*sz
G  = kappa*sx
F  = matrix_exp((-1j)*phi*sy)
C  = lam*((F - I2).conj().T @ (F - I2))
H_LD = alpha*H0 + beta*G + gamma*C
U_LD = matrix_exp((-1j)*H_LD*(Delta_t/hbar))

psi0 = Statevector([1,0])
psi_t = psi0.evolve(Operator(U_LD))

H_eigs = np.linalg.eigvals(H_LD)
energy = np.real(np.vdot(psi_t.data, H_LD @ psi_t.data))
residual = np.linalg.norm(F @ psi_t.data - psi_t.data)

params = {"alpha":alpha,"beta":beta,"gamma":gamma,"lambda":lam,
          "omega":omega,"phi":phi,"kappa":kappa,"Delta_t":Delta_t,"hbar":hbar}
now = datetime.utcnow().isoformat()+"Z"

root = os.environ.get("LUCENT_ROOT",".")
md_path   = os.path.join(root,"modules/operators/time_travel/simulations/outputs/run_summary.md")
json_path = os.path.join(root,"modules/operators/time_travel/simulations/outputs/run_summary.json")
os.makedirs(os.path.dirname(md_path), exist_ok=True)

md=[]
md+=["# Liam Davis Time Travel Operator — Qiskit Simulation","",
     f"Timestamp (UTC): {now}","","## Parameters"]
md+=[f"- {k}: {v}" for k,v in params.items()]
md+=["","## Eigenvalues of H_LD",
     "- "+", ".join([str(ev) for ev in H_eigs]),
     "","## State and diagnostics",
     f"- Final state ψ(Δt): [{psi_t.data[0]}, {psi_t.data[1]}]",
     f"- Energy expectation ⟨ψ|H_LD|ψ⟩: {energy}",
     f"- Consistency residual ‖Fψ - ψ‖: {residual}",""]
with open(md_path,"w") as f: f.write("\n".join(md))

payload={"timestamp_utc":now,"parameters":params,
         "eigenvalues_H_LD":[str(ev) for ev in H_eigs],
         "final_state":[str(psi_t.data[0]),str(psi_t.data[1])],
         "energy_expectation":float(energy),"consistency_residual":float(residual)}
with open(json_path,"w") as f: json.dump(payload,f,indent=2)

print(f"Wrote Markdown summary to {md_path}")
print(f"Wrote JSON log to {json_path}")
