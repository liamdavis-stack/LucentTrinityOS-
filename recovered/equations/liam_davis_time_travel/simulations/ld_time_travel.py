cat << 'EOF' > equations/liam_davis_time_travel/simulations/ld_time_travel.py
#!/usr/bin/env python3
# -*- coding: utf-8 -*-
import json, os
from datetime import datetime
import numpy as np

def dagger(A): return np.conjugate(A.T)
def matrix_exp(A):
    vals, vecs = np.linalg.eig(A)
    return vecs @ np.diag(np.exp(vals)) @ np.linalg.inv(vecs)
def normalize(psi):
    n = np.linalg.norm(psi)
    return psi if n == 0 else psi / n
def P(name, default):
    v = os.environ.get(name)
    try: return float(v) if v is not None else default
    except: return default

alpha = P("ALPHA",1.0); beta = P("BETA",1.0); gamma = P("GAMMA",1.0)
lam = P("LAMBDA",1.0); omega = P("OMEGA",1.0); phi = P("PHI",0.3)
kappa = P("KAPPA",0.5); Delta_t = P("DELTA_T",0.2); hbar = P("HBAR",1.0)

psi0 = np.array([1+0j,0+0j])
sx = np.array([[0,1],[1,0]],dtype=complex)
sy = np.array([[0,-1j],[1j,0]],dtype=complex)
sz = np.array([[1,0],[0,-1]],dtype=complex)
I2 = np.eye(2,dtype=complex)

H0 = (omega/2.0)*sz
G = kappa*sx
F = matrix_exp((-1j)*phi*sy)
C = lam*(dagger(F-I2) @ (F-I2))
H_LD = alpha*H0 + beta*G + gamma*C
U_LD = matrix_exp((-1j)*H_LD*(Delta_t/hbar))

psi_t = normalize(U_LD @ psi0)
H_eigs = np.linalg.eigvals(H_LD)
energy = np.real(np.vdot(psi_t,H_LD @ psi_t))
residual = np.linalg.norm(F @ psi_t - psi_t)

params = {"alpha":alpha,"beta":beta,"gamma":gamma,"lambda":lam,
          "omega":omega,"phi":phi,"kappa":kappa,"Delta_t":Delta_t,"hbar":hbar}
now = datetime.utcnow().isoformat()+"Z"

md_path="equations/liam_davis_time_travel/simulations/outputs/run_summary.md"
json_path="equations/liam_davis_time_travel/simulations/outputs/run_summary.json"
os.makedirs(os.path.dirname(md_path),exist_ok=True)

md=[]
md+=["# Liam Davis Time Travel Operator — Qubit Simulation","",
     f"Timestamp (UTC): {now}","","## Parameters"]
md+=[f"- {k}: {v}" for k,v in params.items()]
md+=["","## Eigenvalues of H_LD",
     "- "+", ".join([str(complex(ev)) for ev in H_eigs]),
     "","## State and diagnostics",
     f"- Final state ψ(Δt): [{psi_t[0]}, {psi_t[1]}]",
     f"- Energy expectation ⟨ψ|H_LD|ψ⟩: {energy}",
     f"- Consistency residual ‖Fψ - ψ‖: {residual}",""]
with open(md_path,"w") as f: f.write("\n".join(md))

payload={"timestamp_utc":now,"parameters":params,
         "eigenvalues_H_LD":[complex(ev).__repr__() for ev in H_eigs],
         "final_state":[complex(psi_t[0]).__repr__(),complex(psi_t[1]).__repr__()],
         "energy_expectation":float(energy),"consistency_residual":float(residual)}
with open(json_path,"w") as f: json.dump(payload,f,indent=2)

print(f"Wrote Markdown summary to {md_path}")
print(f"Wrote JSON log to {json_path}")
