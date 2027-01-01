"""Do the axioms matter? Remove them one at a time and in random combinations.

The guaranteed ending is switched off, so light is not handed the win.
Run from the repository root:  python3 experiments/axioms.py
"""
import random
import sys

sys.path.insert(0, ".")
from multiprocessing import Pool
from lucent2.kingdoms import *
OFF={"light's memory":{"memory_gain":0},"dark cancels itself":{"dark_unity":100},"turbulence":{"turbulence":0},"dark's memory is its own kind":{"mirror_memory":1},
"crisis help by need":{"even_help":1},"sacrifice":{"sacrifice":0},"light never contradicts itself":{"light_discord":20},"VIII resists and returns":{"eight_reserve":1,"return_percent":100},"dark's blinders":{"blinders":0}}
def f(j):
    s,kw=j; w=World(Dials(seed=s,no_finality=1,**kw)).run(400); h=[x['ground'] for x in w.history]
    h+= [0]*(400-len(h)); return w.finished is not None,max(h),sum(h)/400
if __name__=="__main__":
  P=Pool(2); N=40
  for sp in (600,900):
    for n,kw in [("ALL KEPT",{})]+[("without "+k,v) for k,v in OFF.items()]+[("NONE KEPT",{k:v for d in OFF.values() for k,v in d.items()})]:
      R=P.map(f,[(s,{"spread":sp,**kw}) for s in range(N)]); m=lambda i:sum(x[i] for x in R)/N
      print(f"{sp} {n:42} cleared {sum(x[0] for x in R):2}/{N} peak {m(1):3.0f}% avg dark ground {m(2):5.1f}%",flush=True)
  rng=random.Random(1); jobs=[];meta=[]
  for i in range(900):
    keep={k for k in OFF if rng.random()<rng.choice((.2,.5,.8))}; kw={"spread":rng.choice((600,900))}
    for k in OFF:
      if k not in keep: kw.update(OFF[k])
    jobs.append((i,kw)); meta.append(keep)
  R=P.map(f,jobs)
  print("random subsets, by number of axioms kept")
  for lo,hi in ((0,1),(2,3),(4,5),(6,7),(8,9)):
    g=[r for r,k in zip(R,meta) if lo<=len(k)<=hi]; print(f"{lo}-{hi} kept n={len(g)} cleared {sum(x[0] for x in g)/len(g):.0%} avg dark ground {sum(x[2] for x in g)/len(g):.0f}%")
  print("effect of keeping each, averaged over random company")
  for k in OFF:
    a=[r for r,m in zip(R,meta) if k in m]; b=[r for r,m in zip(R,meta) if k not in m]
    print(f"{k:34} cleared {sum(x[0] for x in a)/len(a):.0%} vs {sum(x[0] for x in b)/len(b):.0%}  dark ground {sum(x[2] for x in a)/len(a):.0f}% vs {sum(x[2] for x in b)/len(b):.0f}%")
  for name,held in (("memory kept",True),("memory removed",False)):
    for lo,hi in ((0,2),(3,5),(6,8)):
      g=[r for r,m in zip(R,meta) if ("light's memory" in m)==held and lo<=len(m-{"light's memory"})<=hi]
      print(f"{name}, {lo}-{hi} others kept: n={len(g)} avg dark ground {sum(x[2] for x in g)/len(g):.1f}%")
  # when does VIII yield relative to damage?
  print("at yield:")
  for sp in (300,600,900):
      o=[]
      for s in range(40):
          w=World(Dials(seed=s,spread=sp))
          while w.watershed is None: w.tick()
          o.append((w.watershed,w.dark_ground,w.dark_percent))
      print(sp,"tick",sum(x[0] for x in o)/40,"ground lost",sum(x[1] for x in o)/40,"runs with no kingdom lost",sum(x[1]==0 for x in o),"dark volume %",round(sum(x[2] for x in o)/40,1))
