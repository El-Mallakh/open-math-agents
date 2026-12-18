# t367: numerical multi-start probe for REAL common zeros of (Q13,Q8,Q14).
import numpy as np, pickle, sympy as sp, json, random, time
from scipy.optimize import least_squares
Q=pickle.load(open('t367_qs.pkl','rb'))
f13=sp.lambdify((sp.symbols('s0 s1 s2 s3 s4')),Q['Q13'],'numpy')
f8 =sp.lambdify((sp.symbols('s0 s1 s2 s3 s4')),Q['Q8'],'numpy')
f14=sp.lambdify((sp.symbols('s0 s1 s2 s3 s4')),Q['Q14'],'numpy')
def F(x):
    x=np.asarray(x,dtype=float)
    return np.array([f13(*x),f8(*x),f14(*x)],dtype=float)
rng=random.Random(367)
best=[]; t0=time.time(); hits=0
starts=[]
for _ in range(400): starts.append([rng.uniform(-8,8) for _ in range(5)])
for R in (20,50,100):  # far-field too
    v=np.array([rng.gauss(0,1) for _ in range(5)]); v*=R/np.linalg.norm(v)
    starts.append(list(v))
for i,st in enumerate(starts):
    try:
        r=least_squares(F,st,max_nfev=4000)
    except Exception: continue
    cost=float(np.sum(r.fun**2))
    scale=max(1.0,float(np.sum(np.array(st)**2)))
    if cost < 1e-6*scale or cost<1e-8:
        hits+=1
        best.append({'x':list(map(float,r.x)),'cost':cost})
        print('HIT',best[-1],flush=True)
    if i%50==0: print(f'{i}/{len(starts)} best_cost={min([b["cost"] for b in best],default=1e18)} t={time.time()-t0:.0f}s',flush=True)
json.dump({'hits':best[:20],'nhits':hits,'nstarts':len(starts)},open('t367_numeric_probe.json','w'),indent=1)
print('DONE hits=',hits,flush=True)
