# t367: rerun full probe, SAVE ALL polished roots with full relation table.
import numpy as np, sympy as sp, pickle, json, random, time, mpmath as mp
mp.mp.dps=60
exec(open('t367_full_probe.py').read().split("rng=random.Random(827)")[0])  # reuse setup
rng=random.Random(827)
starts=[[rng.uniform(-8,8) for _ in range(5)] for _ in range(400)]
for R in (20,50,100,200):
    v=np.array([rng.gauss(0,1) for _ in range(5)]); v*=R/np.linalg.norm(v); starts.append(list(v))
def reltable(x):
    out={}
    for nm,fv in KILLF:
        v=fv(*x)
        if abs(v)<mp.mpf('1e-25'): out[nm]='ZERO'
        elif abs(v)<mp.mpf('1e-4'): out[nm]='near:'+mp.nstr(v,3)
    return out
roots=[]
t0=time.time()
for i,st in enumerate(starts):
    try: r=least_squares(F,st,max_nfev=3000)
    except Exception: continue
    cost=float(np.sum(r.fun**2))
    if cost<1e-10:
        pol=polish(r.x,seed=827+i)
        if pol:
            pol['rels']=reltable([mp.mpf(v) for v in pol['x']])
            roots.append(pol)
    if i%100==0: print(i,len(roots),f'{time.time()-t0:.0f}s',flush=True)
json.dump(roots,open('t367_all_roots.json','w'),indent=1,default=str)
# classify by relation signature
from collections import Counter
def sig(r):
    z=tuple(sorted(k for k,v in r['rels'].items() if v=='ZERO'))
    return z
cnt=Counter(sig(r) for r in roots)
for k,v in sorted(cnt.items(),key=lambda kv:-kv[1]): print(v,k)
print('saved t367_all_roots.json, n=',len(roots),flush=True)
