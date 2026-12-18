# t367: FULL coexistence system probe: F = (M, Q13, Q8, Q14), 4 eqs / 5 unknowns.
# multistart least_squares -> Newton polish (augmented 5x5) -> kill classification.
import numpy as np, sympy as sp, pickle, json, random, time, mpmath as mp
mp.mp.dps=60
s0,s1,s2,s3,s4=sp.symbols('s0 s1 s2 s3 s4'); xs=[s0,s1,s2,s3,s4]
Q=pickle.load(open('t367_qs.pkl','rb'))
cf=json.load(open('t362_sbsb_rep0_capfactor.json'))['cap_factored']
cap=sp.expand(eval(cf))
prod=sp.Integer(-8)*(s0**2+1)*(s1**2+1)*(s2**2+1)*(s3**2+1)*(s4**2+1)
M=sp.expand(sp.cancel(cap/prod).as_expr() if isinstance(sp.cancel(cap/prod),sp.Poly) else sp.cancel(cap/prod))
sysmats={'M':M,'Q13':Q['Q13'],'Q8':Q['Q8'],'Q14':Q['Q14']}
fl={k:sp.lambdify(xs,v,'numpy') for k,v in sysmats.items()}
mpfl={k:sp.lambdify(xs,v,'mpmath') for k,v in sysmats.items()}
Jfl={k:sp.lambdify(xs,[sp.diff(v,x) for x in xs],'mpmath') for k,v in sysmats.items()}
from scipy.optimize import least_squares
def F(x):
    x=np.asarray(x,float)
    return np.array([fl[k](*x) for k in ('M','Q13','Q8','Q14')],float)
KILLS=[('s0-s1',xs[0]-xs[1]),('s0-s2',xs[0]-xs[2]),('s1-s2',xs[1]-xs[2]),('s1-s4',xs[1]-xs[4]),
       ('s0-s3',xs[0]-xs[3]),('s0-s4',xs[0]-xs[4]),('s1-s3',xs[1]-xs[3]),('s2-s3',xs[2]-xs[3]),
       ('s2-s4',xs[2]-xs[4]),('s3-s4',xs[3]-xs[4]),
       ('s0s1+1',xs[0]*xs[1]+1),('s0s2+1',xs[0]*xs[2]+1),('s0s3+1',xs[0]*xs[3]+1),('s0s4+1',xs[0]*xs[4]+1),
       ('s1s2+1',xs[1]*xs[2]+1),('s1s3+1',xs[1]*xs[3]+1),('s1s4+1',xs[1]*xs[4]+1),
       ('s2s3+1',xs[2]*xs[3]+1),('s2s4+1',xs[2]*xs[4]+1),('s3s4+1',xs[3]*xs[4]+1)]
KILLF=[(nm,sp.lambdify(xs,e,'mpmath')) for nm,e in KILLS]
KILLNAMES={nm for nm,_ in KILLS}
def polish(x0,seed=1):
    rng=random.Random(seed)
    c=[mp.mpf(rng.randint(-5,5)) or mp.mpf(1) for _ in range(5)]
    x=[mp.mpf(v) for v in x0]
    names=('M','Q13','Q8','Q14')
    for it in range(80):
        Fv=[mpfl[k](*x) for k in names]+[sum(ci*xi for ci,xi in zip(c,x))]
        Jm=[]
        for r in range(5):
            if r<4:
                jr=Jfl[names[r]](*x); Jm.append([mp.mpf(v) for v in jr])
            else: Jm.append([mp.mpf(c[i]) for i in range(5)])
        try: dx=mp.lu_solve(Jm,[-f for f in Fv])
        except Exception: return None
        x=[xi+di for xi,di in zip(x,dx)]
        if max(abs(d) for d in dx)<mp.mpf('1e-45'): break
    Fv=[mpfl[k](*x) for k in names]
    resid=max(abs(f) for f in Fv)
    if resid>mp.mpf('1e-25'): return None
    kz=[];kn=[]
    for nm,fv in KILLF:
        v=fv(*x)
        if abs(v)<mp.mpf('1e-25'): kz.append(nm)
        elif abs(v)<mp.mpf('1e-6'): kn.append(nm)
    return {'x':[mp.nstr(v,20) for v in x],'resid':mp.nstr(resid,3),'kills_zero':kz,'kills_near':kn}
rng=random.Random(827)
t0=time.time(); starts=[[rng.uniform(-8,8) for _ in range(5)] for _ in range(400)]
for R in (20,50,100,200):
    v=np.array([rng.gauss(0,1) for _ in range(5)]); v*=R/np.linalg.norm(v); starts.append(list(v))
roots=[]; conv=0
for i,st in enumerate(starts):
    try: r=least_squares(F,st,max_nfev=3000)
    except Exception: continue
    cost=float(np.sum(r.fun**2))
    if cost<1e-10:
        conv+=1
        pol=polish(r.x,seed=827+i)
        if pol: roots.append(pol)
    if i%100==0: print(f'{i}/{len(starts)} conv={conv} roots={len(roots)} t={time.time()-t0:.0f}s',flush=True)
# classify
nokill=[r for r in roots if not r['kills_zero']]
print(f'CONV={conv} POLISHED={len(roots)} WITH_KILL={len(roots)-len(nokill)} NO_KILL={len(nokill)}',flush=True)
for r in nokill[:20]: print('NO-KILL ROOT:',r,flush=True)
from collections import Counter
cnt=Counter(tuple(sorted(r['kills_zero'])) for r in roots)
print('kill-pattern census:',dict(cnt),flush=True)
json.dump({'conv':conv,'nroots':len(roots),'nokill':nokill[:50],'patterns':{str(k):v for k,v in cnt.items()}},
          open('t367_full_probe.json','w'),indent=1,default=str)
print('DONE',flush=True)
