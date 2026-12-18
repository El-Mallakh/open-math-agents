# t367 v2: Newton refinement (exact Jacobians, mpmath 80-digit) + kill membership.
import mpmath as mp, pickle, json, random
import sympy as sp
mp.mp.dps = 80
xs=sp.symbols('s0 s1 s2 s3 s4')
Q=pickle.load(open('t367_qs.pkl','rb'))
f13=sp.lambdify(xs,Q['Q13'],'mpmath'); f8=sp.lambdify(xs,Q['Q8'],'mpmath'); f14=sp.lambdify(xs,Q['Q14'],'mpmath')
J13=sp.lambdify(xs,[sp.diff(Q['Q13'],v) for v in xs],'mpmath')
J8 =sp.lambdify(xs,[sp.diff(Q['Q8'], v) for v in xs],'mpmath')
J14=sp.lambdify(xs,[sp.diff(Q['Q14'],v) for v in xs],'mpmath')
KILLS=[('s0-s1',xs[0]-xs[1]),('s0-s2',xs[0]-xs[2]),('s1-s2',xs[1]-xs[2]),
       ('s1-s4',xs[1]-xs[4]),('s0*s3+1',xs[0]*xs[3]+1),('s1*s3+1',xs[1]*xs[3]+1),
       ('s2*s4+1',xs[2]*xs[4]+1),('s0*s4+1',xs[0]*xs[4]+1),('s2-s3',xs[2]-xs[3]),
       ('s0*s1+1',xs[0]*xs[1]+1),('s1*s4+1',xs[1]*xs[4]+1),('s0-s3',xs[0]-xs[3]),
       ('s0-s4',xs[0]-xs[4]),('s1-s3',xs[1]-xs[3]),('s2-s3a',xs[2]-xs[3]),('s3-s4',xs[3]-xs[4]),
       ('s2*s3+1',xs[2]*xs[3]+1),('s0*s2+1',xs[0]*xs[2]+1),('s3*s4+1',xs[3]*xs[4]+1),
       ('s2*s4a',xs[2]*xs[4])]
KILLF=[(nm,sp.lambdify(xs,e,'mpmath')) for nm,e in KILLS]
def newton(x0,seed=1,iters=60):
    rng=random.Random(seed)
    # 2 random linear constraint rows (through origin, rhs 0) -> homogeneous-ish system
    cons=[]
    for _ in range(2):
        c=[mp.mpf(rng.randint(-5,5)) or mp.mpf(1) for _ in range(5)]
        cons.append(c)
    x=[mp.mpf(v) for v in x0]
    for it in range(iters):
        F=[f13(*x),f8(*x),f14(*x)]
        for c in cons: F.append(sum(ci*xi for ci,xi in zip(c,x)))
        Jm=[[mp.mpf(0)]*5 for _ in range(5)]
        j13=J13(*x); j8=J8(*x); j14=J14(*x)
        for i in range(3):
            row=[j13[i],j8[i],j14[i]][0]  # placeholder
        # build 5x5: rows 0-2 = Q-Jacobian rows, rows 3-4 = cons
        for r in range(3):
            jr=[j13,r and None]
        # simpler: explicit
        for r in range(5):
            for cidx in range(5):
                if r<3:
                    src=[j13,j8,j14][r][cidx]
                else:
                    src=mp.mpf(cons[r-3][cidx])
                Jm[r][cidx]=mp.mpf(src)
        try:
            dx=mp.lu_solve(Jm,[-f for f in F])
        except Exception:
            return {'x':x,'err':'lu_solve fail','F':F}
        x=[xi+di for xi,di in zip(x,dx)]
        if max(abs(d) for d in dx)<mp.mpf('1e-50'): break
    F=[f13(*x),f8(*x),f14(*x)]
    resid=max(abs(f) for f in F)
    kz={}; kn={}
    for nm,fv in KILLF:
        v=fv(*x)
        if abs(v)<mp.mpf('1e-30'): kz[nm]=str(mp.nstr(v,4))
        elif abs(v)<mp.mpf('1e-6'): kn[nm]=str(mp.nstr(v,4))
    return {'x':[str(mp.nstr(v,25)) for v in x],'resid':str(mp.nstr(resid,4)),
            'kills_zero':sorted(kz.keys()),'kills_near':sorted(kn.keys()),'iters':it}
hits=json.load(open('t367_numeric_probe.json'))['hits']
out=[]
for i,h in enumerate(hits):
    r=newton(h['x'],seed=367+i)
    r['hit']=[str(v)[:10] for v in h['x']]; r['cost']=h['cost']
    out.append(r)
    print(f"hit{i:02d} resid={r.get('resid')} KILLS_ZERO={r.get('kills_zero')} near={r.get('kills_near')} err={r.get('err','')}",flush=True)
    print(f"     x*={[str(v)[:12] for v in r.get('x',[])]}",flush=True)
json.dump(out,open('t367_refine2_results.json','w'),indent=1)
print('DONE')
