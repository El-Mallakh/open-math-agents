# t367: high-precision refinement of numerical hits + kill-locus membership.
# Method: augment (Q13,Q8,Q14) with 2 random linear constraints -> 5x5 square system,
# mpmath findroot at 80 digits; then evaluate every real kill factor at the root.
import mpmath as mp, pickle, json, sys, random
mp.mp.dps = 80
Q=pickle.load(open('t367_qs.pkl','rb'))
import sympy as sp
xs=sp.symbols('s0 s1 s2 s3 s4')
f13=sp.lambdify(xs,Q['Q13'],'mpmath'); f8=sp.lambdify(xs,Q['Q8'],'mpmath'); f14=sp.lambdify(xs,Q['Q14'],'mpmath')
# real kills (non-vacuous): union over N1,N2,N3 common+R kill factors
KILLS = [('s0-s1', xs[0]-xs[1]), ('s0-s2', xs[0]-xs[2]), ('s1-s2', xs[1]-xs[2]),
         ('s1-s4', xs[1]-xs[4]), ('s0*s3+1', xs[0]*xs[3]+1), ('s1*s3+1', xs[1]*xs[3]+1),
         ('s2*s4+1', xs[2]*xs[4]+1), ('s0*s4+1', xs[0]*xs[4]+1), ('s2-s3', xs[2]-xs[3])]
KILLF=[(nm, sp.lambdify(xs,e,'mpmath')) for nm,e in KILLS]
def F(x):
    return [f13(*x), f8(*x), f14(*x)]
def refine(x0, seed=1):
    rng=random.Random(seed)
    # 2 random linear constraints through/near x0
    cons=[]
    for _ in range(2):
        c=[mp.mpf(rng.randint(-3,3)) or mp.mpf(1) for _ in range(5)]
        rhs=sum(ci*xi for ci,xi in zip(c,x0))
        cons.append((c,rhs))
    def G(x):
        out=F(x)
        for (c,rhs) in cons:
            out.append(sum(ci*xi for ci,xi in zip(c,x))-rhs)
        return out
    try:
        sol=mp.findroot(G,[mp.mpf(v) for v in x0],solver='mnewton',maxsteps=200,tol=mp.mpf('1e-60'))
    except Exception as e:
        return {'x0':list(map(str,x0)),'err':str(e)[:100]}
    res=[f(sol) for f in G]
    resid=max(abs(r) for r in res[:3])
    kills={nm: str(mp.nstr(fv(sol),6)) for nm,fv in KILLF if abs(fv(sol))<mp.mpf('1e-40')}
    near={nm: str(mp.nstr(fv(sol),4)) for nm,fv in KILLF if mp.mpf('1e-40')<=abs(fv(sol))<mp.mpf('1e-8')}
    return {'x':[mp.nstr(v,20) for v in sol],'resid_Q':str(mp.nstr(resid,4)),'kills_zero':kills,'kills_near':near}
hits=json.load(open('t367_numeric_probe.json'))['hits'] if len(sys.argv)<2 else json.loads(sys.argv[1])
out=[]
for i,h in enumerate(hits):
    r=refine(h['x'],seed=367+i)
    out.append(r)
    print(f"hit{i}: x={[str(v)[:8] for v in h['x']]} cost={h['cost']:.1e}")
    print(f"   refined resid={r.get('resid_Q')} KILLS_ZERO={list(r.get('kills_zero',{}).keys())} near={list(r.get('kills_near',{}).keys())}")
    if 'x' in r: print(f"   x*={[str(v)[:14] for v in r['x']]}")
json.dump(out,open('t367_refine_results.json','w'),indent=1)
print('saved t367_refine_results.json')
