# t367: slice {s3=-1/s2} gcd analysis + full-precision relation check on mystery roots.
import pickle, sympy as sp, json
import mpmath as mp
mp.mp.dps=60
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q=pickle.load(open('t367_qs.pkl','rb'))
# ---- slice analysis ----
def slice_poly(n):
    P=Q[n].subs(s3,-1/s2)
    num,den=sp.fraction(sp.together(P))
    return sp.expand(num)
Ps={n:slice_poly(n) for n in ('Q13','Q8','Q14')}
for n,P in Ps.items(): print(n,'slice deg total:',sp.Poly(P,s0,s1,s2,s4).total_degree())
g138=sp.gcd(sp.Poly(Ps['Q13'],s0,s1,s2,s4),sp.Poly(Ps['Q8'],s0,s1,s2,s4)).as_expr()
print('gcd(P13,P8):',sp.factor(g138) if g138!=1 else 1)
gall=sp.gcd(sp.Poly(g138,s0,s1,s2,s4),sp.Poly(Ps['Q14'],s0,s1,s2,s4)).as_expr() if g138!=1 else sp.Integer(1)
print('gcd(P13,P8,P14):',sp.factor(gall) if gall!=1 else 1)
print('GCD138_FACTORED:',sp.factor_list(g138))
# factor the slice polys (look for kill-like factors)
for n,P in Ps.items():
    f=sp.factor(P)
    fs=f.args if f.is_Mul else (f,)
    print(n,'slice factorization:',[ (str(x)[:70], e) for x,e in [ (it.as_base_exp() if not it.is_Number else (it,1)) for it in fs]])
# ---- mystery roots: full-precision relation table ----
xs=sp.symbols('s0 s1 s2 s3 s4')
F={n:sp.lambdify(xs,Q[n],'mpmath') for n in ('Q13','Q8','Q14')}
RELS=[('s0-s1',xs[0]-xs[1]),('s0-s2',xs[0]-xs[2]),('s0-s3',xs[0]-xs[3]),('s0-s4',xs[0]-xs[4]),
      ('s1-s2',xs[1]-xs[2]),('s1-s3',xs[1]-xs[3]),('s1-s4',xs[1]-xs[4]),('s2-s3',xs[2]-xs[3]),
      ('s2-s4',xs[2]-xs[4]),('s3-s4',xs[3]-xs[4]),
      ('s0s1+1',xs[0]*xs[1]+1),('s0s2+1',xs[0]*xs[2]+1),('s0s3+1',xs[0]*xs[3]+1),('s0s4+1',xs[0]*xs[4]+1),
      ('s1s2+1',xs[1]*xs[2]+1),('s1s3+1',xs[1]*xs[3]+1),('s1s4+1',xs[1]*xs[4]+1),
      ('s2s3+1',xs[2]*xs[3]+1),('s2s4+1',xs[2]*xs[4]+1),('s3s4+1',xs[3]*xs[4]+1)]
REL=[(nm,sp.lambdify(xs,e,'mpmath')) for nm,e in RELS]
mystery={
 'hit01':[-3.355107144,-1.032597301,-9.031055957,-8.178899072,-1.117812990],
 'hit10':[6.3852272308,1.0846222194,-8.739642653,1.1458752621,-6.999268542],
 'hit13':[0.9939632557,0.6157291359,3.6234600777,-0.275979306,-3.950566791],
 'hit17':[6.3779585270,-1.647891370,5.3401738530,-1.155815919,-4.386737118],
 'hit18':[-2.526233530,-7.352093220,-4.137649465,-6.882102249,-1.080153246],
 'hit15':[-1.610436851,1.7915068845,2.5093892017,2.5093892017,0.6209494837],
}
print()
for nm,x0 in mystery.items():
    x=[mp.mpf(v) for v in x0]
    # 20 Newton steps to polish (no constraints - just polish toward nearby root via least-norm? use plain: solve 3Q with 2 fixed coords? simpler: report raw)
    q=[F[n](*x) for n in ('Q13','Q8','Q14')]
    rels={n2:str(mp.nstr(fv(*x),6)) for n2,fv in REL if abs(fv(*x))<mp.mpf('1e-4')}
    print(nm,'raw Q resid:',[str(mp.nstr(v,3)) for v in q])
    print('   relations<1e-4:',rels)
