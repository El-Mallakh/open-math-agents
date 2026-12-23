# t363: discover factor SHAPES of sBsB rep0 equations by generic 2-var factoring
# in (s3,s4) over Q(s0,s1,s2) - specialize params to random rationals (Gauss lemma:
# generic specialization discovers the generic factorization over the function field).
import sympy as sp, json, random, time
from fractions import Fraction

s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
ns = {}
exec(open('t362_sbsb_rep0_ratios.py').read(), ns)
RAT = ns['RATIOS_REPR']
def mk(raw):
    return eval(raw, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
        'Rational':sp.Rational,'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n],
        'pi':sp.pi})
numers = [sp.together(mk(r)).as_numer_denom()[0] for r in RAT]
cf = json.load(open('t362_sbsb_rep0_capfactor.json'))['cap_factored']
capM = sp.factor(sp.expand(cf))  # already factored string; keep M by division
prod = sp.Integer(-8)*(s0**2+1)*(s1**2+1)*(s2**2+1)*(s3**2+1)*(s4**2+1)
M = sp.cancel(sp.expand(cf)/prod)   # exact division, cached factorization
eqs = {'capM': M, **{f'ratio{i+1}': n for i,n in enumerate(numers)}}

def gen():
    # random rationals with big numerators+denominators, avoid +/-1 (anti-podal traps)
    def r():
        return Fraction(random.randint(3,97), random.randint(1,97))
    return {s0: r(), s1: r(), s2: r()}

out = {}
for trial in range(2):
    sub = gen()
    print(f'=== trial {trial} params: s0={sub[s0]} s1={sub[s1]} s2={sub[s2]}')
    for name, e in eqs.items():
        t0=time.time()
        e2 = e.subs(sub)
        f = sp.factor(e2)
        facs = f.as_expr() if hasattr(f,'as_expr') else f
        # print full factorization but collapse repeated content
        print(f'-- {name} [{time.time()-t0:.1f}s]: {sp.srepr(f)[:80]}')
        # pretty factor list
        base, exps = None, None
        ff = sp.factor_list(f)
        lead, fl = ff[0], ff[1]
        print('   lead:', lead)
        for poly, mult in fl:
            ps = sp.Poly(poly, s3, s4)
            print(f'   x{mult} deg(s3,s4)={ps.degree(s3)},{ps.degree(s4)}: ', end='')
            print(sp.expand(poly))
    if trial==0:
        json.dump({'params': {str(k): str(v) for k,v in sub.items()}}, open('t363_probe_params.json','w'))
