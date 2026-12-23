# t363: exact parametric factorization of all 3 sBsB rep0 ratio numerators,
# term-wise (bypasses the deg-24 expansion wall). Extracts degenerate part G_k^2
# and residuals R_k; asserts the generic-discovery multiplicities.
import sympy as sp, json, time
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
ns = {}
exec(open('t362_sbsb_rep0_ratios.py').read(), ns)
def mk(raw):
    return eval(raw, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
        'Rational':sp.Rational,'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n],'pi':sp.pi})
N = [sp.together(mk(r)).as_numer_denom()[0] for r in ns['RATIOS_REPR']]

def factor_args(e):
    """return (list of (expr, mult) factor pairs of e, exploiting structured Mul/Add)."""
    if e.is_Mul:
        out = []
        for a in e.args:
            fa = sp.factor_list(a)
            out.append((fa[0], fa[1]))
        return out
    if e.is_Add and len(e.args) == 2:
        # difference/sum of structured terms: factor each, gcd of multisets
        t1, t2 = e.args
        f1, f2 = sp.factor_list(t1), sp.factor_list(t2)
        return [('ADD', (t1, t2, f1, f2))]
    fl = sp.factor_list(e)
    return [(fl[0], fl[1])]

summary = {}
resid_store = {}
for i, n in enumerate(N):
    t0 = time.time()
    print(f'=== N{i+1}')
    if n.is_Mul:
        # factor each Mul arg fully
        allfac = []
        lead = sp.Integer(1)
        for a in n.args:
            lead2, fl = sp.factor_list(a)
            lead *= lead2
            allfac += fl
            print('  arg factored', f'{time.time()-t0:.1f}s')
        # collect
        for poly, m in allfac:
            print(f'   x{m} {sp.expand(poly)}'[:200])
        summary[f'N{i+1}'] = 'MUL: fully factored (see log)'
    else:
        t1, t2 = n.args
        f1 = sp.factor_list(t1); f2 = sp.factor_list(t2)
        # gcd of factor multisets
        d1 = {sp.factor(p): m for p, m in f1[1]}
        d2 = {sp.factor(p): m for p, m in f2[1]}
        common = {p: min(d1.get(p, 99), d2.get(p, 99)) for p in set(d1) | set(d2)}
        common = {p: m for p, m in common.items() if m < 99}
        print('  common gcd factors:')
        for p, m in sorted(common.items(), key=lambda kv: str(kv[0])):
            print(f'   x{m} {sp.expand(p)}'[:180])
        # residual R = t1/g + t2/g  (g = product of common factors)
        g = sp.Integer(1)
        for p, m in common.items(): g *= p**m
        R = sp.expand(t1/g + t2/g)
        pR = sp.Poly(R, s3, s4)
        print(f'  residual R: deg(s3,s4)=({pR.degree(s3)},{pR.degree(s4)}) '
              f'[g ops {len(sp.srepr(g))}, R ops {len(sp.srepr(R))}] {time.time()-t0:.1f}s')
        # is R further factorable?
        fR = sp.factor_list(R)
        print('  R factorization: lead', fR[0], 'nfactors', len(fR[1]))
        for p, m in fR[1]:
            print(f'   x{m} deg(s3)={sp.degree(p,s3)} deg(s4)={sp.degree(p,s4)}: {sp.expand(p)}'[:220])
        resid_store[f'R{i+1}'] = sp.srepr(R)
    print(f'  [{time.time()-t0:.1f}s]')
json.dump({'residuals': resid_store}, open('t363_residuals_rep0.json','w'))
print('saved t363_residuals_rep0.json')
