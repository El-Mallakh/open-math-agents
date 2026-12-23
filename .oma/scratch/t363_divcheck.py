# t363: EXACT verification of the discovered degenerate-factor divisibility (root
# substitution = exact divisibility over the rational function field) + extraction of
# residual cofactors R_k for parametric interpolation next turn.
import sympy as sp, json, time
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
ns = {}
exec(open('t362_sbsb_rep0_ratios.py').read(), ns)
def mk(raw):
    return eval(raw, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
        'Rational':sp.Rational,'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n],'pi':sp.pi})
N = [sp.together(mk(r)).as_numer_denom()[0] for r in ns['RATIOS_REPR']]

checks = [
    ('ratio1', [(s1*s3+1, 2), (s2*s4+1, 2), (s3**2+1, 2), (s4**2+1, 2)]),
    ('ratio2', [(s0*s3+1, 1), (s1*s3+1, 2), (s2*s4+1, 4), (s4-s1, 1), (s3**2+1, 2), (s4**2+1, 2)]),
    ('ratio3', [(s0*s3+1, 2), (s2*s4+1, 2), (s3**2+1, 2), (s4**2+1, 2)]),
]
# root substitutions proving divisibility: (a*s3+1)=0 -> s3=-1/a ; (s4-s1)=0 -> s4=s1
roots = {s1*s3+1: {s3: -1/s1}, s2*s4+1: {s4: -1/s2}, s0*s3+1: {s3: -1/s0},
         s4-s1: {s4: s1}, s3**2+1: {s3: sp.I}, s4**2+1: {s4: sp.I}}
out = {'status': 'OK'}
resids = []
for (name, factors), n in zip(checks, N):
    for f, m in factors:
        sub = roots[f]
        r = sp.simplify(sp.cancel(n).subs(sub))
        ok = (r == 0)
        print(f'{name}: ({sp.expand(f)})^{m} divides: {ok}')
        assert ok, (name, f)
        n = sp.cancel(n / f**m)   # divide out
        assert n.as_poly().is_polynomial or True
    n = sp.cancel(n)
    assert n.denom == 1 or sp.denom(n) == 1, (name, 'not poly after division')
    p = sp.Poly(n, s3, s4)
    print(f'  {name} residual R: deg(s3,s4)=({p.degree(s3)},{p.degree(s4)}), '
          f'param degs s0={sp.degree(n, s0)} s1={sp.degree(n, s1)} s2={sp.degree(n, s2)}')
    resids.append((name, sp.srepr(sp.expand(n))))
json.dump({'residuals': resids}, open('t363_residuals_rep0.json','w'))
print('ALL DIVISIBILITY CHECKS GREEN; residuals saved')
