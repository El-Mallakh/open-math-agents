# t363b: structured factorization of N1..N3 WITHOUT any big expand.
# For Add-numerators: factor each term, gcd of multisets, store residual cofactors
# in factored form. For Mul-numerators: factor each arg.
import sympy as sp, json, time
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
ns = {}
exec(open('t362_sbsb_rep0_ratios.py').read(), ns)
def mk(raw):
    return eval(raw, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
        'Rational':sp.Rational,'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n],'pi':sp.pi})
N = [sp.together(mk(r)).as_numer_denom()[0] for r in ns['RATIOS_REPR']]
store = {}
for i, n in enumerate(N):
    t0 = time.time()
    print(f'=== N{i+1} ({type(n).__name__})')
    if n.is_Mul:
        rec = {'kind': 'MUL', 'args': []}
        for a in n.args:
            lead, fl = sp.factor_list(a)
            rec['args'].append({'lead': str(lead),
                'factors': [[sp.srepr(p), m] for p, m in fl]})
            print(f'  arg [{time.time()-t0:.1f}s] lead={lead}')
            for p, m in fl:
                pp = sp.Poly(sp.expand(p), s3, s4) if p.has(s3) or p.has(s4) else None
                d = f'deg(s3,s4)=({pp.degree(s3)},{pp.degree(s4)})' if pp else 'param-only'
                print(f'   x{m} {d}: {str(sp.expand(p))[:130]}')
        store[f'N{i+1}'] = rec
    else:
        t1, t2 = n.args
        f1, f2 = sp.factor_list(t1), sp.factor_list(t2)
        d1 = {sp.factor(p): m for p, m in f1[1]}
        d2 = {sp.factor(p): m for p, m in f2[1]}
        common = {p: min(d1.get(p, 0), d2.get(p, 0)) for p in set(d1) | set(d2)}
        common = {p: m for p, m in common.items() if m > 0}
        uniq1 = {p: m - common.get(p, 0) for p, m in d1.items() if m > common.get(p, 0)}
        uniq2 = {p: m - common.get(p, 0) for p, m in d2.items() if m > common.get(p, 0)}
        print(f'  common: {len(common)} factors; uniq1: {len(uniq1)}, uniq2: {len(uniq2)}')
        for tag, d, lead in [('uniq1', uniq1, f1[0]), ('uniq2', uniq2, f2[0])]:
            print(f'  {tag} (lead {lead}):')
            for p, m in d.items():
                e = sp.expand(p)
                degs = (sp.degree(e, s3), sp.degree(e, s4)) if e.has(s3) or e.has(s4) else '-'
                print(f'   x{m} deg(s3,s4)={degs}: {str(e)[:130]}')
        store[f'N{i+1}'] = {'kind': 'ADD',
            'common': [[sp.srepr(p), m] for p, m in common.items()],
            'lead1': str(f1[0]), 'lead2': str(f2[0]),
            'uniq1': [[sp.srepr(p), m] for p, m in uniq1.items()],
            'uniq2': [[sp.srepr(p), m] for p, m in uniq2.items()]}
    print(f'  [{time.time()-t0:.1f}s]')
json.dump(store, open('t363_structured_factors_rep0.json','w'))
print('saved t363_structured_factors_rep0.json')
