# t363c: fully recursive structured factorization - every 2-term Add gets the
# term-wise-gcd treatment (no direct factor() on big sums anywhere).
import sympy as sp, json, time
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
ns = {}
exec(open('t362_sbsb_rep0_ratios.py').read(), ns)
def mk(raw):
    return eval(raw, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
        'Rational':sp.Rational,'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n],'pi':sp.pi})
N = [sp.together(mk(r)).as_numer_denom()[0] for r in ns['RATIOS_REPR']]

def fl_safe(e):
    """factor a term that is a structured Mul/product; only call factor_list on
    non-sum expressions. Returns (lead, [(poly, mult)]) or None if it's a sum."""
    if e.is_Add: return None
    lead, fl = sp.factor_list(e)
    return lead, fl

def rec(e, depth=0):
    """returns dict: {'kind':'prod','lead':..,'factors':[[srepr,m],...]}
                    or {'kind':'sum','c1':[lead,fl],'c2':[lead,fl],
                        'common':[[srepr,m]], 'R1':.., 'R2':.. cofactor reprs}"""
    ind = '  '*depth
    if e.is_Add and len(e.args) == 2:
        t1, t2 = e.args
        r1, r2 = fl_safe(t1), fl_safe(t2)
        if r1 is None or r2 is None:
            # a term is itself a sum: recurse into it first via distributivity-free
            # trick: factor the term's inner structure recursively
            raise RuntimeError(f'sum-term not product at depth {depth}: {str(t1)[:80]}')
        d1 = {}
        for p, m in r1[1]:
            k = sp.factor(p); d1[k] = d1.get(k, 0) + m
        d2 = {}
        for p, m in r2[1]:
            k = sp.factor(p); d2[k] = d2.get(k, 0) + m
        common = {p: min(d1.get(p, 0), d2.get(p, 0)) for p in set(d1)|set(d2)}
        common = {p: m for p, m in common.items() if m > 0}
        # cofactors after dividing out common (exact, keep factored)
        def cofactor(r, d):
            out = []
            for p, m in d.items():
                mm = m - common.get(p, 0)
                if mm > 0: out.append([sp.srepr(p), int(mm)])
            return out
        c1 = cofactor(r1, d1); c2 = cofactor(r2, d2)
        print(f'{ind}SUM: common {len(common)}, cof1 {len(c1)}, cof2 {len(c2)}')
        for p, m in sorted(common.items(), key=lambda kv: str(kv[0])):
            pp = sp.expand(kv0(kv0) if False else p)
            print(f'{ind}  common x{m}: {str(pp)[:150]}')
        for tag, cc, lead in [('cof1', c1, r1[0]), ('cof2', c2, r2[0])]:
            print(f'{ind}  {tag} lead={lead}:')
            for srepr_, m in cc:
                p = sp.sympify(eval(srepr_, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,
                    'Integer':sp.Integer,'Rational':sp.Rational,
                    'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n]}))
                print(f'{ind}    x{m} {str(sp.expand(p))[:150]}')
        return {'kind':'sum','lead1':str(r1[0]),'lead2':str(r2[0]),
                'common':[[sp.srepr(p),int(m)] for p,m in common.items()],
                'cof1':c1,'cof2':c2}
    if e.is_Mul:
        lead = sp.Integer(1); factors = []
        for a in e.args:
            if a.is_Add and len(a.args) == 2:
                factors.append(('SUM', rec(a, depth+1)))
            else:
                la, fl = fl_safe(a)
                lead *= la
                factors += [[sp.srepr(p), m] for p, m in fl]
        return {'kind':'prod','lead':str(lead),'factors':factors}
    la, fl = fl_safe(e)
    return {'kind':'prod','lead':str(la),'factors':[[sp.srepr(p),m] for p,m in fl]}

out = {}
for i, n in enumerate(N):
    t0 = time.time()
    print(f'=== N{i+1}')
    out[f'N{i+1}'] = rec(n)
    print(f'  [{time.time()-t0:.1f}s]')
json.dump(out, open('t363_structured_factors_rep0.json','w'))
print('saved')
