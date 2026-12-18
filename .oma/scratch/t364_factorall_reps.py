# t364: run the t363c structured factor builder on rep1/rep2 (parameterized),
# plus inline random-point reconstruction verification (exact rational, L46:
# comparator includes the common factor g).
import sympy as sp, json, time, os, random
REP = os.environ.get('T364_REP', 'rep1')
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
SYM = {'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}
ns = {}
exec(open(f't362_sbsb_{REP}_ratios.py').read(), ns)
def mk(raw):
    return eval(raw, {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
        'Rational':sp.Rational,'Symbol':lambda n:SYM[n],'pi':sp.pi})
N = [sp.together(mk(r)).as_numer_denom()[0] for r in ns['RATIOS_REPR']]

def fl_safe(e):
    if e.is_Add: return None
    lead, fl = sp.factor_list(e)
    return lead, fl

def rec(e, depth=0):
    if e.is_Add and len(e.args) == 2:
        t1, t2 = e.args
        r1, r2 = fl_safe(t1), fl_safe(t2)
        if r1 is None or r2 is None:
            raise RuntimeError(f'sum-term not product at depth {depth}')
        d1 = {}
        for p, m in r1[1]:
            k = sp.factor(p); d1[k] = d1.get(k, 0) + m   # L45: sum mults
        d2 = {}
        for p, m in r2[1]:
            k = sp.factor(p); d2[k] = d2.get(k, 0) + m
        common = {p: min(d1.get(p, 0), d2.get(p, 0)) for p in set(d1)|set(d2)}
        common = {p: m for p, m in common.items() if m > 0}
        def cofactor(d):
            out = []
            for p, m in d.items():
                mm = m - common.get(p, 0)
                if mm > 0: out.append([sp.srepr(p), int(mm)])
            return out
        return {'kind':'sum','lead1':str(r1[0]),'lead2':str(r2[0]),
                'common':[[sp.srepr(p),int(m)] for p,m in common.items()],
                'cof1':cofactor(d1),'cof2':cofactor(d2)}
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

ENV = {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
       'Rational':sp.Rational,'Symbol':lambda n:SYM[n],'pi':sp.pi}
def unp(srepr): return eval(srepr, ENV)

def ev_tree(tree, pt):
    """evaluate a factor-tree dict at point pt (dict sym->Rational); L46: g included."""
    if tree['kind'] == 'prod':
        v = sp.Rational(eval(tree['lead'], ENV)) if tree['lead'] not in ('1','-1') else sp.Integer(int(tree['lead']))
        for item in tree['factors']:
            if isinstance(item, tuple):  # ('SUM', sub)
                v *= ev_tree(item[1], pt)
            else:
                v *= ev_tree({'kind':'prod','lead':'1','factors':[[item[0], item[1]]]}, pt)
        return v
    # sum: t1 + t2 with per-term leads and (common * cof) factors
    def term(lead, cof):
        v = sp.Rational(int(lead))
        for srepr, m in tree['common'] + cof:
            p = unp(srepr)
            v *= p.subs(pt)**int(m)
        return v
    return term(tree['lead1'], tree['cof1']) + term(tree['lead2'], tree['cof2'])

out = {}
for i, n in enumerate(N):
    t0 = time.time()
    print(f'=== {REP} N{i+1}')
    out[f'N{i+1}'] = rec(n)
    print(f'  built [{time.time()-t0:.1f}s]')
json.dump(out, open(f't364_structured_factors_{REP}.json','w'))

# ---- verification: 8 random rational trials, exact equality ----
random.seed(20261218 + int(REP[-1]))
vals = [sp.Rational(p,q) for p,q in [(3,7),(-5,2),(11,3),(17,-4),(2,9),(-13,5),(7,2),(-21,8),(1,3),(25,-6)]]
ok = True
for trial in range(8):
    pt = {v: random.choice(vals) for v in SYM}
    for i, n in enumerate(N):
        lhs = ev_tree(out[f'N{i+1}'], pt)
        rhs = n.subs(pt)
        if sp.nsimplify(lhs) != rhs:
            ok = False
            print(f'MISMATCH trial{trial} N{i+1}: {lhs} vs {rhs}')
print('VERIFY', 'GREEN' if ok else 'RED', f'({REP})')
json.dump({'rep': REP, 'verify': 'GREEN' if ok else 'RED', 'trials': 8},
          open(f't364_tree_verify_{REP}.json','w'))
