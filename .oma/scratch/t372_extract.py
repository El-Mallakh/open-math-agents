# t372: exact residual extraction per slice (clean rewrite).
# Divide out each matrix-confirmed covered factor (with multiplicity, max 3),
# then factor the residual. Linear factor (a-b): divide as poly in a.
# Antipodal (ab+1): divide as poly in b over Q(a), then cancel.
import pickle, json, sympy as sp
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q = pickle.load(open('t367_qs.pkl','rb'))
M = sp.sympify(json.load(open('t367_cap_M.json'))['M'])
gens = {'M': M, 'Q13': Q['Q13'], 'Q8': Q['Q8'], 'Q14': Q['Q14']}
def div_out(r, kind, a, b):
    if kind == 'lin':
        P, C, v = sp.Poly(r, a), sp.Poly(a - b, a), a
    else:
        P, C, v = sp.Poly(r, b), sp.Poly(a*b + 1, b), b
    q, rm = sp.div(P, C, v)
    if rm.is_zero:
        return sp.cancel(q.as_expr())
    return None
SL = {
 's0=s3': (s3, s0, {'M': [('s1-s2','lin',s1,s2), ('s1-s4','lin',s1,s4), ('s2s4+1','anti',s2,s4)],
                    'Q13': [], 'Q8': [], 'Q14': []}),
 's2=s3': (s3, s2, {'M': [('s0-s1','lin',s0,s1), ('s4-s1','lin',s4,s1), ('s0s4+1','anti',s0,s4)],
                    'Q13': [('s4-s1','lin',s4,s1), ('s0s1+1','anti',s0,s1), ('s0s2+1','anti',s0,s2), ('s0s4+1','anti',s0,s4)],
                    'Q8':  [('s4-s1','lin',s4,s1), ('s0s4+1','anti',s0,s4)],
                    'Q14': [('s4-s1','lin',s4,s1), ('s1-s2','lin',s1,s2), ('s0s1+1','anti',s0,s1), ('s0s2+1','anti',s0,s2), ('s0s4+1','anti',s0,s4)]}),
 's3=s4': (s4, s3, {'M': [('s0-s1','lin',s0,s1), ('s1-s2','lin',s1,s2), ('s0s2+1','anti',s0,s2)],
                    'Q13': [('s0s3+1','anti',s0,s3)],
                    'Q8':  [('s1-s2','lin',s1,s2), ('s0s2+1','anti',s0,s2)],
                    'Q14': []}),
}
res_out = {}
for slname, (to, fr, cov) in SL.items():
    print(f'=== {slname} ===')
    for gname, g in gens.items():
        r = sp.expand(g.subs(to, fr))
        took = []
        for fname, kind, a, b in cov[gname]:
            for mult in range(3):
                r2 = div_out(r, kind, a, b)
                if r2 is None: break
                r = r2; took.append(f'{fname}' + (f'^{mult+1}' if mult else ''))
        vs = sorted(r.free_symbols, key=str)
        deg = sp.Poly(r, *vs).total_degree() if vs and not r.is_zero else 0
        rf = sp.factor(r) if deg > 0 else r
        print(f'  {gname}: took {took} | residual deg {deg}')
        print(f'    residual: {str(rf)[:200]}')
        res_out[f'{slname}/{gname}'] = {'took': took, 'deg': deg, 'residual': str(rf)}
json.dump(res_out, open('t372_residuals.json','w'), indent=1)
print('saved t372_residuals.json')
