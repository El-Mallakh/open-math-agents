# t372: the 3 lagging K-factor slices {s0=s3}, {s2=s3}, {s3=s4}.
# For each slice: restrict M,Q13,Q8,Q14; build the DIVISIBILITY MATRIX of
# candidate locus factors (exact: factor c divides r  <=>  r|_{c=0} == 0 for
# linear/antipodal c). Also check factor-theorem prerequisites (subfamily
# vanishing) and factor out confirmed linear factors.
import pickle, json, sympy as sp
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q = pickle.load(open('t367_qs.pkl','rb'))
M = sp.sympify(json.load(open('t367_cap_M.json'))['M'])
gens = {'M': M, 'Q13': Q['Q13'], 'Q8': Q['Q8'], 'Q14': Q['Q14']}
# candidate factors of K (in the slice variables after substitution)
def antipodal_num(r, a, b):
    """numerator of r with b := -1/a cleared (tests (ab+1) | r)."""
    num = sp.together(r.subs(b, -sp.S(1)/a)).as_numer_denom()[0]
    return sp.expand(num)
CANDS = {  # name -> (vars, substitution) applied to restricted generator r
 's0-s1': lambda r,a: r.subs(a[1], a[0]),
 's0-s2': lambda r,a: r.subs(a[2], a[0]),
 's1-s2': lambda r,a: r.subs(a[2], a[1]),
 's1-s4': lambda r,a: r.subs(a[4], a[1]),
 's0-s4': lambda r,a: r.subs(a[4], a[0]),
 's2-s4': lambda r,a: r.subs(a[4], a[2]),
 's0s1+1': lambda r,a: antipodal_num(r, a[0], a[1]),
 's0s2+1': lambda r,a: antipodal_num(r, a[0], a[2]),
 's0s4+1': lambda r,a: antipodal_num(r, a[0], a[4]),
 's1s2+1': lambda r,a: antipodal_num(r, a[1], a[2]),
 's1s4+1': lambda r,a: antipodal_num(r, a[1], a[4]),
 's2s4+1': lambda r,a: antipodal_num(r, a[2], a[4]),
}
SLICES = {
 's0=s3': (s3, s0),   # substitute s3 := s0
 's2=s3': (s3, s2),   # s3 := s2
 's3=s4': (s4, s3),   # s4 := s3
}
out = {}
for slname, (to, fr) in SLICES.items():
    # variables remaining: all xs minus 'to'
    allv = [s0,s1,s2,s3,s4]
    rem = [v for v in allv if v is not to]
    # rename-free: just substitute and work with remaining symbols
    restr = {k: sp.expand(v.subs(to, fr)) for k, v in gens.items()}
    print(f'=== slice {slname}: restricted vars {[str(v) for v in rem]} ===')
    # factor-theorem prerequisite checks (subfamily vanishing)
    if slname == 's2=s3':
        # T1 subfamily: s4=s1 (and s3=s2 already): check g(s0,s1,s2,s2,s1) == 0
        print('  T1 subfamily vanishing (s4:=s1):',
              {k: restr[k].subs(s4, s1).is_zero for k in restr})
        # pull out (s4-s1): divide in s4, remainder must be (s4-s1)*W ... remainder at s4=s1 is 0
        for k, r in restr.items():
            q, rm = sp.div(sp.Poly(r, s4), sp.Poly(s4 - s1, s4), s4)
            print(f'  {k}: (s4-s1) divides:', rm.is_zero, '| quotient deg',
                  sp.Poly(q.as_expr(), *rem).total_degree() if not q.is_zero else 0)
    if slname == 's3=s4':
        print('  {s2=s3=s4} subfamily vanishing (s2:=s3):',
              {k: restr[k].subs(s2, s3).is_zero for k in restr})
        print('  {s1=s2=s3=s4} diag subfamily (s1:=s0? no: s2:=s1,s0... check all-equal s0):',
              {k: restr[k].subs(s2, s0).subs(s1, s0).subs(s4, s3).subs(s3, s0).is_zero for k in restr})
    if slname == 's0=s3':
        # T1 ∩ slice: {s3=s0, s4=s1, s2=s3=s0}: check g(s0,s1,s0,s0,s1)
        print('  T1-intersection vanishing (s1:=? s2:=s0, s4:=s1):',
              {k: restr[k].subs(s2, s0).subs(s4, s1).is_zero for k in restr})
        print('  all-equal diag (s1:=s0,s2:=s0,s4:=s0):',
              {k: restr[k].subs(s1, s0).subs(s2, s0).subs(s4, s0).is_zero for k in restr})
    # divisibility matrix
    mat = {}
    for k, r in restr.items():
        row = {}
        for cn, cf in CANDS.items():
            # adapt candidate to remaining vars (skip if a var was substituted out)
            try:
                v = cf(r, {0:s0,1:s1,2:s2,3:s3,4:s4} | ({3:fr} if to is s3 else {}) | ({4:fr} if to is s4 else {}))
            except Exception:
                v = sp.nan
            try: row[cn] = bool(sp.expand(v).is_zero)
            except Exception: row[cn] = False
        mat[k] = row
        divs = [cn for cn, b in row.items() if b]
        print(f'  {k} divisible by:', divs)
    out[slname] = mat
json.dump(out, open('t372_slice_matrix.json','w'), indent=1)
print('saved t372_slice_matrix.json')
