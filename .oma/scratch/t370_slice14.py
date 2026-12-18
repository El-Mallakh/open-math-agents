# t370: the {s1=s4} slice gap (t369 L57 follow-up).
# Structure claim: the FULL system {M,Q13,Q8,Q14} vanishes identically on
# T1={s1=s4, s2=s3} (t367 familyscan). Hence each restricted generator
# g|_{s4:=s1}(s0,s1,s2,s3) vanishes at s3=s2 => (s3-s2) | g|  (factor theorem).
# So the slice system = (s3-s2)*(A,B,C,D): solutions are T1 (p3=p4, degenerate
# by t369 coincide_p3_p4_T1) OR common zeros of the quotients (A,B,C,D).
# This script: verifies divisibility, computes quotients, factors them, and
# scans for FURTHER kill/locus factors inside the quotients.
import pickle, json, sympy as sp
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q = pickle.load(open('t367_qs.pkl','rb'))
M = sp.sympify(json.load(open('t367_cap_M.json'))['M'])
gens = {'M': M, 'Q13': Q['Q13'], 'Q8': Q['Q8'], 'Q14': Q['Q14']}
out = {}
for name, g in gens.items():
    r = sp.expand(g.subs(s4, s1))           # slice restriction s4 := s1
    r = sp.Poly(r, s0, s1, s2, s3)
    # factor theorem: remainder of division by (s3 - s2) must vanish
    q, rem = sp.div(r, sp.Poly(s3 - s2, s3), s3)
    print(name, '| slice deg', r.total_degree(), '| (s3-s2) divides:', rem.is_zero,
          '| quotient deg', q.total_degree())
    if rem.is_zero:
        qq = sp.factor(q.as_expr())
        out[name] = str(qq)
        # quick scan: linear factors of the quotient in each var
        fl = sp.factor_list(q.as_expr())
        lin = [str(f) for f, m in fl[1] if sp.Poly(f, s0, s1, s2, s3).total_degree() == 1]
        print('   quotient linear factors:', lin if lin else 'NONE')
json.dump(out, open('t370_slice14_quots.json', 'w'), indent=1)
print('saved t370_slice14_quots.json')
