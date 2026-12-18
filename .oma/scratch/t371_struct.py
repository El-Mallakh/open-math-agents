# t371 structural facts (exact):
# (1) T1 membership, constructive: each generator g satisfies
#     g = (s4-s1)*B_g + (s3-s2)*V_g  with B_g = g div (s4-s1) (rem 0),
#     V_g = t370 slice quotient. => I = <M,Q13,Q8,Q14> subset ideal(T1),
#     i.e. V(T1) subset V(I): the T1 family is INSIDE the coexistence variety.
# (2) Locus product K: degree/term count (certificate target for the future
#     radical-membership upgrade K in sqrt(I)).
import pickle, json, sympy as sp
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
Q = pickle.load(open('t367_qs.pkl','rb'))
M = sp.sympify(json.load(open('t367_cap_M.json'))['M'])
quots = json.load(open('t370_slice14_quots.json'))
gens = {'M': M, 'Q13': Q['Q13'], 'Q8': Q['Q8'], 'Q14': Q['Q14']}
ok = True
for name, g in gens.items():
    g4 = sp.Poly(sp.expand(g), s4)
    q, r = sp.div(g4, sp.Poly(s4 - s1, s4), s4)   # divide in s4; rem = g|_{s4=s1}
    B = q.as_expr()
    Vs = sp.sympify(quots[name])                  # t370 quotient: g|_{s4=s1} = (s3-s2)*Vs
    assert sp.expand(r.as_expr() - (s3 - s2)*Vs).is_zero, (name, 'rem != (s3-s2)*V')
    ident = sp.expand(g - ((s4 - s1)*B + (s3 - s2)*Vs))
    print(name, '| B deg', sp.Poly(B, s0,s1,s2,s3,s4).total_degree(),
          '| V deg', sp.Poly(Vs, s0,s1,s2,s3).total_degree(),
          '| membership identity exact:', ident.is_zero)
    ok = ok and ident.is_zero
LOCUS = [(s0-s1),(s0-s2),(s1-s2),(s1-s4),(s0-s3),(s2-s3),(s3-s4),
         (s0*s3+1),(s1*s3+1),(s2*s4+1),(s0*s4+1),(s0*s2+1),(s0*s1+1)]
K = sp.expand(sp.prod(LOCUS))
KP = sp.Poly(K, s0,s1,s2,s3,s4)
print('K total degree:', KP.total_degree(), '| K monomial count:', len(KP.as_dict()))
json.dump({'all_memberships_exact': ok, 'K_degree': KP.total_degree(),
           'K_monomials': len(KP.as_dict())}, open('t371_struct_result.json','w'), indent=1)
print('saved t371_struct_result.json')
