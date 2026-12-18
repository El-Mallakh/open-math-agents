# t367: scan ALL two-relation substitution loci for identity vanishing of (Q13,Q8,Q14).
import pickle, sympy as sp, itertools, json
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
S=[s0,s1,s2,s3,s4]
Q=pickle.load(open('t367_qs.pkl','rb'))
def ident_zero(subs,name):
    hits=[]
    for n in ('Q13','Q8','Q14'):
        P=sp.expand(Q[n].subs(subs))
        if P.is_zero: hits.append(n)
    if len(hits)==3: print(f'FAMILY {name}: ALL THREE identically zero')
    elif hits: print(f'       {name}: zeros in {hits}')
    return len(hits)==3
out=[]
# Type A: single coincidence s_j = s_i
for i,j in itertools.combinations(range(5),2):
    r=ident_zero({S[j]:S[i]},f'{{{S[i]}={S[j]}}}')
    if r: out.append(('coinc',i,j))
# Type B: double coincidence, disjoint pairs
els=list(range(5))
for (i,j),(k,l) in itertools.combinations([p for p in itertools.combinations(els,2)],2):
    if len({i,j,k,l})<4: continue
    r=ident_zero({S[j]:S[i],S[l]:S[k]},f'{{{S[i]}={S[j]}, {S[k]}={S[l]}}}')
    if r: out.append(('coinc2',(i,j),(k,l)))
# Type C: single antipodal s_j = -1/s_i
for i,j in itertools.combinations(range(5),2):
    P=sp.expand(sp.together(Q['Q8'].subs({S[j]:-1/S[i]})))
    num,_=sp.fraction(P)
    P13=sp.expand(sp.together(Q['Q13'].subs({S[j]:-1/S[i]}))); n13,_=sp.fraction(P13)
    P14=sp.expand(sp.together(Q['Q14'].subs({S[j]:-1/S[i]}))); n14,_=sp.fraction(P14)
    zs=[n for n,pp in (('Q13',n13),('Q8',num),('Q14',n14)) if pp.is_zero]
    if len(zs)==3: print(f'FAMILY {{ {S[i]}{S[j]}=-1 }}: ALL THREE'); out.append(('anti',i,j))
    elif zs: print(f'       {{{S[i]}{S[j]}=-1}}: zeros in {zs}')
# Type D: coincidence + antipodal on disjoint pairs
for (i,j),(k,l) in itertools.combinations([p for p in itertools.combinations(els,2)],2):
    if len({i,j,k,l})<4: continue
    subs={S[j]:S[i]}
    P8=sp.expand(sp.together(Q['Q8'].subs({**subs,S[l]:-1/S[k]}))); n8,_=sp.fraction(P8)
    P13=sp.expand(sp.together(Q['Q13'].subs({**subs,S[l]:-1/S[k]}))); n13,_=sp.fraction(P13)
    P14=sp.expand(sp.together(Q['Q14'].subs({**subs,S[l]:-1/S[k]}))); n14,_=sp.fraction(P14)
    zs=[n for n,pp in (('Q13',n13),('Q8',n8),('Q14',n14)) if pp.is_zero]
    if len(zs)==3: print(f'FAMILY {{{S[i]}={S[j]}, {S[k]}{S[l]}=-1}}: ALL THREE'); out.append(('mix',(i,j),(k,l)))
    elif zs: print(f'       {{{S[i]}={S[j]}, {S[k]}{S[l]}=-1}}: zeros in {zs}')
# Type E: B13 vs B14 identity check (slice big factors)
Q13s=sp.expand(sp.together(Q['Q13'].subs(s3,-1/s2))[0]) if False else None
num13,_=sp.fraction(sp.together(Q['Q13'].subs(s3,-1/s2)))
num14,_=sp.fraction(sp.together(Q['Q14'].subs(s3,-1/s2)))
f13=sp.factor(num13); f14=sp.factor(num14)
print()
print('slice num13 factor names:',[str(x)[:40] for x in (f13.args if f13.is_Mul else (f13,))])
print('slice num14 factor names:',[str(x)[:40] for x in (f14.args if f14.is_Mul else (f14,))])
json.dump({'families':str(out)},open('t367_familyscan.json','w'))
print('SCAN DONE')
