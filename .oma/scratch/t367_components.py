# t367: component-structure tests - which loci make (Q13,Q8,Q14) vanish IDENTICALLY?
import pickle, sympy as sp, random, json
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
a,b,c = sp.symbols('a b c')
Q=pickle.load(open('t367_qs.pkl','rb'))
def identically_zero_on(subs_dict, name):
    outs={}
    for n in ('Q13','Q8','Q14'):
        P=sp.expand(Q[n].subs(subs_dict))
        outs[n]= P.is_zero
    print(f'{name}: ', {k:('IDENTICALLY ZERO' if v else 'not zero') for k,v in outs.items()})
    return outs
res={}
# T1: {s1=s4, s2=s3}  (hit03/06/12/07 pattern)
res['T1_s1eqs4_s2eqs3']=identically_zero_on({s4:s1, s3:s2},'T1 {s1=s4, s2=s3}')
# T1b: {s2=s3} alone
res['T1b_s2eqs3']=identically_zero_on({s3:s2},'T1b {s2=s3}')
# T1c: {s1=s4} alone
res['T1c_s1eqs4']=identically_zero_on({s4:s1},'T1c {s1=s4}')
# T3: {s1=s2=s4}  (hit00/08/16 pattern)
res['T3_s1eqs2eqs4']=identically_zero_on({s2:s1, s4:s1},'T3 {s1=s2=s4}')
# T4: {s0=s1}  (hit05 pattern)
res['T4_s0eqs1']=identically_zero_on({s1:s0},'T4 {s0=s1}')
# T7: {s0=-1/s1, s1=s2=s4} (hit00 refined: s0*s1+1=0)
res['T7']=identically_zero_on({s0:-1/s1, s2:s1, s4:s1},'T7 {s0s1=-1, s1=s2=s4}')
# T8: full diagonal
res['T8_diag']=identically_zero_on({s1:s0,s2:s0,s3:s0,s4:s0},'T8 diagonal')
# T5: hit13 pattern {s2*s3+1=0}: substitute s3=-1/s2, clear denominators, look for common factor
print()
for n in ('Q13','Q8','Q14'):
    P=Q[n].subs(s3,-1/s2)
    num,den=sp.fraction(sp.together(P))
    print(n,'on {s2s3=-1}: num deg in s2:',sp.Poly(num,s2).degree(),' identically zero:',sp.expand(num).is_zero)
    globals()[f'P5_{n}']=sp.expand(num*sp.LC(sp.Poly(num,s2),s2)**0)  # keep as-is
P13=sp.expand(Q['Q13'].subs(s3,-1/s2)*s2**13); P8=sp.expand(Q['Q8'].subs(s3,-1/s2)*s2**8); P14=sp.expand(Q['Q14'].subs(s3,-1/s2)*s2**14)
print('P13 zero?',P13.is_zero,'P8 zero?',P8.is_zero,'P14 zero?',P14.is_zero)
g138=sp.gcd(sp.Poly(P13,s0,s1,s2,s4),sp.Poly(P8,s0,s1,s2,s4)).as_expr()
print('gcd(P13,P8) =',sp.factor(g138) if not g138.is_one else 1)
gall=sp.gcd(g138,sp.Poly(P14,s0,s1,s2,s4)).as_expr() if not g138.is_one else sp.Integer(1)
print('gcd(all three on slice) =',sp.factor(gall) if not gall.is_one else 1)
# also: does s2*s3+1 divide any Q?
for n in ('Q13','Q8','Q14'):
    r=sp.rem(sp.Poly(Q[n],s3),sp.Poly(s2*s3+1,s3)).as_expr()
    print(n,'mod (s2s3+1):',sp.factor(sp.expand(r)) if not sp.expand(r).is_zero else 0)
json.dump({k:{kk:bool(vv) for kk,vv in v.items()} for k,v in res.items()},open('t367_components.json','w'),indent=1)
