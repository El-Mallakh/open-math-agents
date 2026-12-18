# t367: extract the three irreducible residual factors Q13,Q8,Q14 verbatim; structural stats.
import json, sympy as sp, pickle
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
SYMS=[s0,s1,s2,s3,s4]
ENV={'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
     'Rational':sp.Rational,'Symbol':lambda n:sp.Symbol(n),'pi':sp.pi}
def unp(s): return eval(s, ENV)
def tm(lead,cof):
    v=sp.Integer(int(lead))
    for srepr,m in cof: v*=unp(srepr)**int(m)
    return v
d=json.load(open('t363_structured_factors_rep0.json'))
# recompute R's and pull the OTHER factors
def subs_of(nk):
    t=d[nk]
    return [it[1] for it in t['factors'] if isinstance(it,list) and it[0]=='SUM'] if t['kind']=='prod' else [t]
def other_factors(nk, which):  # which = index of SUM subnode
    st=subs_of(nk)[which]
    R=sp.expand(tm(st['lead1'],st['cof1'])+tm(st['lead2'],st['cof2']))
    fac=sp.factor(R); items=fac.args if fac.is_Mul else (fac,)
    out=[]
    for it in items:
        if it.is_Number: continue
        b,e=it.as_base_exp()
        syms=b.free_symbols
        # OTHER = deg>=3 (kills are deg<=2 two-var or deg2 one-var)
        if len(syms)>=2 and sp.Poly(b,*SYMS).total_degree()>=3: out.append((sp.expand(b),int(e)))
    return out
Q13,_=other_factors('N1',0)[0]
Q8, e8 =other_factors('N2',1)[0]
Q14,_=other_factors('N3',0)[0]
print('Q13 deg',sp.Poly(Q13,*SYMS).total_degree(),'mult',1)
print('Q8  deg',sp.Poly(Q8,*SYMS).total_degree(),'mult',e8)
print('Q14 deg',sp.Poly(Q14,*SYMS).total_degree(),'mult',1)
for nm,Q in (('Q13',Q13),('Q8',Q8),('Q14',Q14)):
    print(nm,'per-var degs:',{str(v):sp.degree(sp.Poly(Q,v).as_expr(),v) if Q.has(v) else 0 for v in SYMS},
          'irreducible:',sp.factor(Q)==Q or not sp.factor(Q).is_Mul or all(f.is_Prime() if hasattr(f,'is_Prime') else True for f in sp.factor(Q).args))
print('gcd(Q13,Q8):',sp.gcd(Q13,Q8))
print('gcd(Q13,Q14):',sp.gcd(Q13,Q14))
print('gcd(Q8,Q14):',sp.gcd(Q8,Q14))
with open('t367_qs.pkl','wb') as f: pickle.dump({'Q13':Q13,'Q8':Q8,'Q14':Q14},f)
# also dump srepr for reassembly elsewhere
json.dump({n:sp.srepr(Q) for n,Q in (('Q13',Q13),('Q8',Q8),('Q14',Q14))},open('t367_qs_srepr.json','w'))
print('saved t367_qs.pkl / t367_qs_srepr.json')
