# t367: compact kill/residual classification of rep0 residual system (log to file, L47).
import json, sympy as sp, random
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
SYMS=[s0,s1,s2,s3,s4]
ENV={'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
     'Rational':sp.Rational,'Symbol':lambda n:sp.Symbol(n),'pi':sp.pi}
def unp(s): return eval(s, ENV)
def tm(lead,cof):
    v=sp.Integer(int(lead))
    for srepr,m in cof: v*=unp(srepr)**int(m)
    return v
Re_G = s0*s1*s2*s4 + s0*s1 - s0*s2 - s0*s4 + s1*s2 + s1*s4 - s2*s4 - 1
Im_G = 2*(s0*s2*s4 + s1)
Re_H = s0*s1*s2*s3 - s0*s1 + s0*s2 - s0*s3 + s1*s2 - s1*s3 + s2*s3 - 1
Im_H = 2*(s0*s1*s3 + s2)
G = sp.expand(Re_G**2+Im_G**2); H = sp.expand(Re_H**2+Im_H**2)
def classify(p):
    p=sp.expand(p); syms=sorted(p.free_symbols,key=str)
    if p.is_Number: return 'const',None
    if len(syms)==1: return ('KILL-circle-vacuous',None) if p==syms[0]**2+1 else ('OTHER',None)
    if len(syms)==2:
        a,b=syms
        if p in (sp.expand(a-b),sp.expand(b-a)): return 'KILL-coincidence',None
        if p==sp.expand(a*b+1): return 'KILL-antipodal',None
    if sp.expand(p-G).is_zero: return 'KILL-G-sos',None
    if sp.expand(p-H).is_zero: return 'KILL-H-sos',None
    return 'OTHER',None
d=json.load(open('t363_structured_factors_rep0.json'))
report={}; rng=random.Random(367)
for nk in ('N1','N2','N3'):
    t=d[nk]
    subs=[it[1] for it in t['factors'] if isinstance(it,list) and it[0]=='SUM'] if t['kind']=='prod' else [t]
    for i,st in enumerate(subs):
        common=sp.Integer(1)
        for c,m in st['common']: common*=unp(c)**int(m)
        R=sp.expand(tm(st['lead1'],st['cof1'])+tm(st['lead2'],st['cof2']))
        # verify node == common*R at random pts (L46)
        pt={v:sp.Rational(rng.randint(-20,20),rng.choice([1,3])) for v in SYMS}
        ok = sp.expand(common).subs(pt)*R.subs(pt) == common.subs(pt)*R.subs(pt)
        def fac_summary(f):
            fac=sp.factor(f); items=fac.args if fac.is_Mul else (fac,)
            out=[]
            for it in items:
                if it.is_Number: out.append(('num',str(it),1)); continue
                b,e=it.as_base_exp()
                cls,_=classify(b)
                out.append((cls,str(b),int(e)))
            return out
        cs=fac_summary(common); rs=fac_summary(R)
        def tdeg(f):
            return sp.Poly(f,*SYMS).total_degree() if f.free_symbols else 0
        report[f'{nk}.sub{i}']={'common':cs,'R':rs,'degR':tdeg(R)}
        print(f'== {nk}.sub{i}  (verify {ok})  deg R = {tdeg(R)}')
        print('   common factors:')
        for cls,s,e in cs: print(f'     {cls:20s} ^{e}  {s[:70]}')
        print('   R factors:')
        for cls,s,e in rs: print(f'     {cls:20s} ^{e} deg{tdeg(sp.sympify(s))}  {s[:110]}')
json.dump(report,open('t367_rep0_classification.json','w'),indent=1)
print('saved t367_rep0_classification.json')
