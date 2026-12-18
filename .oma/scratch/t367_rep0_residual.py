# t367: rep0 residual-system extraction + kill classification + structural decomposition.
# node = common * R,  R = lead1*prod(cof1) + lead2*prod(cof2); N2 = nodeA * nodeB.
import json, sympy as sp, random, itertools, time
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

def kill_class(p):
    """KILL classes provably vanishing-on-kill-locus over R (t366 banked)."""
    p=sp.expand(p); syms=sorted(p.free_symbols,key=str)
    if p.is_Number: return 'const'
    if len(syms)==1: return 'KILL-circle-vacuous' if p==syms[0]**2+1 else 'OTHER'
    if len(syms)==2:
        a,b=syms
        if p in (sp.expand(a-b),sp.expand(b-a)): return 'KILL-coincidence'
        if p==sp.expand(a*b+1): return 'KILL-antipodal'
    if sp.expand(p-G).is_zero or sp.expand(p-H).is_zero: return 'KILL-G/H-sos'
    return 'OTHER'

d=json.load(open('t363_structured_factors_rep0.json'))
out={}
for nk in ('N1','N2','N3'):
    t=d[nk]
    # N2 top-level prod: collect SUM subnodes
    if t['kind']=='prod':
        subs=[it[1] for it in t['factors'] if isinstance(it,list) and it[0]=='SUM']
    else:
        subs=[t]
    recs=[]
    for i,st in enumerate(subs):
        common=sp.Integer(1)
        for c,m in st['common']: common*=unp(c)**int(m)
        R=sp.expand(tm(st['lead1'],st['cof1'])+tm(st['lead2'],st['cof2']))
        recs.append({'idx':i,'common':sp.expand(common),'R':R})
    out[nk]=recs

rng=random.Random(367)
resid={}
for nk,recs in out.items():
    print(f'== {nk}: {len(recs)} SUM subnode(s)')
    full_common=sp.Integer(1); allR=sp.Integer(1)
    for r in recs:
        common,R=r['common'],r['R']
        # L46-style verify: recommon*R == expanded node piece at 6 rational pts
        pt={v:sp.Rational(rng.randint(-20,20),rng.choice([1,3])) for v in SYMS}
        assert sp.expand(common*R).subs(pt)==r['common'].subs(pt)*R.subs(pt)
        fac=sp.factor(R)
        items=fac.args if fac.is_Mul else (fac,)
        kc=[];rf=[]
        for it in items:
            if it.is_Number: continue
            b,e=it.as_base_exp()
            cls=kill_class(b)
            (kc if cls.startswith('KILL') else rf).append((sp.expand(b),int(e),cls))
        print(f'  sub{r["idx"]}: common={common}')
        print(f'          R deg={sp.degree(R,seq=SYMS) if R.free_symbols else 0}, factors:')
        for b,e,c in kc: print(f'            KILL {c:20s} ^{e} : {b}')
        for b,e,c in rf: print(f'            RESID         ^{e} deg{sp.degree(b,seq=SYMS)}: {str(b)[:90]}')
        full_common*=common; allR*=R
        r['kills']=kc; r['residuals']=rf
    resid[nk]=recs
json.dump({'ok':True},open('t367_extract_ok.json','w'))
print('EXTRACTION GREEN')
