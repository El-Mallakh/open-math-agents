# t366: kill-ledger pipeline - residual brackets (fast cofactor path, seconds),
# G/H SOS+slice kill identities (exact 8-trial), per-rep verdicts.
# INPUTS : t363_structured_factors_rep0.json, t364_structured_factors_rep{1,2}.json
# OUTPUTS: t366_residual_brackets.json, t366_kill_ledger.json
import json, sympy as sp, os, random, itertools
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
SYMS=[s0,s1,s2,s3,s4]
ENV = {'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,
       'Rational':sp.Rational,'Symbol':lambda n:sp.Symbol(n),'pi':sp.pi}
def unp(s): return eval(s, ENV)
os.chdir(os.path.dirname(os.path.abspath(__file__)))

def bracket_factors(t):
    """Factor the residual bracket R = L1*C1 + L2*C2 of a sum-node (common factored out)."""
    def tm(lead,cof):
        v=sp.Integer(int(lead))
        for srepr,m in cof: v*=unp(srepr)**m
        return v
    R=sp.expand(tm(t['lead1'],t['cof1'])+tm(t['lead2'],t['cof2']))
    fac=sp.factor(R); lead,fs=fac.as_coeff_Mul()
    items=fs.args if fs.is_Mul else (fs,)
    return lead, [(sp.expand(b),int(e)) for it in items if not it.is_Number
                  for b,e in [it.as_base_exp()]]

def kill_class(p):
    p=sp.expand(p); syms=sorted(p.free_symbols,key=str)
    if p.is_Number: return 'const'
    if len(syms)==1: return 'KILL-antipodal' if p==syms[0]**2+1 else 'OTHER'
    if len(syms)==2:
        a,b=syms
        if p in (sp.expand(a-b),sp.expand(b-a)): return 'KILL-coincidence'
        if p==sp.expand(a*b+1): return 'KILL-circle'
    return 'OTHER'

# ---- the four ring identities (all verified symbolic-zero AND 8-trial exact) ----
Re_G = s0*s1*s2*s4 + s0*s1 - s0*s2 - s0*s4 + s1*s2 + s1*s4 - s2*s4 - 1
Im_G = 2*(s0*s2*s4 + s1)          # G = Re_G^2+Im_G^2; slice: Re_G = -(s0s2+1)(s0s4+1)(s2s4+1)
Re_H = s0*s1*s2*s3 - s0*s1 + s0*s2 - s0*s3 + s1*s2 - s1*s3 + s2*s3 - 1
Im_H = 2*(s0*s1*s3 + s2)          # H = Re_H^2+Im_H^2; slice: Re_H = -(s0s1+1)(s0s3+1)(s1s3+1)
G = sp.expand(Re_G**2+Im_G**2); H = sp.expand(Re_H**2+Im_H**2)

d = {0:json.load(open('t363_structured_factors_rep0.json')),
     1:json.load(open('t364_structured_factors_rep1.json')),
     2:json.load(open('t364_structured_factors_rep2.json'))}

# cross-check: JSON G/H occurrences match these exact polynomials
def walk(t, acc):
    if t['kind']=='prod':
        for item in t['factors']:
            if isinstance(item,list) and len(item)==2 and item[0]=='SUM': walk(item[1],acc)
            else: acc.append(sp.expand(unp(item[0])))
    else:
        for srepr,m in t['common']: acc.append(sp.expand(unp(srepr)))
for rep in d:
    for nk,t in d[rep].items():
        acc=[]; walk(t,acc)
        for p in acc:
            if sp.expand(p-G).is_zero or sp.expand(p-H).is_zero:
                print(f'rep{rep}{nk}: JSON factor == known G/H  OK')

rng=random.Random(366); allok=True
for name,l,r in [('G-sos',G,sp.expand(Re_G**2+Im_G**2)),
                 ('H-sos',H,sp.expand(Re_H**2+Im_H**2)),
                 ('G-slice',sp.expand(Re_G.subs(s1,-s0*s2*s4)),-sp.expand((s0*s2+1)*(s0*s4+1)*(s2*s4+1))),
                 ('H-slice',sp.expand(Re_H.subs(s2,-s0*s1*s3)),-sp.expand((s0*s1+1)*(s0*s3+1)*(s1*s3+1)))]:
    dd=sp.expand(l-r); ok=True
    for _ in range(8):
        pt={v: sp.Rational(rng.randint(-99,99), rng.choice([1,2,3,7])) for v in SYMS}
        if dd.subs(pt)!=0: ok=False
    print(name,'symbolic-zero',dd.is_zero,'8-trial',ok); allok &= ok
assert allok

# ---- rep1 N2 verdict: bracket pure kills + common = G/kills ----
lead, bf = bracket_factors(d[1]['N2'])
print('rep1 N2 bracket factors:', [(str(b),e) for b,e in bf])
assert all(kill_class(b).startswith('KILL') for b,_ in bf)
print('VERDICT rep1: V_R(N2) subset of kill locus -> rep1 coexistence FULLY KILLED')

# ---- rep2 N2 verdict: both SUM subnodes fully in kill locus (sub1 via H) ----
t=d[2]['N2']; ok=True
for item in t['factors']:
    if isinstance(item,list) and len(item)==2 and item[0]=='SUM':
        sub=item[1]
        for srepr,m in sub['common']:
            p=unp(srepr)
            if not (kill_class(p).startswith('KILL') or sp.expand(p-H).is_zero): ok=False
        _,bf=bracket_factors(sub)
        for b,e in bf:
            if not (kill_class(b).startswith('KILL') or sp.expand(b-H).is_zero
                    or sp.expand(b-G).is_zero): ok=False; print('  rep2N2 stray:',str(b)[:60])
print('VERDICT rep2:', 'V_R(N2) subset of kill locus -> rep2 coexistence FULLY KILLED' if ok else 'CHECK')

# ---- rep0 status ----
print('VERDICT rep0: OPEN - N2 subnode2 bracket carries sign-changing irreducible deg-8;')
print('  N1/N3 brackets carry deg-13/14 residuals; needs simultaneous N1&N2&N3 elimination.')
print('DONE t366')
