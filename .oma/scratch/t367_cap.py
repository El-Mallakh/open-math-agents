# t367: the cap equation M on the discovered families + factorization.
import sympy as sp, json
s0,s1,s2,s3,s4 = sp.symbols('s0 s1 s2 s3 s4')
cf = json.load(open('t362_sbsb_rep0_capfactor.json'))['cap_factored']
ENV={'Add':sp.Add,'Mul':sp.Mul,'Pow':sp.Pow,'Integer':sp.Integer,'Rational':sp.Rational,
     'Symbol':lambda n:{'s0':s0,'s1':s1,'s2':s2,'s3':s3,'s4':s4}[n],'pi':sp.pi}
cap=sp.expand(eval(cf))  # plain expr string; s0..s4 in module scope
prod = sp.Integer(-8)*(s0**2+1)*(s1**2+1)*(s2**2+1)*(s3**2+1)*(s4**2+1)
M = sp.cancel(sp.expand(cap)/prod)
if isinstance(M, sp.Poly): M = M.as_expr()
M = sp.expand(M)
print('M deg:', sp.Poly(M,s0,s1,s2,s3,s4).total_degree())
fac=sp.factor(M)
print('M FACTORED:')
items=fac.args if fac.is_Mul else (fac,)
for it in items:
    b,e=(it.as_base_exp() if not it.is_Number else (it,1))
    print('  ',e,'x',str(b)[:100])
json.dump({'M':sp.srepr(M),'M_factored':sp.srepr(fac)},open('t367_cap_M.json','w'))
# --- test M on the families ---
def test(subs,name):
    P=sp.expand(M.subs(subs))
    print(f'M on {name}:', 'IDENTICALLY ZERO' if P.is_zero else f'not zero (sample check)')
    return P.is_zero
test({s4:s1,s3:s2},'T1 {s1=s4,s2=s3}')
test({s1:s0,s2:s0,s3:s0,s4:s0},'diagonal')
test({s0:-1/s1,s2:s1,s4:s1},'T7 {s0s1=-1,s1=s2=s4}')
test({s3:s2},'  {s2=s3}')
test({s4:s1},'  {s1=s4}')
test({s1:s0},'  {s0=s1}')
test({s4:-1/s0},'  {s0s4=-1}')
test({s2:-1/s3},'  {s2s3=-1}')
# hit15 pattern: {s2=s3, s0s4=-1}
test({s3:s2,s4:-1/s0},'  {s2=s3, s0s4=-1}')
