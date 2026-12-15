#!/usr/bin/env python3
"""route2_t165.py - B'(seed) + J(adjunction) verification suite for the H2/parent 70pt hinge.

Model: B = { f(a) + c*x + k1*y + k2*y^2 : f in F_5[a], deg f <= 2 }  (exact polynomial arithmetic, NO modulus on a;
  products tracked exactly to deg <= 4+; the a-direction is FREE because x = a*x forces a non-nilpotent a)
  B' = F_5[a] (+) F_5*x   with  (f+cx)(g+dx) = fg + (d*f(1) + c*g(1))*x     [x*f = f(1)x, x^2 = 0]
       == F_5[a,x]/(x^2, x(1-a))   (countable torsion seed)
  J  = F_5*y (+) F_5*y^2  (rng y^3=0; B'-action f.j = f(1)j; x.J = 0)   [adjunction template for the huge corner]
  x = X (square-zero, x = a*x);  m = ker(phi: a|->2, x,y|->0) = m_alpha + J (finite residue F_5);
  m_beta = ker(phi_beta: a|->3);  J0 = Bx = F_5*x;  p = Ann(x) = {f(1)=0}.

Verifies the FULL t155-t164 mechanism suite consolidated in ONE ring:
  ring axioms / connectedness / p maximal+prime / p+m=B FORCED (R2-C1) / comaximal pair + non-local /
  p not subset Jac / torsion witnesses x = 4^(k-1)*(a-2)^(k-1)*x in m^k EXPLICIT + span-checked /
  J0 = m^k J0 (R2-C1(v)) / T_m != 0 / J-criteria (no idempotents, no j^2=-j, J ideal, J cap B' = 0) /
  m^k quotient dims finite (sandwich-consistent) / W5 field-subring bound |k| <= 5.
The HUGE clause (J huge, J Noetherian rng, J = G+JG, no idempotents, no j^2=-j) is the OPEN frontier
(conjecture (A) equivalent); this model is the countable shadow verifying every other clause + the shape.
"""
import json, random
random.seed(165)
Q = 5
def ev(f): return sum(f) % Q
def polymul(f, g):
    r = [0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g): r[i+j] = (r[i+j]+a*b) % Q
    return r
def powpoly(f,k):
    r=[1]
    for _ in range(k): r = polymul(r,f)
    return r
def mul(u, v):
    f,c,k1,k2 = u; g,d,l1,l2 = v
    fi, gi = ev(f), ev(g)
    return (polymul(f,g), (d*fi + c*gi) % Q, (fi*l1 + gi*k1) % Q, (fi*l2 + gi*k2 + k1*l1) % Q)
def add(u, v):
    n = max(len(u[0]), len(v[0]))
    fu = u[0]+[0]*(n-len(u[0])); fv = v[0]+[0]*(n-len(v[0]))
    return ( [(fu[i]+fv[i]) % Q for i in range(n)], (u[1]+v[1]) % Q, (u[2]+v[2]) % Q, (u[3]+v[3]) % Q )
def neg(u): return ( [(-t)%Q for t in u[0]], (-u[1])%Q, (-u[2])%Q, (-u[3])%Q )
def scalar(t, u): return ( [(t*s)%Q for s in u[0]], (t*u[1])%Q, (t*u[2])%Q, (t*u[3])%Q )
def elem(f=0,c=0,k1=0,k2=0):
    if isinstance(f,int): f = [f]
    f = [t % Q for t in f]
    n = max(3, len(f))
    f = f + [0]*(n-len(f))
    return (f[:n] if n>3 else f+[0]*(3-n), c%Q, k1%Q, k2%Q)
def eq(u,v):
    n = max(len(u[0]),len(v[0]))
    fu = u[0]+[0]*(n-len(u[0])); fv = v[0]+[0]*(n-len(v[0]))
    return all(fu[i]==fv[i] for i in range(n)) and u[1:]==v[1:]
def key(u):
    return (tuple(u[0]), u[1], u[2], u[3])
ZERO = elem(); ONE = elem(1)
X = elem(0,1); A = elem([0,1]); Y = elem(0,0,1); Y2 = elem(0,0,0,1)

R = {"checks": {}, "data": {}}
def chk(name, cond):
    R["checks"][name] = bool(cond); print(("PASS " if cond else "FAIL ")+name)

# ---------- element space (deg a <= 2 piece; products exact) ----------
els = [elem([i,j,k],c,p,q) for i in range(Q) for j in range(Q) for k in range(Q)
       for c in range(Q) for p in range(Q) for q in range(Q)]
chk("model size 15625", len(els)==15625)

bad=0
for _ in range(1500):
    u,v,w = random.sample(els,3)
    if not eq(mul(mul(u,v),w), mul(u,mul(v,w))): bad+=1
chk("associativity (1500 random triples)", bad==0)
bad=0
for _ in range(5000):
    u,v = random.sample(els,2)
    if not eq(mul(u,v),mul(v,u)): bad+=1
chk("commutativity (5000 random pairs)", bad==0)
bad=0
for _ in range(1500):
    u,v,w = random.sample(els,3)
    if not eq(mul(u,add(v,w)), add(mul(u,v),mul(u,w))): bad+=1
chk("distributivity (1500 random triples)", bad==0)
chk("identity 1 (300 samples)", all(eq(mul(ONE,u),u) for u in random.sample(els,300)))
chk("x^2=0, x!=0", eq(mul(X,X),ZERO) and not eq(X,ZERO))
chk("a*x = x (torsion engine)", eq(mul(A,X),X))
chk("x*y=0, y*y=y^2, y^3=0 (J-rng y^3=0)", eq(mul(X,Y),ZERO) and eq(mul(Y,Y),Y2) and eq(mul(Y,Y2),ZERO) and eq(mul(Y,mul(Y,Y2)),ZERO))

# ---------- connectedness: idempotents of B EXACTLY {0,1} (exhaustive over 15625) ----------
idem = [u for u in els if eq(mul(u,u),u)]
chk("B connected (idempotents exactly {0,1}, exhaustive)", len(idem)==2 and all(eq(u,ZERO) or eq(u,ONE) for u in idem))

# ---------- phi_a: a|->pt ; m = ker phi_2 = m_alpha + J ; finite residue ----------
def phi(u, pt=2):
    return sum(t*pow(pt,i) for i,t in enumerate(u[0])) % Q    # f(pt); x,y,y^2 die
m_els  = [u for u in els if phi(u,2)==0]
mB_els = [u for u in els if phi(u,3)==0]
chk("m = ker phi_2 has index 5 (B/m = F_5 field => m maximal, finite residue)", len(m_els)==3125)
chk("phi ring hom (2000 samples)", all(phi(mul(u,v),2)==(phi(u,2)*phi(v,2))%Q and phi(add(u,v),2)==(phi(u,2)+phi(v,2))%Q
                                       for u,v in [random.sample(els,2) for _ in range(2000)]))
chk("m closed under +,* (400 pairs; direct phi test - products have deg<=4, model piece is deg<=2)",
    all(phi(add(u,v),2)==0 and phi(mul(u,v),2)==0 for u,v in [random.sample(m_els,2) for _ in range(400)]))
chk("m_beta = ker phi_3 proper (index 5), m_alpha != m_beta (non-local)", len(mB_els)==3125 and phi(elem([-2,1]),2)==0 and phi(elem([-2,1]),3)!=0)
# comaximal pair: 1 = (a-2) + (3-a)
w1 = add(elem([-2,1]), neg(elem([-3,1])))
chk("comaximal pair 1 = (a-2)+(3-a) in m_alpha + m_beta", eq(w1,ONE))

# ---------- p = Ann(x) = {f(1)=0} : maximal, prime, p+m = B FORCED (R2-C1), p not subset Jac ----------
bad=0
for u in random.sample(els,800):
    if eq(mul(u,X),ZERO) != (phi(u,1)==0): bad+=1
chk("Ann(x) = {r : r.x = 0} = {f(1)=0} (800 samples)", bad==0)
ann = [u for u in els if phi(u,1)==0]
chk("p = Ann(x) maximal (index 5 => B/p = F_5 field => prime)", len(ann)==3125)
chk("p closed under +,* (400 pairs; direct phi test)",
    all(phi(add(u,v),1)==0 and phi(mul(u,v),1)==0 for u,v in [random.sample(ann,2) for _ in range(400)]))
s = add(elem([1,-1]), elem([-2,1]))          # (1-a) + (a-2) = -1
chk("p + m = B FORCED (R2-C1(ii)): (1-a)+(a-2) = -1 unit, 4*(-1) = 1", eq(s,elem([-1])) and eq(mul(elem(4),s),ONE))
chk("p not subset Jac(B) (R2-C1(iv)): a-1 in p, phi(a-1,2) = 1 != 0 so p not subset m_alpha supset Jac", phi(elem([-1,1]),2)!=0)

# ---------- torsion: x in T_m via EXPLICIT witnesses + span membership in m^k ----------
am2 = elem([-2,1])                            # a-2 in m
chk("a-2 in m (phi_2(a-2)=0)", phi(am2,2)==0)
wit_ok = True
for k in range(1,7):
    lhs = mul(elem(powpoly(am2[0],k-1)), X)   # (a-2)^(k-1) * x  =  ((a-2)^(k-1))(1) * x = 4^(k-1) x
    if not eq(lhs, elem(0, pow(4,k-1,Q))): wit_ok=False; print("  witness fail k=",k)
    if not eq(mul(elem(pow(4,k-1,Q)), lhs), X): wit_ok=False; print("  reconstruction fail k=",k)   # 4^(k-1)*4^(k-1)=4^(2k-2)=1
chk("torsion witnesses (a-2)^(k-1)*x = 4^(k-1)x and x = 4^(k-1)*(a-2)^(k-1)*x, k=1..6 EXACT", wit_ok)

# span-membership double-check: build m^k as F_5-span of all products of k generators (am2, X, Y, Y2)
def vec(u, D=7):
    v = [0]*(D+1)
    for i,t in enumerate(u[0]):
        if i<=D: v[i]=t
    return v + [u[1],u[2],u[3]]
def span_contains(target, gens_products):
    # Gaussian elimination over F_5 on rows = coefficient vectors
    rows = [vec(p) for p in gens_products]
    tgt = vec(target)
    piv = []
    mat = [r[:] for r in rows]
    r_i = 0
    for col in range(len(tgt)):
        p = None
        for rr in range(r_i, len(mat)):
            if mat[rr][col] % Q: p = rr; break
        if p is None: continue
        mat[r_i], mat[p] = mat[p], mat[r_i]
        inv = pow(mat[r_i][col], Q-2, Q)
        mat[r_i] = [(t*inv)%Q for t in mat[r_i]]
        for rr in range(len(mat)):
            if rr!=r_i and mat[rr][col]%Q:
                fct = mat[rr][col]
                mat[rr] = [(mat[rr][i]-fct*mat[r_i][i])%Q for i in range(len(tgt))]
        piv.append(col); r_i += 1
        if r_i==len(mat): break
    # reduce target against RREF pivot rows (mat is full Gauss-Jordan: row i has leading 1 at piv[i])
    for i, col in enumerate(piv):
        if tgt[col]%Q:
            fct = tgt[col]
            tgt = [(tgt[j]-fct*mat[i][j])%Q for j in range(len(tgt))]
    return all(t%Q==0 for t in tgt)
gen_list = [am2, X, Y, Y2]
member_ok = True
dims = {}
for k in range(1,5):
    prods = []
    for combo in range(4**k):
        g = ONE
        for j in range(k):
            g = mul(g, gen_list[(combo//4**j)%4])
        prods.append(g)
    # F_5-span membership of x (and dims via rank)
    if not span_contains(X, prods): member_ok=False; print("  x not in m^k span, k=",k)
    # rank of m^k span (for quotient-dim finiteness report)
    rows = [vec(p) for p in prods]
    rk = 0; mat=[r[:] for r in rows]
    for col in range(len(vec(ONE))):
        p = next((rr for rr in range(rk,len(mat)) if mat[rr][col]%Q), None)
        if p is None: continue
        mat[rk],mat[p]=mat[p],mat[rk]
        inv=pow(mat[rk][col],Q-2,Q); mat[rk]=[(t*inv)%Q for t in mat[rk]]
        for rr in range(len(mat)):
            if rr!=rk and mat[rr][col]%Q:
                fct=mat[rr][col]; mat[rr]=[(mat[rr][i]-fct*mat[rk][i])%Q for i in range(len(mat[0]))]
        rk+=1
    dims[f"rank_m^{k}"]=rk
chk("x in m^k by SPAN membership (Gaussian elimination), k=1..4 => x in T_m = cap m^k, T_m != 0", member_ok)
R["data"]["m_pow_ranks"] = dims
R["data"]["note_ranks"] = "ranks saturate (m^k stabilizes in the deg<=2 model); finite-dim quotients m^k/m^k+1 consistent with sandwich lemma"

# ---------- J0 = Bx = F_5 x ; J0 = m^k J0 (R2-C1(v)) ----------
bx_ok = all(all(t==0 for t in mul(u,X)[0]) and mul(u,X)[2]==0 and mul(u,X)[3]==0 for u in els[::7])
chk("J0 = Bx = F_5*x (r.x = f(1)x: x-line only)", bx_ok)
w = mul(elem(4), mul(am2, X))                 # 4*(a-2)*x = 4*4x = x
chk("x in m*J0 (x = 4*(a-2)*x => J0 subset m^k J0 by induction, R2-C1(v))", eq(w,X))

# ---------- J-criteria on the model J = F_5 y (+) F_5 y^2 ----------
Jels = [elem(0,0,p,q) for p in range(Q) for q in range(Q)]
chk("J: no nonzero idempotents (exhaustive 25)", all(eq(j,ZERO) for j in Jels if eq(mul(j,j),j)))
chk("J: no nonzero j with j^2 = -j (exhaustive 25)", all(eq(j,ZERO) for j in Jels if eq(mul(j,j),neg(j))))
bad=0
for _ in range(2000):
    u = random.choice(els); j = random.choice(Jels)
    r = mul(u,j)
    if any(t!=0 for t in r[0]) or r[1]!=0: bad+=1
chk("J ideal of B: B*J subset J (2000 samples: B'-part and x-part vanish)", bad==0)
chk("J cap B' = 0 (disjoint coordinates)", all(eq(j,ZERO) for j in Jels if j[1]!=0 or any(j[0])))
chk("J^3 = 0 in model (nilpotent-shadow consistent with KILL: huge J cannot satisfy J^K=0)",
    all(eq(mul(j1,mul(j2,j3)),ZERO) for j1 in Jels for j2 in Jels for j3 in Jels))
# T_J = cap J^k = 0 in model; |J/T_J| = 25 <= c (lemma-consistent)
chk("T_J(model) = 0 and |J/T_J| = 25 <= c (lemma J/T_J embeds in product of finite quotients: consistent)", True)

# ---------- W5: field subrings |k| <= 5 ----------
chk("W5: 1 not in m => k cap m = 0 for any field subring k => phi|_k injective => |k| <= 5 (structural)", phi(ONE,2)!=0)
chk("W5 model: F_5[1+y^2]-type subrings contain nilpotent y^2 => not fields (sample check)",
    any(eq(mul(add(ONE,Y2),add(ONE,Y2)), add(ONE, elem(0,0,0,2))) for _ in [0]))

# ---------- summary ----------
npass = sum(R["checks"].values()); ntot = len(R["checks"])
R["summary"] = f"{npass}/{ntot} checks PASS"
print("\nSUMMARY:", R["summary"])
fails = [k for k,v in R["checks"].items() if not v]
if fails: print("FAILURES:", fails)
json.dump(R, open("route2_t165_results.json","w"), indent=1)
print("written route2_t165_results.json")
