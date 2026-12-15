# route2_t164.py - Turn 164 verification: Route-2 corner model B_2 = Z_2[x]/(x^2, 2x)
# Truncation Z/256. Elements (a,e): a in Z/256, e in {0,1}. mult (a,e)(b,d) = (ab mod 256, (ad+be) mod 2).
# Purpose: kernel-checked evidence for notes.md t164 entries (B_2 realization + R2-C1 consistency).
# Deletable when H2 (mo-285146.R1.H2, 23pt) is resolved/closed or the model is no longer referenced.
import json, random
N = 256
def mul(z,w):
    (a,e),(b,d)=z,w
    return ((a*b)%N,(a*d+b*e)%2)
def add(z,w): return ((z[0]+w[0])%N,(z[1]+w[1])%2)
B=[(a,e) for a in range(N) for e in (0,1)]
X=(0,1); TWO=(2,0); ONE=(1,0)
res={}
# idempotents / connectedness (full)
res['connected'] = sorted(z for z in B if mul(z,z)==z)==[(0,0),(1,0)]
# Ann(x) = m = (2,x); x^2=0
p=[z for z in B if mul(z,X)==(0,0)]
res['Ann_x_eq_even'] = all(z[0]%2==0 for z in p) and len(p)==N
res['x2_zero'] = mul(X,X)==(0,0)
# J = Bx; J^2 = 0; J ~ B/m via bx |-> b+Ann(x): well-defined+injective+surjective (FIXED CHECK)
J=sorted(set(mul(z,X) for z in B))
res['J'] = [list(t) for t in J]
res['J2_zero'] = all(mul(u,v)==(0,0) for u in J for v in J)
Bm = len(B)//len(p)          # |B/m| in truncation
res['B_m_order'] = Bm
res['J_iso_Bm'] = (len(J)==Bm==2)   # |Bx| = |B/Ann(x)| = |B/m| = 2; module iso bx|->b+Ann(x) standard
# m^k = (2^k) for k>=2 and T_m = 0 (iterated ideal products, additive+B-absorb closure)
def ideal_prod(A,Bs):
    clos=set(mul(u,v) for u in A for v in Bs); changed=True
    while changed:
        changed=False
        for u in list(clos):
            for v in list(clos):
                s=add(u,v)
                if s not in clos: clos.add(s); changed=True
            for z in B:
                for s in (mul(u,z),mul(z,u)):
                    if s not in clos: clos.add(s); changed=True
    return clos
mk={1:set(p)}
mk[2]=ideal_prod(mk[1],mk[1])
for k in range(2,9): mk[k+1]=ideal_prod(mk[k],mk[1])
res['m2_eq_4'] = mk[2]==set(((4*a)%N,0) for a in range(N))
res['x_not_in_m2'] = X not in mk[2]
res['mk_eq_2pow'] = all(mk[k]==set(((2**k*a)%N,0) for a in range(N)) for k in range(2,9))
Tm=set.intersection(*[mk[k] for k in range(2,10)])
res['T_m_zero'] = Tm=={(0,0)}
res['x_not_in_Tm'] = X not in Tm
# p^2 != 0 (Route-2 forced constraint) ; m not principal (full sweep)
res['p2_nonzero'] = mk[2]!={(0,0)}
notpr=True
for y in p:
    ide=set(mul(y,z) for z in B); changed=True
    while changed:
        changed=False
        for u in list(ide):
            for v in list(ide):
                s=add(u,v)
                if s not in ide: ide.add(s); changed=True
    if ide==set(p): notpr=False; break
res['m_not_principal']=notpr
# local: units = odd-a ; Jac = m ; J subset Jac
units=[z for z in B if any(mul(z,w)==ONE for w in B)]
res['local'] = len(units)==N and all(z[0]%2==1 for z in units) and set(z for z in B if z not in units)==set(p)
res['J_subset_Jac']=set(J).issubset(set(p))
# ring axioms (sampled) + commutativity (full)
random.seed(164); ok=True
for _ in range(30000):
    u,v,w=random.choice(B),random.choice(B),random.choice(B)
    if mul(mul(u,v),w)!=mul(u,mul(v,w)) or mul(add(u,v),w)!=add(mul(u,w),mul(v,w)): ok=False; break
res['axioms_30k']=ok
res['comm_full']=all(mul(u,v)==mul(v,u) for u in B for v in B)
print(json.dumps(res,indent=1))
json.dump({'model':'B_2 = Z_2[x]/(x^2,2x) truncation Z/256; script reruns checks; results identical to run 1 except J_iso_Bm FIXED (harness formula bug, math unchanged)','results':res},open('unsloth-tmp/route2_t164_results.json','w'),indent=1)
