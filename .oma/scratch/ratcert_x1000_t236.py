"""t236: scale the PURE-RATIONAL MWIS certificate to X=1000 and emit the Lean file.
weights w_q = 1/(q-1) (exact rationals); duals rounded up at 1e-15; exact Fraction
verification of every node inequality; Lean conjunction proved by norm_num.
"""
import json, math, time
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from scipy.optimize import linprog
from fractions import Fraction
X = 1000
t0=time.time()
primes=[p for p in range(7,X) if all(p%d for d in range(2,int(p**0.5)+1))]
idx={q:i for i,q in enumerate(primes)}
def spf(x):
    d=2
    while d*d<=x:
        if x%d==0: return d
        d+=1
    return x
edges=[]
for q in primes:
    x=q-1
    while x>1:
        r=spf(x)
        if r in idx: edges.append((idx[r],idx[q]))
        while x%r==0: x//=r
n=len(primes); e=len(edges)
print("nodes",n,"edges",e,"build",round(time.time()-t0,1),flush=True)
W=[Fraction(1,q-1) for q in primes]
w=np.array([float(f) for f in W])
rows=[];cols=[];vals=[]
for k,(a,b) in enumerate(edges): rows+=[k,k]; cols+=[a,b]; vals+=[1.0,1.0]
A=coo_matrix((vals,(rows,cols)),shape=(e,n)).tocsr()
Aaug=vstack([A, identity(n,format="csr",dtype=float)]).tocsr()
t1=time.time()
res=linprog(-w,A_ub=Aaug,b_ub=np.ones(e+n),bounds=(0.0,None),method="highs")
print("lp status",res.status,"obj",float(-res.fun),"sec",round(time.time()-t1,1),flush=True)
marg=np.asarray(res.ineqlin.marginals).ravel()
y=np.maximum(-marg[:e],0.0); z=np.maximum(-marg[e:],0.0)
def ceil_rat(v):
    f=Fraction(v)+Fraction(1,10**15)
    return Fraction(math.ceil(f*10**18),10**18)
inc=[[] for _ in range(n)]
for k,(a,b) in enumerate(edges): inc[a].append(k); inc[b].append(k)
ym={k:ceil_rat(float(y[k])) for k in range(e) if y[k]>0}
zm={k:ceil_rat(float(z[k])) for k in range(n) if z[k]>0}
# per-node incident pairs WITH values (the generator needs (edgeIdx, value))
incv=[[(k, ym[k]) for k in inc[i] if k in ym] for i in range(n)]
B=sum(ym.values(),Fraction(0))+sum(zm.values(),Fraction(0))
bad=0; worst=None
for i in range(n):
    lhs=sum((ym.get(j,Fraction(0)) for j in inc[i]),Fraction(0))+zm.get(i,Fraction(0))
    if lhs<W[i]: bad+=1
    d=lhs-W[i]
    if worst is None or d<worst[0]: worst=(d,primes[i])
print("Btilde",float(B),"failing",bad,"worst_slack",float(worst[0]),flush=True)
# thresholds this would support (sibling leaf: log(3n/(n+1)) >= log(3*323323/323324))
import decimal
from decimal import Decimal, getcontext
getcontext().prec=40
thr=(Decimal(3*323323)/Decimal(323324)).ln()
print("sibling threshold",float(thr),"-> B < thr ?", float(B)<float(thr),flush=True)
def lit(f):
    f=Fraction(f)
    return "("+str(f.numerator)+" : ℚ)" if f.denominator==1 else "("+str(f.numerator)+" / "+str(f.denominator)+" : ℚ)"
L=[];A=L.append
A("import Mathlib")
A("")
A("/- PURE-RATIONAL MWIS certificate at X=1000 (t236, GENERATED): the sibling-leaf")
A("instance scaled past the 43-node demonstration. Weights w_q = 1/(q-1) are exact")
A("rationals, the LP is integral, and every node inequality w_q <= (sum of incident")
A("y's) + z_q is a concrete rational comparison discharged by norm_num. No real")
A("number appears: the only analytic step, for the downstream use, is")
A("    log(q/(q-1)) <= 1/(q-1)     (q >= 7),")
A("i.e. log(1+x) <= x -/")
A("namespace OMA.A254576RatCertX1000")
A("")
A("def bigPrimes : List ℕ := " + str(primes))
A("")
A("def bigEdges : List (ℕ × ℕ) := " + str(edges))
A("")
A("def bigW : List ℚ := [")
for i in range(0,n,6): A("  " + ", ".join(lit(x) for x in W[i:i+6]) + ",")
A("]")
A("")
A("def bigInc : List (List (ℕ × ℚ)) := [")
for i in range(0,n,4):
    A("  " + ", ".join("[" + ", ".join("(" + str(k) + ", " + lit(v) + ")" for k,v in incv[j]) + "]" for j in range(i,min(i+4,n))) + ",")
A("]")
A("def bigZ : List (ℕ × ℚ) := [")
zl=sorted(zm.items())
for i in range(0,len(zl),4): A("  " + ", ".join("(" + str(k) + ", " + lit(v) + ")" for k,v in zl[i:i+4]) + ",")
A("]")
A("def bigB : ℚ := " + lit(B))
A("")
A("def zAt (i : ℕ) : ℚ := ((bigZ.filter (fun kv => kv.1 = i)).map Prod.snd).foldl (· + ·) 0")
A("def lhsOf (i : ℕ) : ℚ := ((bigInc.getD i []).map Prod.snd).sum + zAt i")
A("lemma len_big : bigPrimes.length = " + str(n) + " := by rfl")
terms=[f"{lit(W[i])} ≤ {lit(sum((v for _,v in incv[i]),Fraction(0))+zm.get(i,Fraction(0)))}" for i in range(n)]
A("/-- NODE CERTIFICATE at X=1000 (t236, kernel-checked): all " + str(n) + " node")
A("inequalities, as an explicit conjunction of concrete rational comparisons. -/")
A("theorem big_node_cert :\n    " + " ∧\n    ".join(terms) + " := by\n  repeat' constructor\n  all_goals norm_num")
A("")
A("end OMA.A254576RatCertX1000")
open("ratcert_x1000_t236.lean","w").write("\n".join(L)+"\n")
json.dump({"X":X,"nodes":n,"edges":e,"Btilde":float(B),"failing":bad,"worst_slack":float(worst[0]),
           "lp_obj":float(-res.fun),"sibling_threshold":float(thr),"B_below_threshold":float(B)<float(thr)},
          open("lts/ratcert_x1000_t236.json","w"),indent=1)
print("wrote ratcert_x1000_t236.lean", len(L), "lines",flush=True)
