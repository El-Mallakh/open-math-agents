"""t230: exact-rational MWIS certificate for the H1 branch (q = 5m, m-world).
Admissible set: primes q >= 7 with q % 5 != 1 (the module's m-world constraint,
kernel-proven as l5_no_factor_one_mod5); conflicts r | s-1 (kernel-proven l1_pair_kill_m).
Required weight for a solution: sum log(q/(q-1)) = log(12m/(5m+1)) >= log(12/5) - 1/(5m)
                                                              >= log(12/5) - 2e-7  for m >= 1e6.
Certificate: HiGHS duals rounded UP to rationals (den 1e12) + 1e-9 epsilon, checked in
EXACT Fraction arithmetic against 12-decimal rational upper bounds of log(q/(q-1)).
"""
import math, json, time
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from scipy.optimize import linprog
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 40
T = (Decimal(12)/Decimal(5)).ln() - Decimal("1e-6")     # rational lower bound of required weight
Tfloor = Fraction(int((T.scaleb(12)).to_integral_value(rounding=ROUND_FLOOR)), 10**12)
print("threshold T =", float(Tfloor), "(= log(12/5) - 1e-6; log(12/5) =", float((Decimal(12)/Decimal(5)).ln()), ")", flush=True)
LIM = 8_000_000
t0=time.time()
spf=np.zeros(LIM+1,dtype=np.int64)
for i in range(2,LIM+1):
    if spf[i]==0:
        spf[i]=i
        if i*i<=LIM:
            for j in range(i*i,LIM+1,i):
                if spf[j]==0: spf[j]=i
def adm(X): return [p for p in range(7,X) if spf[p]==p and p%5!=1]
def greedy(ps):
    taken=[];ts=set()
    for q in ps:
        x=q-1;ok=True
        while x>1:
            r=int(spf[x])
            if r in ts: ok=False;break
            while x%r==0: x//=r
        if ok: taken.append(q);ts.add(q)
    return taken, math.fsum(math.log(q/(q-1)) for q in taken)
scan=[]
for X in [500_000,1_800_000,3_600_000,7_200_000]:
    t,s=greedy(adm(X)); scan.append({"X":X,"n":len(t),"w":s,"over_T":s>float(Tfloor)})
    print(f"greedy X={X:>8} |S|={len(t):>6} w={s:.8f} over_T={s>float(Tfloor)}",flush=True)
json.dump(scan,open("lts/h1_greedy_scan_t230.json","w"),indent=1)
# ---- certify at X = 1.8e6 ----
X = 1_800_000
primes = adm(X); n=len(primes); idx={q:i for i,q in enumerate(primes)}
edges=[]
for q in primes:
    x=q-1
    while x>1:
        r=int(spf[x])
        if r in idx: edges.append((idx[r],idx[q]))
        while x%r==0: x//=r
e=len(edges)
w=np.array([math.log(q/(q-1)) for q in primes])
rows=[];cols=[];vals=[]
for k,(a,b) in enumerate(edges): rows+=[k,k]; cols+=[a,b]; vals+=[1.0,1.0]
A=coo_matrix((vals,(rows,cols)),shape=(e,n)).tocsr()
Aaug=vstack([A, identity(n,format="csr",dtype=float)]).tocsr()
print("nodes",n,"edges",e,flush=True)
t1=time.time()
res=linprog(-w,A_ub=Aaug,b_ub=np.ones(e+n),bounds=(0.0,None),method="highs")
print("lp status",res.status,"obj",float(-res.fun),"sec",round(time.time()-t1,1),flush=True)
marg=np.asarray(res.ineqlin.marginals).ravel()
y=np.maximum(-marg[:e],0.0); z=np.maximum(-marg[e:],0.0)
inc=[[] for _ in range(n)]
for k,(a,b) in enumerate(edges): inc[a].append(k); inc[b].append(k)
def ceil_rat(v):
    f=Fraction(v)+Fraction(1,10**9)
    return Fraction(math.ceil(f*10**12),10**12)
ym={k:ceil_rat(float(y[k])) for k in range(e) if y[k]>0}
zm={k:ceil_rat(float(z[k])) for k in range(n) if z[k]>0}
B=sum(ym.values(),Fraction(0))+sum(zm.values(),Fraction(0))
def upper_log_ratio(q):
    wq=(Decimal(q)/(Decimal(q)-1)).ln()
    return Fraction(int((wq.scaleb(12)).to_integral_value(rounding=ROUND_CEILING)),10**12)
bad=0; worst=None
for i,q in enumerate(primes):
    lhs=sum((ym.get(j,Fraction(0)) for j in inc[i]),Fraction(0))+zm.get(i,Fraction(0))
    U=upper_log_ratio(q)
    if lhs<U: bad+=1
    d=lhs-U
    if worst is None or d<worst[0]: worst=(d,q)
print("Btilde",float(B),"failing",bad,"worst_slack",float(worst[0]),"margin_T",float(Tfloor-B),flush=True)
ok=(bad==0) and (B<Tfloor)
json.dump({"X":X,"nodes":n,"edges":e,"lp_obj":float(-res.fun),"Btilde":float(B),
           "threshold_T":float(Tfloor),"failing":bad,"worst_slack":float(worst[0]),
           "margin":float(Tfloor-B),"CERTIFIED":ok,"greedy_scan":scan},
          open("lts/h1_cert_t230.json","w"),indent=1)
print("CERTIFIED:",ok,flush=True)
