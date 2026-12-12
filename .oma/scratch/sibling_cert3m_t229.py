import math, json, time
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from scipy.optimize import linprog
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 40
X = 3_000_000
# leaf forces n >= 7*11*13*17*19 = 323323 (omega>=5, all primes >=7)
NMIN = 7*11*13*17*19
THR = Decimal(3*NMIN)/Decimal(NMIN+1)          # required weight log(3n/(n+1)) >= log(THR)
Lthr = Fraction(int((THR.ln().scaleb(12)).to_integral_value(rounding=ROUND_FLOOR)), 10**12)
print("threshold log(3n/(n+1)) >=", float(Lthr), "for n >=", NMIN, flush=True)
t0=time.time()
spf=np.zeros(X+1,dtype=np.int64)
for i in range(2,X+1):
    if spf[i]==0:
        spf[i]=i
        if i*i<=X:
            for j in range(i*i,X+1,i):
                if spf[j]==0: spf[j]=i
primes=[p for p in range(7,X) if spf[p]==p]
n=len(primes); idx={q:i for i,q in enumerate(primes)}
edges=[]
for q in primes:
    x=q-1
    while x>1:
        r=int(spf[x])
        if r in idx: edges.append((idx[r],idx[q]))
        while x%r==0: x//=r
e=len(edges)
w=np.array([math.log(q/(q-1)) for q in primes])
A=coo_matrix((np.ones(2*e),( [i for pr in edges for i in pr],[j for pr in edges for i in pr] )),shape=(e,n)).tocsr() if False else None
rows=[];cols=[];vals=[]
for k,(a,b) in enumerate(edges):
    rows += [k,k]; cols += [a,b]; vals += [1.0,1.0]
A=coo_matrix((vals,(rows,cols)),shape=(e,n)).tocsr()
Aaug=vstack([A, identity(n,format="csr",dtype=float)]).tocsr()
print("nodes",n,"edges",e,"build",round(time.time()-t0,1),flush=True)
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
print("Btilde",float(B),"failing",bad,"worst_slack",float(worst[0]),"margin",float(Lthr-B),flush=True)
ok = (bad==0) and (B<Lthr)
json.dump({"X":X,"nodes":n,"edges":e,"lp_obj":float(-res.fun),"Btilde":float(B),
           "threshold":float(Lthr),"NMIN":NMIN,"failing":bad,"worst_slack":float(worst[0]),
           "margin":float(Lthr-B),"CERTIFIED":ok},open("lts/sibling_cert3m_t229.json","w"),indent=1)
print("CERTIFIED:",ok,flush=True)
