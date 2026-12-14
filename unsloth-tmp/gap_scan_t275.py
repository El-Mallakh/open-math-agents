"""t275 Part B: greedy scan of the UNTESTED MWIS gap (1e6, 1.8e6) + counting-argument J estimate.
t227 scanned 1.8e6 and above; the peak of J(X) = (log(12/5)-F(X))/log(1+1/(q_min-1)) may live below 1.8e6.
Numerical (greedy F ranks cutoffs); exact-rational certificates follow for the top candidates."""
import math, json, time
import numpy as np
from decimal import Decimal, getcontext
getcontext().prec = 50
LN12_5 = (Decimal(12)/Decimal(5)).ln()

LIM = 2_100_000
t0=time.time()
spf=np.zeros(LIM+1,dtype=np.int64)
for i in range(2,LIM+1):
    if spf[i]==0:
        spf[i]=i
        if i*i<=LIM:
            for j in range(i*i,LIM+1,i):
                if spf[j]==0: spf[j]=i
print("sieve sec", round(time.time()-t0,1), flush=True)

def adm_below(X): return [p for p in range(7,X) if spf[p]==p and p%5!=1]
def qmin_above(X):
    q = X if X%2==1 else X+1
    while True:
        if q>=7 and spf[q]==q and q%5!=1: return q
        q += 2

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

results=[]
XS=[1_100_000,1_200_000,1_300_000,1_400_000,1_500_000,1_550_000,1_600_000,1_650_000,1_700_000,1_750_000,1_800_000]
for X in XS:
    t1=time.time()
    taken,F = greedy(adm_below(X))
    qm = qmin_above(X)
    Fd = Decimal(F)
    num = LN12_5 - Fd
    den = (Decimal(1)+Decimal(1)/Decimal(qm-1)).ln()
    raw = num/den
    rec={"X":X,"n":len(taken),"F":F,"q_min":qm,"raw_J":float(raw),"J_ceil":math.ceil(raw),"sec":round(time.time()-t1,1)}
    results.append(rec)
    print(f"X={X:>9} |S|={len(taken):>6} F={F:.12f} q_min={qm} raw_J={float(raw):.2f} J_ceil={math.ceil(raw)} sec={rec['sec']}",flush=True)
json.dump(results,open(".oma/scratch/gap_scan_t275.json","w"),indent=1)
print("DONE",flush=True)
