import math, json, time
import numpy as np
t0=time.time()
LIM=6_000_000
spf=np.zeros(LIM+1,dtype=np.int64)
for i in range(2,LIM+1):
    if spf[i]==0:
        spf[i]=i
        if i*i<=LIM:
            for j in range(i*i,LIM+1,i):
                if spf[j]==0: spf[j]=i
print("sieve",round(time.time()-t0,1),flush=True)
def greedy(X):
    taken=[];ts=set()
    for q in range(7,X):
        if spf[q]!=q: continue
        x=q-1;ok=True
        while x>1:
            r=int(spf[x])
            if r in ts: ok=False;break
            while x%r==0: x//=r
        if ok: taken.append(q);ts.add(q)
    return taken, math.fsum(math.log(q/(q-1)) for q in taken)
out=[]
for X in [2_000_000,3_000_000,4_000_000,6_000_000]:
    t,s=greedy(X)
    out.append({"X":X,"n":len(t),"w":s,"crosses_log45_16": s> math.log(45/16)})
    print(f"X={X:>8} |S|={len(t):>6} w={s:.8f} log45/16={math.log(45/16):.8f} crosses={s>math.log(45/16)}",flush=True)
json.dump(out,open("lts/sibling_sat_t229.json","w"),indent=1)
