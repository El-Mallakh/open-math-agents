# t241: where does the sibling size-side gate saturate? greedy MWIS weight vs the
# leaf threshold log(3*323323/323324) = 1.09860919579 (rational weights 1/(q-1) too).
import math, time, json
LIM = 20_000_000
t0=time.time()
spf = bytearray(LIM+1)   # smallest prime factor flag (1 = prime) - cheap sieve of Eratosthenes
sieve = bytearray([1])*(LIM+1)
sieve[0]=sieve[1]=0
for i in range(2, int(LIM**0.5)+1):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
print("sieve", round(time.time()-t0,1), flush=True)
def greedy(X):
    taken=[]; ts=set(); s=0.0; sr=0.0
    from fractions import Fraction
    for q in range(7,X):
        if not sieve[q]: continue
        ok=True
        x=q-1
        while x>1:
            # smallest prime factor of x by trial division (x < 2e7)
            d=2; r=None
            while d*d<=x:
                if x%d==0: r=d; break
                d+=1
            if r is None: r=x
            if r in ts: ok=False; break
            while x%r==0: x//=r
        if ok:
            taken.append(q); ts.add(q); s+=math.log(q/(q-1)); sr+=1.0/(q-1)
    return len(taken), s, sr
THR=math.log(3*323323/323324)
out=[]
for X in [6_000_000, 10_000_000, 20_000_000]:
    t1=time.time(); n,s,sr = greedy(X)
    out.append({"X":X,"greedy_n":n,"log_w":s,"rat_w":sr,"thr":THR,
                "log_over":s>THR,"rat_over":sr>THR})
    print(f"X={X:>9} |S|={n:>6} log_w={s:.6f} rat_w={sr:.6f} thr={THR:.6f} log_over={s>THR} rat_over={sr>THR} ({time.time()-t1:.0f}s)", flush=True)
json.dump(out, open("lts/sat_scan_t241.json","w"), indent=1)
