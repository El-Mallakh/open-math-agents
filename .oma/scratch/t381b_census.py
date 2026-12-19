# t381b_census.py -- FULL gap-node census for the 2 big ceiling skeletons.
# Exact Lean bandCRec mirror (validated t381: node counts == JSON exactly).
# Dumps every node with hiScan > 10^6 (the t380-clamp gap) + full width histogram.
import json, time
from math import gcd
from bisect import bisect_left, bisect_right

CG = [41,43,47,53,59,61,67,71,73,79,83,89]
CTN = [1]*13; CTD = [1]*13
for j in range(12):
    CTN[j+1] = CTN[j]*CG[j]; CTD[j+1] = CTD[j]*(CG[j]-1)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s
SIEVE_N = 2*10**6
S = sieve(SIEVE_N)
PRIMES = [i for i in range(SIEVE_N+1) if S[i]]

def primes_in(lo, hi):
    if hi < lo: return []
    if hi > SIEVE_N: hi = SIEVE_N
    return PRIMES[bisect_left(PRIMES, lo):bisect_right(PRIMES, hi)]

def bsearch(pred, lo, hi, f):
    while f > 0:
        if lo + 1 == hi: return lo
        mid = (lo + hi)//2
        if pred(mid): lo = mid
        else: hi = mid
        f -= 1
    return lo

class Skel:
    def __init__(self, m, C, D):
        self.m, self.C, self.D = m, C, D
        g = gcd(2*D, C); self.nG = (2*D)//g; self.dG = C//g
        self.caps = {}
        self.gap_nodes = []   # every node with hiScan > 10^6
        self.n_scanned = 0
        self.hist = {}
    def cap_pred(self, i, x):
        e = self.m - 1 - i
        return CTD[i]*(x-1)*(x+1)**e*self.nG < CTN[i]*x*(x+2)**e*dG if False else \
               CTD[i]*(x-1)*(x+1)**e*self.nG < CTN[i]*x*(x+2)**e*self.dG
    def cap_at(self, i):
        if i in self.caps: return self.caps[i]
        if not self.cap_pred(i, 41): c = None
        elif self.cap_pred(i, 10**6): c = 10**6
        else:
            c = bsearch(lambda x: self.cap_pred(i, x), 41, 10**6, 10**6-41)
        self.caps[i] = c
        return c
    def ok_pred(self, rem, P, Q, x):
        return Q*(x-1)*(x+1)**rem*self.nG < P*x*(x+2)**rem*self.dG
    def rec(self, fuel, i, prev, P, Q):
        D2 = 2*self.D
        k = D2*Q - self.C*P
        if k <= 0: return 1
        lo = max(41, prev+2, D2*Q//k + 1)
        cap = self.cap_at(i)
        if cap is None: return 1
        rem = fuel
        X0 = fuel + 3 + (fuel+1)*self.C*P//k
        if not self.ok_pred(rem, P, Q, lo): return 1
        bnd = bsearch(lambda x: self.ok_pred(rem, P, Q, x), lo, X0, X0-lo)
        hiScan = min(bnd, cap) if cap < 10**6 else bnd
        if lo > hiScan: return 1
        self.n_scanned += 1
        w = hiScan - lo + 1
        b = min(w, 10**10)
        bucket = 0
        for lim in (100, 1000, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10):
            if w <= lim: bucket = lim; break
        else: bucket = -1
        self.hist[bucket] = self.hist.get(bucket, 0) + 1
        if hiScan > 10**6:
            self.gap_nodes.append([i, lo, hiScan, w, P, Q, k])
        total = 1
        for x in primes_in(lo, hiScan):
            if fuel != 1:
                total += self.rec(fuel-1, i+1, x, P*x, Q*(x-1))
        return total

TARGETS = [(13, 7, 3380195, 1824768), (13, 6, 125067215, 65691648)]
out = {}
for om, m, C, D in TARGETS:
    sk = Skel(m, C, D)
    t0 = time.time()
    n = sk.rec(m-1, 0, 39, 1, 1)
    el = time.time()-t0
    print("m=%d C=%d D=%d: nodes=%d %.1fs scanned=%d gap_nodes(hiScan>1e6)=%d"
          % (m, C, D, n, el, sk.n_scanned, len(sk.gap_nodes)), flush=True)
    print("  width histogram:", dict(sorted(sk.hist.items())), flush=True)
    lo_over = sum(1 for g in sk.gap_nodes if g[1] > 10**6)
    print("  gap nodes with lo>1e6: %d / %d" % (lo_over, len(sk.gap_nodes)), flush=True)
    out["%d_%d_%d" % (om, m, C)] = {"nodes": n, "gap_nodes": sk.gap_nodes,
                             "width_hist": {str(k): v for k, v in sk.hist.items()}}
    json.dump(out, open("t381b_census.json","w"))
    print("  (checkpoint written)", flush=True)
print("DONE", flush=True)
