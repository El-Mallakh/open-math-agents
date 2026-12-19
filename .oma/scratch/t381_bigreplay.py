# t381_bigreplay.py -- instrumented EXACT mirror of Lean bandCRec for the 2
# big ceiling skeletons (t15 plan 2b data collection).
# Records: total nodes (Lean-exact AND t380-clamped variants), per-level stats,
# scan-width histogram, top widest nodes with full state, leaf-solution check.
import json, sys, time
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
print("sieve done", len(PRIMES), "primes <", SIEVE_N, flush=True)

def primes_in(lo, hi):
    if hi < lo or hi > SIEVE_N: return None
    return PRIMES[bisect_left(PRIMES, lo):bisect_right(PRIMES, hi)]

def bsearch(pred, lo, hi, f):
    # exact mirror of bandBsearch (fuel f)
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
        self.caps = {}   # level -> cap or None
        self.stats = []  # per scanned node: (fuel,i,prev,P,Q,lo,X0,bnd,hiScan,width,nprimes)
        self.nodes = 0
        self.leafs_found = 0
        self.maxwidth_node = None
        self.width_hist = {}
        self.level_nodes = {}
        self.out_of_sieve = 0
    def cap_pred(self, i, x):
        e = self.m - 1 - i
        return CTD[i]*(x-1)*(x+1)**e*self.nG < CTN[i]*x*(x+2)**e*self.dG
    def cap_at(self, i):
        if i in self.caps: return self.caps[i]
        if not self.cap_pred(i, 41): c = None
        elif self.cap_pred(i, 10**6): c = 10**6
        else:
            c = bsearch(lambda x: self.cap_pred(i, x), 41, 10**6, 10**6-41)
            assert c < 10**6
        self.caps[i] = c
        return c
    def ok_pred(self, rem, P, Q, x):
        return Q*(x-1)*(x+1)**rem*self.nG < P*x*(x+2)**rem*self.dG
    def leaf_found(self, P, Q, x):
        P2 = P*x; Q2 = Q*(x-1); E = 2*self.D*Q2; Dn = E - self.C*P2
        if Dn <= 0: return False
        w = (E-1)//Dn
        return (E-1) % Dn == 0 and self.C*P2*w == E*(w-1)+1 and x < w
    def rec(self, fuel, i, prev, P, Q, clamp1e6):
        # returns node count (Lean semantics: 1 + sum children; leaf children 0)
        self.nodes += 1
        self.level_nodes[i] = self.level_nodes.get(i, 0) + 1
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
        if clamp1e6 and cap == 10**6:
            # t380 variant: boundary searched within [lo, min(cap,1e6)] -- approximate
            # by clamping bnd at 10^6 (t380 searched within [lo, 10^6])
            bnd_c = min(bnd, 10**6)
            if bnd > 10**6:
                bnd = bsearch(lambda x: self.ok_pred(rem, P, Q, x), lo, 10**6, 10**6-lo) \
                      if self.ok_pred(rem, P, Q, lo) and not self.ok_pred(rem, P, Q, 10**6) \
                      else (10**6 if self.ok_pred(rem, P, Q, 10**6) else bnd)
        hiScan = min(bnd, cap) if cap < 10**6 else bnd
        if lo > hiScan: return 1
        width = hiScan - lo + 1
        self.width_hist[width] = self.width_hist.get(width, 0) + 1
        self.stats.append((fuel, i, prev, P, Q, lo, X0, bnd, hiScan, width))
        if self.maxwidth_node is None or width > self.maxwidth_node[9]:
            self.maxwidth_node = (fuel, i, prev, P, Q, lo, X0, bnd, hiScan, width)
        xs = primes_in(lo, min(hiScan, SIEVE_N))
        if hiScan > SIEVE_N:
            self.out_of_sieve += 1
            xs = [x for x in (primes_in(lo, SIEVE_N) or [])]
            # also count primes above sieve crudely is skipped; flag it
        total = 1
        for x in xs:
            if fuel == 1:
                if self.leaf_found(P, Q, x):
                    self.leafs_found += 1
                    print("  !! LEAF SOLUTION", self.m, self.C, self.D, "x=", x, flush=True)
            else:
                total += self.rec(fuel-1, i+1, x, P*x, Q*(x-1), clamp1e6)
        return total

TARGETS = [
    (13, 7, 3380195, 1824768, 136133),
    (13, 6, 125067215, 65691648, 406107),
]
out = {}
for om, m, C, D, json_nodes in TARGETS:
    sk = Skel(m, C, D)
    t0 = time.time()
    n = sk.rec(m-1, 0, 39, 1, 1, False)
    el = time.time()-t0
    print("omega=%d m=%d C=%d D=%d [lean-exact]: nodes=%d (json=%d) %.1fs leaf_found=%d out_of_sieve=%d"
          % (om, m, C, D, n, json_nodes, el, sk.leafs_found, sk.out_of_sieve), flush=True)
    print("  caps:", [sk.cap_at(i) for i in range(m-1)], flush=True)
    print("  level nodes:", dict(sorted(sk.level_nodes.items())), flush=True)
    print("  width histogram (top):", sorted(sk.width_hist.items(), reverse=True)[:12], flush=True)
    print("  max-width node (fuel,i,prev,P,Q,lo,X0,bnd,hiScan,w):", sk.maxwidth_node, flush=True)
    wide = sorted(sk.stats, key=lambda s: -s[9])[:25]
    out["%d_%d_%d_%d" % (om,m,C,D)] = {
        "nodes": n, "json": json_nodes, "seconds": el,
        "caps": [sk.cap_at(i) for i in range(m-1)],
        "level_nodes": dict(sorted(sk.level_nodes.items())),
        "width_hist_top": sorted(sk.width_hist.items(), reverse=True)[:20],
        "wide_nodes": wide,
        "n_scanned_nodes": len(sk.stats),
    }
json.dump(out, open("t381_bigreplay.json","w"), indent=1)
print("WROTE t381_bigreplay.json", flush=True)
