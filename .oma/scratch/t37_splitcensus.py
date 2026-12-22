# t37_splitcensus.py -- EXACT clamped mirror of bandCRecDiv (bandCRecDiv_stage t27)
# for the 2 big ceiling skeletons, with full cost instrumentation for the
# split-certificate decomposition (turn 37).
# Mirrors: leaf clamp hiScan = min bnd (min cap 1e6); gap conjunct fires iff
# (1e6 <= cap) && (1e6 < bnd); internal hiScan = if cap < 1e6 then min bnd cap else bnd.
# gapCheckDivG payload assumed true (census-verified table coverage, t33/t381b);
# every gap leaf is CROSS-CHECKED against t381b_census.json gap_nodes.
# Outputs: per-level node/width stats, cut-state inventory at the chosen cut
# level with per-subtree cost, chunk partition proposal, smoke tests on the 5
# small clamped skeletons (t29 probe pairs).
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
S = sieve(2*10**6)
PRIMES = [i for i in range(2*10**6+1) if S[i]]

def primes_in(lo, hi):
    if hi < lo: return []
    if hi > 2*10**6: hi = 2*10**6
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
        self.nodes = 0
        self.level_nodes = {}
        self.level_width = {}     # sum of scan window widths per level
        self.gap_leaves = []      # [i, lo, bnd, P, Q, k]  (bnd>1e6, cap>=1e6)
        self.scan_leaves = 0      # leaves that scan a nonempty window
        self.leaf_solution = 0
        self.cut = None           # cut level
        self.cut_states = {}      # level -> list of [i, prev, P, Q, subtree_nodes, subtree_width, gap_leaves]
        self.maxwidth = 0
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
    def rec(self, fuel, i, prev, P, Q):
        # EXACT mirror of bandCRecDiv; returns node count
        self.nodes += 1
        self.level_nodes[i] = self.level_nodes.get(i, 0) + 1
        D2 = 2*self.D
        k = D2*Q - self.C*P
        if k == 0: return 1
        lo = max(41, prev+2, D2*Q//k + 1)
        cap = self.cap_at(i)
        if cap is None: return 1
        rem = fuel
        X0 = fuel + 3 + (fuel+1)*self.C*P//k
        if not self.ok_pred(rem, P, Q, lo): return 1
        bnd = bsearch(lambda x: self.ok_pred(rem, P, Q, x), lo, X0, X0-lo)
        if fuel == 1:
            # clamped leaf branch
            hiScan = min(bnd, min(cap, 10**6))
            gapf = (10**6 <= cap) and (10**6 < bnd)
            if gapf:
                # census gap node: EVERY leaf with bnd > 1e6 (cap >= 1e6),
                # whether it scans [lo,1e6] first or takes the empty branch
                self.gap_leaves.append([i, lo, bnd, P, Q, k])
            if lo > hiScan:
                return 1
            # scan [lo, hiScan]
            w = hiScan - lo + 1
            self.level_width[i] = self.level_width.get(i, 0) + w
            if w > self.maxwidth: self.maxwidth = w
            self.scan_leaves += 1
            xs = primes_in(lo, hiScan)
            for x in xs:
                if self.leaf_found(P, Q, x):
                    self.leaf_solution += 1
                    print("  !! LEAF SOLUTION", self.m, self.C, self.D, x, flush=True)
            # gap conjunct after scan (only matters if gapf)
            return 1
        else:
            hiScan = min(bnd, cap) if cap < 10**6 else bnd
            if lo > hiScan: return 1
            w = hiScan - lo + 1
            self.level_width[i] = self.level_width.get(i, 0) + w
            if w > self.maxwidth: self.maxwidth = w
            total = 1
            for x in primes_in(lo, hiScan):
                total += self.rec(fuel-1, i+1, x, P*x, Q*(x-1))
            return total

    def subtree_width(self, fuel, i, prev, P, Q):
        # re-walk one cut state's subtree accumulating scan width + gap count
        st = {"nodes":0, "width":0, "gaps":0, "maxw":0}
        def walk(fuel, i, prev, P, Q):
            st["nodes"] += 1
            D2 = 2*self.D
            k = D2*Q - self.C*P
            if k == 0: return
            lo = max(41, prev+2, D2*Q//k + 1)
            cap = self.cap_at(i)
            if cap is None: return
            X0 = fuel + 3 + (fuel+1)*self.C*P//k
            if not self.ok_pred(fuel, P, Q, lo): return
            bnd = bsearch(lambda x: self.ok_pred(fuel, P, Q, x), lo, X0, X0-lo)
            if fuel == 1:
                hiScan = min(bnd, min(cap, 10**6))
                gapf = (10**6 <= cap) and (10**6 < bnd)
                if gapf:
                    st["gaps"] += 1
                if lo <= hiScan:
                    w = hiScan - lo + 1
                    st["width"] += w
                    st["maxw"] = max(st["maxw"], w)
                return
            hiScan = min(bnd, cap) if cap < 10**6 else bnd
            if lo > hiScan: return
            st["width"] += hiScan - lo + 1
            st["maxw"] = max(st["maxw"], hiScan - lo + 1)
            for x in primes_in(lo, hiScan):
                walk(fuel-1, i+1, x, P*x, Q*(x-1))
        walk(fuel, i, prev, P, Q)
        return st

TARGETS = [(7, 3380195, 1824768, 136133, 3), (6, 125067215, 65691648, 406107, 3)]
CENSUS = json.load(open("t381b_census.json"))

# ---- SMOKE: 5 small clamped skeletons (t29 probe pairs), counts must match ----
SMOKE = [(4, 3380195, 1824768, 10), (4, 5437705, 2985984, 2), (6, 146965, 82944, 10),
         (9, 7735, 4608, 11), (5, 7356895, 4105728, 5)]
print("=== SMOKE (clamped counts) ===", flush=True)
smoke_ok = True
for m, C, D, want in SMOKE:
    sk = Skel(m, C, D)
    n = sk.rec(m-1, 0, 39, 1, 1)
    ok = (n == want)
    smoke_ok &= ok
    print("  (%d,%d,%d): %d want %d %s" % (m, C, D, n, want, "OK" if ok else "MISMATCH"), flush=True)
assert smoke_ok, "smoke mismatch - mirror is wrong"

out = {"smoke": "OK"}
for m, C, D, json_nodes, cut_level in TARGETS:
    sk = Skel(m, C, D); sk.cut = cut_level
    t0 = time.time()
    n = sk.rec(m-1, 0, 39, 1, 1)
    el = time.time()-t0
    key = "13_%d_%d" % (m, C)
    print("=== m=%d C=%d D=%d: nodes=%d (json=%d) %.1fs leaf_solutions=%d maxwidth=%d"
          % (m, C, D, n, json_nodes, el, sk.leaf_solution, sk.maxwidth), flush=True)
    assert n == json_nodes, "node count mismatch vs t381"
    print("  level_nodes:", dict(sorted(sk.level_nodes.items())), flush=True)
    print("  level_width:", dict(sorted(sk.level_width.items())), flush=True)
    print("  scan_leaves(nonempty window):", sk.scan_leaves,
          " gap_leaves:", len(sk.gap_leaves), flush=True)
    # cross-check gap leaves vs census gap_nodes
    cen = CENSUS[key]["gap_nodes"]
    cen_set = set((g[0], g[1], g[2], g[4], g[5], g[6]) for g in cen)  # i,lo,hiScan(=bnd),P,Q,k
    my_set  = set((g[0], g[1], g[2], g[3], g[4], g[5]) for g in sk.gap_leaves)
    print("  gap cross-check vs census: mine=%d census=%d equal=%s"
          % (len(my_set), len(cen_set), my_set == cen_set), flush=True)
    assert my_set == cen_set, "gap leaf set != census gap node set"
    # cut-state inventory at cut_level
    cut_states = []
    def collect(fuel, i, prev, P, Q):
        D2 = 2*sk.D
        k = D2*Q - sk.C*P
        if k == 0: return
        lo = max(41, prev+2, D2*Q//k + 1)
        cap = sk.cap_at(i)
        if cap is None: return
        X0 = fuel + 3 + (fuel+1)*sk.C*P//k
        if not sk.ok_pred(fuel, P, Q, lo): return
        bnd = bsearch(lambda x: sk.ok_pred(fuel, P, Q, x), lo, X0, X0-lo)
        if fuel == 1: return
        hiScan = min(bnd, cap) if cap < 10**6 else bnd
        if lo > hiScan: return
        if i == cut_level:
            cut_states.append([i, prev, P, Q])
            return
        for x in primes_in(lo, hiScan):
            collect(fuel-1, i+1, x, P*x, Q*(x-1))
    collect(m-1, 0, 39, 1, 1)
    print("  cut states at level %d: %d" % (cut_level, len(cut_states)), flush=True)
    def stats(cs):
        i, prev, P, Q = cs
        return sk.subtree_width((m-1)-i, i, prev, P, Q)
    sstats = [stats(cs) for cs in cut_states]
    widths = [s["width"] for s in sstats]
    nodes  = [s["nodes"] for s in sstats]
    gaps   = [s["gaps"] for s in sstats]
    maxws  = [s["maxw"] for s in sstats]
    print("  subtree width: total=%d max=%d mean=%.0f | nodes total=%d max=%d | gaps total=%d max=%d"
          % (sum(widths), max(widths), sum(widths)/len(widths),
             sum(nodes), max(nodes), sum(gaps), max(gaps)), flush=True)
    print("  per-state maxw top5:", sorted(maxws)[-5:], flush=True)
    out[key] = {"m": m, "C": C, "D": D, "nodes": n, "cut_level": cut_level,
                "level_nodes": dict(sorted(sk.level_nodes.items())),
                "level_width": dict(sorted(sk.level_width.items())),
                "gap_leaves": len(sk.gap_leaves), "scan_leaves": sk.scan_leaves,
                "cut_states": cut_states,
                "subtree_stats": sstats}
    json.dump(out, open("t37_splitcensus.json","w"))
    print("  (checkpoint)", flush=True)
print("DONE", flush=True)
