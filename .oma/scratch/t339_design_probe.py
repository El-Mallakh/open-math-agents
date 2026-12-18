# t339 pre-check [1]: 2-(v,3,2) design parameters + equal-circumradius realizability probe.
import itertools, math
import numpy as np

print("[1] 2-(v,3,2) design parameters: r = v-1, b = v(v-1)/3 (int iff v = 0,1 mod 3)")
ok = [v for v in range(4, 40) if (v*(v-1)) % 3 == 0]
print("    feasible v in [4,39]:", ok)
assert ok[:8] == [4, 6, 7, 9, 10, 12, 13, 15]
assert 2*(37-1) == 36*2 and 37*36//3 == 444 and 444*3 == 37*36
print("    v=37: b=444 r=36 incidences 1332=37*36 OK")

def make_design(v, seed=0):
    rng = random.Random(seed)
    triples = list(itertools.combinations(range(v), 3))
    b = v*(v-1)//3
    used = collections.Counter()
    chosen = []
    def pairsof(t): return [tuple(sorted(p)) for p in itertools.combinations(t, 2)]
    def bt():
        if len(chosen) == b: return True
        cand = [p for p in itertools.combinations(range(v), 2) if used[p] < 2]
        if not cand: return True
        # most-constrained-first heuristic
        cand = sorted(cand, key=lambda p: sum(1 for i,t in enumerate(triples)
                     if p in pairsof(t) and used[p] < 2 and i not in set(chosen)))
        p = cand[0]
        opts = [i for i,t in enumerate(triples) if p in pairsof(t) and i not in set(chosen)]
        rng.shuffle(opts)
        for i in opts:
            t = triples[i]; ps = pairsof(t)
            if any(used[q] >= 2 for q in ps): continue
            chosen.append(i)
            for q in ps: used[q] += 1
            if bt(): return True
            chosen.pop()
            for q in ps: used[q] -= 1
        return False
    if not bt(): raise RuntimeError(f"no design v={v}")
    return [triples[i] for i in chosen]

import random, collections

def circum(P):
    (x1,y1),(x2,y2),(x3,y3) = P
    a = math.dist(P[0],P[1]); b2 = math.dist(P[1],P[2]); c = math.dist(P[2],P[0])
    det = (x2-x1)*(y3-y1)-(x3-x1)*(y2-y1)
    if abs(det) < 1e-12: return float('inf'), None
    cx = ((x1+x2+x3)/3 - (y2-y3)*0)  # placeholder; use standard formula below
    a1,b1 = 2*(x2-x1), 2*(y2-y1); c1 = (x2**2+y2**2)-(x1**2+y1**2)
    a2,b2 = 2*(x3-x1), 2*(y3-y1); c2 = (x3**2+y3**2)-(x1**2+y1**2)
    det2 = a1*b2-a2*b1
    if abs(det2) < 1e-12: return float('inf'), None
    cx = (c1*b2-c2*b1)/det2; cy = (a1*c2-a2*c1)/det2
    return a*b2*c/(4*abs(det2)), (cx,cy)

def energy(x, v, design, margin=0.15):
    pts = x[:2*v].reshape(v,2); R = abs(x[-1]) + 0.5
    E = 0.0
    for t in design:
        P = [pts[i] for i in t]
        cr, cc = circum(P)
        if cc is None: E += 100.0; continue
        E += (cr - R)**2
        for j in range(v):
            if j in t: continue
            dj = math.dist(pts[j], cc)
            E += max(0.0, margin - abs(dj - R))**2
    return E

def probe(v, n_restarts=10, seed=0):
    rng = np.random.default_rng(seed)
    design = make_design(v, seed)
    nvar = 2*v + 1
    best = (float('inf'), None)
    for _ in range(n_restarts):
        x = rng.uniform(-2, 2, size=nvar)
        cur = energy(x, v, design)
        for it in range(300):
            improved = False
            for k in range(nvar):
                for step in (0.5, 0.1, 0.02, 0.005, 0.001):
                    for sgn in (1, -1):
                        y = x.copy(); y[k] += sgn*step
                        e = energy(y, v, design)
                        if e < cur - 1e-14: x, cur = y, e; improved = True
            if not improved: break
        if cur < best[0]: best = (cur, x.copy())
    return best, design

for v in (4, 6):
    (e, x), design = probe(v, n_restarts=10, seed=v)
    tag = "REALIZATION FOUND" if e < 1e-6 else "no realization (suggestive obstruction)"
    print(f"[2] v={v}: {len(design)} blocks, best energy = {e:.6f} -> {tag}")
    if x is not None and e < 1e-6:
        pts = x[:2*v].reshape(v,2)
        rs = [circum([pts[i] for i in t])[0] for t in design]
        print(f"    R-spread min/max = {min(rs):.4f}/{max(rs):.4f}")
print("[3] rigidity count v=37: ~70-71 effective dof (74 - 3 motions - 1 scale gauge, R free)")
print("    vs 444 equal-circumradius equations: overdetermined ~6:1 - evidence, not proof.")
