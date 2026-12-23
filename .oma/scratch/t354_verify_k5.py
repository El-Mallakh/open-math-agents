# t354_verify_k5.py - high-precision verification of the t353 k5_type1 gpvalid hits
# (8/200 runs, best margin 3.07e-05 vs threshold 1e-6: genuine A1 threat or
# boundary artifact?). Same F + seed as the t353 study for reproducibility.
# Decisive tests: (a) margin distribution of ALL converged runs (boundary approach
# => continuous mass down to 0), (b) refinement stability (solver stays put),
# (c) perturbation robustness (genuine interior points keep margins under 1e-6
# noise; boundary points collapse), (d) which margin is the binding one.
import json, math, itertools
import numpy as np
from scipy.optimize import least_squares
from fractions import Fraction

V = 5
F1 = [(0,1,2),(0,1,3),(0,2,4),(1,3,4),(2,3,4)]          # k5_type1 (seed 5001)
F0 = [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,4)]          # k5_type0 (seed 5000)
F6 = [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,4),(2,3,4)]  # k6_type0 (seed 6000)

def circum_res(P, F):
    res = []
    for T in F:
        a, b, c = P[list(T)]
        ab = math.dist(tuple(a), tuple(b)); bc = math.dist(tuple(b), tuple(c)); ca = math.dist(tuple(c), tuple(a))
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        res.append((ab*bc*ca)**2 - 4.0*cross*cross)
    return np.array(res)

def gp_margins(P):
    coll = math.inf; coll_arg = None
    for T in itertools.combinations(range(V), 3):
        a, b, c = P[list(T)]
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        if abs(cross) < coll: coll, coll_arg = abs(cross), T
    conc = math.inf; conc_arg = None
    for Q in itertools.combinations(range(V), 4):
        a, b, c, d = P[list(Q)]
        ax, ay = a; bx, by = b; cx, cy = c
        dd = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
        if abs(dd) < 1e-12:
            m = 0.0
        else:
            ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/dd
            uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/dd
            m = abs(math.dist(tuple(d), (ux, uy)) - math.dist(tuple(a), (ux, uy)))
        if m < conc: conc, conc_arg = m, Q
    sep = math.inf; sep_arg = None
    for i in range(V):
        for j in range(i+1, V):
            dd = math.dist(tuple(P[i]), tuple(P[j]))
            if dd < sep: sep, sep_arg = dd, (i, j)
    names = ["coll", "conc", "sep"]
    vals = [coll, conc, sep]
    return coll, conc, sep, names[vals.index(min(vals))], (coll_arg, conc_arg, sep_arg)

def study(F, seed, n_starts=200):
    rng = np.random.default_rng(seed)
    conv = []
    for s in range(n_starts):
        P0 = rng.uniform(-2, 2, size=(V, 2))
        try:
            sol = least_squares(lambda P: circum_res(P.reshape(V, 2), F), P0.ravel(),
                                method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        except Exception:
            continue
        P = sol.x.reshape(V, 2)
        r = float(np.max(np.abs(circum_res(P, F))))
        if r < 1e-9:
            coll, conc, sep, which, args = gp_margins(P)
            conv.append({"start": s, "res": r, "coll": coll, "conc": conc, "sep": sep,
                         "minm": min(coll, conc, sep), "min_which": which,
                         "args": [list(a) if a is not None else None for a in args],
                         "P": P.ravel().tolist()})
    return conv

def res_exact_at(Pq, T):
    a, b, c = [Pq[i] for i in T]
    def d2(p, q): return (p[0]-q[0])**2 + (p[1]-q[1])**2
    ab2, bc2, ca2 = d2(a, b), d2(b, c), d2(c, a)
    cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
    return ab2*bc2*ca2 - 4*cross*cross

out = {}
for name, F, seed in [("k5_type0", F0, 5000), ("k5_type1", F1, 5001), ("k6_type0", F6, 6000)]:
    conv = study(F, seed)
    hits = [c for c in conv if c["minm"] > 1e-6]
    buckets = {"<1e-9": 0, "1e-9..1e-6": 0, "1e-6..1e-4": 0, "1e-4..1e-2": 0, ">1e-2": 0}
    for c in conv:
        m = c["minm"]
        if m < 1e-9: buckets["<1e-9"] += 1
        elif m < 1e-6: buckets["1e-9..1e-6"] += 1
        elif m < 1e-4: buckets["1e-6..1e-4"] += 1
        elif m < 1e-2: buckets["1e-4..1e-2"] += 1
        else: buckets[">1e-2"] += 1
    which = {}
    for c in hits:
        which[c["min_which"]] = which.get(c["min_which"], 0) + 1
    refine = []
    for c in sorted(hits, key=lambda c: -c["minm"])[:3]:
        P0 = np.array(c["P"]).reshape(V, 2)
        entry = {"start": c["start"], "minm0": c["minm"]}
        try:
            sol2 = least_squares(lambda P: circum_res(P.reshape(V, 2), F), P0.ravel(), method='trf',
                                 xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=50000)
            P2 = sol2.x.reshape(V, 2)
            r2 = float(np.max(np.abs(circum_res(P2, F))))
            coll2, conc2, sep2, which2, _ = gp_margins(P2)
            Pq = [[Fraction(float(x)) for x in row] for row in P2]
            rx = [abs(res_exact_at(Pq, T)) for T in F]
            rng2 = np.random.default_rng(10000 + c["start"])
            pert = []
            for _ in range(20):
                Pp = P2 + rng2.normal(0, 1e-6, size=P2.shape)
                cl, cn, sp, _, _ = gp_margins(Pp)
                pert.append(min(cl, cn, sp))
            entry.update({"res2": r2, "minm2": min(coll2, conc2, sep2), "which2": which2,
                          "exact_res_max": float(max(rx)),
                          "drift": float(np.max(np.abs(P2 - P0))),
                          "pert_min_margin": min(pert), "pert_max_margin": max(pert)})
        except Exception as e:
            entry["err"] = str(e)
        refine.append(entry)
    out[name] = {"converged": len(conv), "buckets": buckets, "hits": len(hits),
                 "hit_which_margin": which,
                 "best_hits": [{k: v for k, v in c.items() if k != "P"}
                               for c in sorted(hits, key=lambda c: -c["minm"])[:5]],
                 "refine": refine}
    print(name, "conv:", len(conv), "hits:", len(hits), "buckets:", buckets,
          "which:", which, flush=True)

with open("t354_verify_k5_result.json", "w") as f:
    json.dump(out, f, indent=1)
print("DONE", flush=True)
