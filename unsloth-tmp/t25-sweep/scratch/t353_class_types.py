# t353_class_types.py - A1 feasibility study (t353, El-Mallakh lane)
# Part A: exhaustive combinatorial enumeration of radius-fiber TYPES
#   F = k triples on 5 points with pair multiplicity <= 2 (the kernel-proved
#   constraint from fiber_pair_multiplicity), up to S_5 label symmetry.
#   k = 7 is a null control: 21 pair slots > 10 pairs * 2 => combinatorially EMPTY.
# Part B: per-type numerical feasibility. Unknowns: 5 points in R^2, radius
#   FIXED r = 1 (scale gauge). Equations (polynomial, no division): for each
#   T = (a,b,c) in F:  (|ab||bc||ca|)^2 - 4*cross^2 = 0   (= R(T) = 1, and
#   collinear/degenerate triangles get residual (abc)^2 > 0, i.e. penalized).
#   Multi-start least_squares (trf, underdetermined OK). Converged solutions
#   (max|res| < 1e-9) are GP-classified: collinearity margin (min |cross| over
#   all 10 triples), concyclicity margin (min |dist(d, circumcenter) - R| over
#   all 5 four-subsets), separation (min pairwise dist). GP-valid = all margins
#   > 1e-6. k = 4 is the positive control (mirror 4-set family of t350 should
#   show up GP-valid; concyclic quadruples show up degenerate).
import json, itertools, math, sys
from collections import Counter
import numpy as np
from scipy.optimize import least_squares

V = 5
ALL_TRIPLES = list(itertools.combinations(range(V), 3))

def pair_mults(F):
    c = Counter()
    for T in F:
        for pr in itertools.combinations(T, 2):
            c[pr] += 1
    return c

def admissible(F):
    return all(v <= 2 for v in pair_mults(F).values())

PERMS = list(itertools.permutations(range(V)))

def canon(F):
    best = None
    for perm in PERMS:
        img = tuple(sorted(tuple(sorted(perm[x] for x in T)) for T in F))
        if best is None or img < best:
            best = img
    return best

def type_report(rep):
    cnt = pair_mults(rep)
    heavy = sorted(p for p, v in cnt.items() if v == 2)
    light = sorted(p for p, v in cnt.items() if v == 1)
    absent = sorted(p for p in itertools.combinations(range(V), 2) if p not in cnt)
    return {"rep": [list(t) for t in rep], "heavy": [list(p) for p in heavy],
            "light": [list(p) for p in light], "absent": [list(p) for p in absent]}

def circum_res(P, F):
    res = []
    for T in F:
        a, b, c = P[list(T)]
        ab = math.dist(tuple(a), tuple(b))
        bc = math.dist(tuple(b), tuple(c))
        ca = math.dist(tuple(c), tuple(a))
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        res.append((ab*bc*ca)**2 - 4.0*cross*cross)
    return np.array(res)

def gp_margins(P):
    coll = math.inf
    for T in itertools.combinations(range(V), 3):
        a, b, c = P[list(T)]
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        coll = min(coll, abs(cross))
    conc = math.inf
    for Q in itertools.combinations(range(V), 4):
        a, b, c, d = P[list(Q)]
        ax, ay = a; bx, by = b; cx, cy = c
        dd = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
        if abs(dd) < 1e-12:
            conc = min(conc, 0.0)
            continue
        ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/dd
        uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/dd
        R = math.dist((ax, ay), (ux, uy))
        m = abs(math.dist(tuple(d), (ux, uy)) - R)
        conc = min(conc, m)
    sep = min(math.dist(tuple(P[i]), tuple(P[j]))
              for i in range(V) for j in range(i+1, V))
    return coll, conc, sep

def study(F, n_starts=200, seed=0):
    rng = np.random.default_rng(seed)
    conv = 0; gpvalid = 0; best_margins = -math.inf
    for s in range(n_starts):
        P0 = rng.uniform(-2, 2, size=(V, 2))
        try:
            sol = least_squares(lambda P: circum_res(P.reshape(V, 2), F), P0.ravel(),
                                method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                                max_nfev=20000)
        except Exception:
            continue
        P = sol.x.reshape(V, 2)
        r = float(np.max(np.abs(circum_res(P, F))))
        if r < 1e-9:
            conv += 1
            coll, conc, sep = gp_margins(P)
            m = min(coll, conc, sep)
            if m > 1e-6:
                gpvalid += 1
            if m > best_margins:
                best_margins = m
    return {"starts": n_starts, "converged": conv, "gp_valid": gpvalid,
            "best_min_margin_among_converged": best_margins}

out = {"partA": {}, "partB": {}}
for k in (4, 5, 6, 7):
    types = {}
    nF = 0
    for F in itertools.combinations(ALL_TRIPLES, k):
        if not admissible(F):
            continue
        nF += 1
        c = canon(F)
        types.setdefault(c, 0)
        types[c] += 1
    out["partA"][f"k{k}"] = {"n_admissible_F": nF, "n_iso_types": len(types)}
    print(f"k={k}: {nF} admissible F, {len(types)} iso types", flush=True)
    reps = list(types.keys())
    for ti, rep in enumerate(reps):
        info = type_report(rep)
        F = [tuple(t) for t in rep]
        st = study(F, n_starts=200, seed=1000*k + ti)
        key = f"k{k}_type{ti}"
        out["partB"][key] = {**info, **st}
        print(f"  {key}: rep={rep} heavy={len(info['heavy'])} "
              f"conv={st['converged']} gpvalid={st['gp_valid']} "
              f"best_margin={st['best_min_margin_among_converged']:.3e}", flush=True)

with open("t353_class_types_result.json", "w") as f:
    json.dump(out, f, indent=1)
print("DONE", flush=True)
