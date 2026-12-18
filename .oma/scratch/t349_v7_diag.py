# t349_v7_diag.py - diagnose the 0/800: convergence vs margin-gate breakdown.
import json, math, itertools
import numpy as np
from scipy.optimize import least_squares

FANO = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
DESIGN = set(FANO)
ALL_TRIPLES = list(itertools.combinations(range(7), 3))

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-12: return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    return (ux, uy), math.dist((ux, uy), p)

rng = np.random.default_rng(349)
conv_hist = []; gate = {'resid':0, 'R':0, 'incidence':0, 'extraR':0, 'blowup':0, 'pass':0}
near_conv = 0
# family A: random starts
for restart in range(300):
    x0 = rng.standard_normal(15)
    def resid(z):
        pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
        R = z[14]
        out = []
        for t in FANO:
            o, Ri = circum(*[pts[i] for i in t])
            out.append(1e3 if Ri is None else Ri - R)
        return out
    try:
        sol = least_squares(resid, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    except Exception:
        continue
    z = sol.x
    m = max(abs(v) for v in sol.fun)
    conv_hist.append(m)
    if m > 1e-7: continue
    near_conv += 1
    pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
    R = z[14]
    if R <= 1e-6: gate['R'] += 1; continue
    ok_i = True
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        for j in range(7):
            if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3: ok_i = False
    if not ok_i: gate['incidence'] += 1; continue
    ok_e = True
    for t in ALL_TRIPLES:
        o, Ri = circum(*[pts[i] for i in t])
        if Ri is None or Ri > 1e6: ok_e = False; break
        if t not in DESIGN and abs(Ri - R) < 1e-3 * R: ok_e = False
    if not ok_e: gate['extraR'] += 1; continue
    gate['pass'] += 1

# family B: starts NEAR the concyclic family (7 pts on a circle, random angles)
convB = []; marginB = 0
for restart in range(100):
    angs = np.sort(rng.uniform(0, 2*math.pi, 7))
    R0 = 1.0 + 0.1*rng.standard_normal()
    x0 = np.array([R0*math.cos(a) for a in angs] + [R0*math.sin(a) for a in angs] + [R0])
    # perturb off the family
    x0 = x0 + 0.3*rng.standard_normal(15)
    def resid(z):
        pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
        R = z[14]
        out = []
        for t in FANO:
            o, Ri = circum(*[pts[i] for i in t])
            out.append(1e3 if Ri is None else Ri - R)
        return out
    try:
        sol = least_squares(resid, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    except Exception:
        continue
    z = sol.x
    m = max(abs(v) for v in sol.fun)
    convB.append(m)
    if m <= 1e-7:
        pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
        R = z[14]
        if R > 1e-6:
            # incidence check: concyclic family fails it universally
            bad = 0
            for t in FANO:
                o, Ri = circum(*[pts[i] for i in t])
                for j in range(7):
                    if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3: bad += 1
            if bad == 0: marginB += 1

ch = np.array(conv_hist)
out = {
 'familyA': {'n': len(ch), 'converged_lt_1e-7': near_conv,
   'resid_quantiles': {str(q): float(np.quantile(ch, q)) for q in [0.1,0.25,0.5,0.75,0.9]},
   'gates_after_convergence': gate},
 'familyB_concyclic_starts': {'n': len(convB),
   'converged_lt_1e-7': int(sum(1 for m in convB if m <= 1e-7)),
   'converged_and_margin_pass': marginB,
   'resid_quantiles': {str(q): float(np.quantile(np.array(convB), q)) for q in [0.5, 0.9]} if convB else None},
}
print(json.dumps(out, indent=1))
json.dump(out, open('t349_v7_diag_result.json', 'w'), indent=1)
