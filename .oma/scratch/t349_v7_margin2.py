# t349_v7_margin2.py - the REAL probe: tabulate hull-vertex center-direction
# patterns on v=7 Fano(x2) margin solutions, found via concyclic-neighborhood
# starts (t349_v7_diag: 26/100 pass all gates from perturbed-concyclic starts,
# 0/300 from random starts - the margin component is reachable only near the
# concyclic family). Perturbation scales swept; accepted solutions verified by
# jitter-reconvergence (isolated genuine solutions); per point (4 Fano lines
# through it): tau-dictionary pinning (companions only) + T1 residual + cyclic
# gap classification of the 4 center directions:
#   cons-small = ALL consecutive gaps < pi (the hull-vertex EXCLUDED pattern)
#   far-arc    = some gap >= pi.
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

def resid_fn(z):
    pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
    R = z[14]
    out = []
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        out.append(1e3 if Ri is None else Ri - R)
    return out

def gates(z):
    pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
    R = z[14]
    if R <= 1e-6: return False, 'R'
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        if Ri is None: return False, 'deg'
        for j in range(7):
            if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3: return False, 'inc'
    for t in ALL_TRIPLES:
        o, Ri = circum(*[pts[i] for i in t])
        if Ri is None or Ri > 1e6: return False, 'blow'
        if t not in DESIGN and abs(Ri - R) < 1e-3 * R: return False, 'extraR'
    return True, 'pass'

rng = np.random.default_rng(349)
accepted = []   # (z, scale)
seen = []
for scale in [0.05, 0.1, 0.3, 1.0, 3.0]:
    npass = 0
    for restart in range(200):
        angs = np.sort(rng.uniform(0, 2*math.pi, 7))
        R0 = 1.0 + 0.1*rng.standard_normal()
        x0 = np.array([R0*math.cos(a) for a in angs] + [R0*math.sin(a) for a in angs] + [R0])
        x0 = x0 + scale*rng.standard_normal(15)
        try:
            sol = least_squares(resid_fn, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        except Exception:
            continue
        z = sol.x
        if max(abs(v) for v in sol.fun) > 1e-7: continue
        ok, why = gates(z)
        if not ok: continue
        npass += 1
        # dedupe: compare point-sets (motion+scale invariant: sorted pairwise dists)
        pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
        d = sorted(round(math.dist(pts[i], pts[j]), 4) for i in range(7) for j in range(i+1, 7))
        if any(max(abs(a-b) for a, b in zip(d, s)) < 1e-3 for s in seen): continue
        seen.append(d)
        accepted.append((z, scale))
        # jitter-reconvergence check: isolated genuine solution?
        jittered = z + 1e-6*rng.standard_normal(15)
        try:
            sol2 = least_squares(resid_fn, jittered, xtol=1e-15, ftol=1e-15, gtol=1e-15)
            z2 = sol2.x
            pts2 = [tuple(z2[i:i+2]) for i in range(0, 14, 2)]
            d2 = sorted(round(math.dist(pts2[i], pts2[j]), 4) for i in range(7) for j in range(i+1, 7))
            close = max(abs(a-b) for a, b in zip(d, d2)) < 1e-2
        except Exception:
            close = False
        if not close:
            accepted[-1] = (z, scale, False)
    print('scale', scale, 'passes', npass, 'total distinct', len(accepted), flush=True)

# tabulation
dict_res_B = 0.0; t1_res = 0.0; n_pts = 0
cons_small = []; far_arc = 0
gap_min = math.inf; gap_max = -math.inf
per_sol = []
for entry in accepted:
    z, scale = entry[0], entry[1]
    iso = entry[2] if len(entry) > 2 else True
    pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
    R = z[14]
    centers = {t: circum(*[pts[i] for i in t])[0] for t in FANO}
    sol_stats = {'cons_small': 0, 'far': 0, 'min_gap_pi': None, 'max_gap_pi': None}
    for a in range(7):
        lines = [t for t in FANO if a in t]
        taus = []
        for t in lines:
            o = centers[t]
            xs = [x for x in t if x != a]
            taus.append(((o[0]-pts[a][0])/R, (o[1]-pts[a][1])/R))
            M = []; rhs = []
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                M.append([dx, dy]); rhs.append((dx*dx+dy*dy)/2)
            det = M[0][0]*M[1][1] - M[0][1]*M[1][0]
            if abs(det) < 1e-12: continue
            vx = (rhs[0]*M[1][1] - rhs[1]*M[0][1])/det
            vy = (M[0][0]*rhs[1] - M[1][0]*rhs[0])/det
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                dict_res_B = max(dict_res_B, abs(vx*dx+vy*dy - (dx*dx+dy*dy)/2)/(R*R))
            mid = ((pts[a][0]+o[0])/2, (pts[a][1]+o[1])/2)
            v1 = (mid[0]-pts[a][0], mid[1]-pts[a][1]); n1 = math.hypot(*v1)
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                dc2 = dx*dx+dy*dy
                if dc2 < 1e-12: continue
                cp = (R*R*dx/dc2, R*R*dy/dc2)
                t1_res = max(t1_res, abs((cp[0]-v1[0])*v1[0] + (cp[1]-v1[1])*v1[1])/(n1*R))
        angs = sorted(math.atan2(ty, tx) % (2*math.pi) for tx, ty in taus)
        gaps = [(angs[(i+1) % 4] - angs[i]) % (2*math.pi) for i in range(4)]
        all_small = all(g < math.pi - 1e-9 for g in gaps)
        n_pts += 1
        sol_stats['min_gap_pi'] = min(sol_stats['min_gap_pi'] or 9, min(gaps)/math.pi)
        sol_stats['max_gap_pi'] = max(sol_stats['max_gap_pi'] or 0, max(gaps)/math.pi)
        gap_min = min(gap_min, min(gaps)); gap_max = max(gap_max, max(gaps))
        if all_small:
            cons_small.append((len(accepted), a))
            sol_stats['cons_small'] += 1
        else:
            far_arc += 1
            sol_stats['far'] += 1
    per_sol.append({'scale': scale, 'isolated': iso, **sol_stats})

out = {
    'n_solutions': len(accepted),
    'n_isolated': sum(1 for e in accepted if (e[2] if len(e) > 2 else True)),
    'points_tabulated': n_pts,
    'excluded_pattern_points': len(cons_small),
    'far_arc_points': far_arc,
    'dict_res_companion_solve': dict_res_B,
    't1_res': t1_res,
    'gap_min_over_pi': gap_min/math.pi if accepted else None,
    'gap_max_over_pi': gap_max/math.pi if accepted else None,
    'per_solution': per_sol,
}
print(json.dumps({k: v for k, v in out.items() if k != 'per_solution'}, indent=1))
json.dump(out, open('t349_v7_margin2_result.json', 'w'), indent=1)
