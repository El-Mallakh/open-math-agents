# t349_v7_margin.py - queue item (2) t348: DESIGN-SIDE FORCING-PRINCIPLE PROBE.
# Geometry: the v=7 2-(7,3,2) design = Fano plane x2 (each line twice; 7 unique
# triples). A "margin solution" = 7 points in R^2 with R > 0 such that the
# circumradius of EVERY Fano line equals R, with margin/non-degeneracy:
#   (i)  no 4th point within 1e-3 of any line's circle (no extra incidences),
#   (ii) no NON-design triple has circumradius within 1e-3*R of R (no extra
#        monochromatic-radius structure among the other 28 triples),
#   (iii) all circumradii finite and <= 1e6 (no near-collinear blowups).
# For every accepted solution and every point a: the circles through a are the
# 4 Fano lines through a. For each, compute the center direction tau=(o-a)/R:
#   * PIN it two independent ways and record residuals:
#       (A) circumcenter o (direct),
#       (B) the t348 tau-dictionary: <o-a, x-a> = |x-a|^2/2 for each companion
#           x of the line - solve the 2x2 linear system from two companions
#           (the dictionary pins tau from companion points ALONE - the exact
#           computable handle banked in OMA.Closure827).
#   * T1 check: inversion of a companion x at power R^2 lands on the tangent
#     line to C(a, R/2) at the foot mid(a,o)  (orthogonality residual).
#   * CLASSIFY the direction pattern: sorted cyclic consecutive gaps of the 4
#     tau-angles; "cons-small" = ALL gaps < pi (the (STAR)-true / hull-vertex-
#     EXCLUDED pattern), else "far-arc" (some gap >= pi).
# PROBE QUESTION: does the excluded consistent+small-gap ordering EVER appear
# at a point of a genuine margin solution? (t348: 333/333 hull-vertex events at
# v=4 were far-arc, 111/111 interior all-small - the phase transition is sharp.)
import json, math, itertools
import numpy as np
from scipy.optimize import least_squares

FANO = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
DESIGN_TRIPLES = set(FANO)
ALL_TRIPLES = list(itertools.combinations(range(7), 3))
fails = []
def check(cond, msg):
    if not cond: fails.append(msg)

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-12: return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    o = (ux, uy)
    return o, math.dist(o, p)

rng = np.random.default_rng(349)
accepted = []
for restart in range(800):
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
    if max(abs(v) for v in sol.fun) > 1e-7: continue
    pts = [tuple(z[i:i+2]) for i in range(0, 14, 2)]
    R = z[14]
    if R <= 1e-6: continue
    ok = True
    # (i) no extra point incidence on any line circle
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        if Ri is None: ok = False; break
        for j in range(7):
            if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3: ok = False
        if not ok: break
    # (ii) no extra near-R triple + (iii) finite radii
    if ok:
        for t in ALL_TRIPLES:
            o, Ri = circum(*[pts[i] for i in t])
            if Ri is None or Ri > 1e6: ok = False; break
            if t not in DESIGN_TRIPLES and abs(Ri - R) < 1e-3 * R: ok = False
            if not ok: break
    if not ok: continue
    accepted.append((pts, R))
print('accepted:', len(accepted), 'of 800 restarts', flush=True)

# tabulation
dict_res_A = 0.0   # dictionary residual using circumcenter tau (sanity)
dict_res_B = 0.0   # dictionary residual of the 2x2 solve from companions only
t1_res = 0.0
n_pts = 0
cons_small = []    # (sol_idx, pt) with ALL gaps < pi  (excluded pattern)
far_arc = 0
gap_min = math.inf; gap_max = -math.inf
prof_hist = {}
for si, (pts, R) in enumerate(accepted):
    centers = {}
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        centers[t] = o
    for a in range(7):
        lines = [t for t in FANO if a in t]
        assert len(lines) == 4
        taus = []
        for t in lines:
            o = centers[t]
            xs = [x for x in t if x != a]
            # (A) direct center direction
            taus.append(((o[0]-pts[a][0])/R, (o[1]-pts[a][1])/R))
            # (B) dictionary from companions: <o-a, x-a> = |x-a|^2/2 for BOTH companions
            #     -> 2x2 linear system for v = o - a
            M = []; rhs = []
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                M.append([dx, dy]); rhs.append((dx*dx+dy*dy)/2)
            det = M[0][0]*M[1][1] - M[0][1]*M[1][0]
            if abs(det) < 1e-12:
                fails.append('degenerate companion frame'); continue
            vx = (rhs[0]*M[1][1] - rhs[1]*M[0][1])/det
            vy = (M[0][0]*rhs[1] - M[1][0]*rhs[0])/det
            # residual of the dictionary under the companion-solved v
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                dict_res_B = max(dict_res_B, abs(vx*dx+vy*dy - (dx*dx+dy*dy)/2)/(R*R))
            # cross-check B against A
            dict_res_A = max(dict_res_A, abs(vx-(o[0]-pts[a][0]))/R + abs(vy-(o[1]-pts[a][1]))/R)
            # T1: inverted companion on tangent line at foot mid(a,o)
            mid = ((pts[a][0]+o[0])/2, (pts[a][1]+o[1])/2)
            v1 = (mid[0]-pts[a][0], mid[1]-pts[a][1]); n1 = math.hypot(*v1)
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                dc2 = dx*dx+dy*dy
                if dc2 < 1e-12: continue
                cp = (R*R*dx/dc2, R*R*dy/dc2)
                t1_res = max(t1_res, abs((cp[0]-v1[0])*v1[0] + (cp[1]-v1[1])*v1[1])/(n1*R))
        # direction pattern of the 4 taus
        angs = sorted(math.atan2(ty, tx) % (2*math.pi) for tx, ty in taus)
        gaps = [(angs[(i+1) % 4] - angs[i]) % (2*math.pi) for i in range(4)]
        all_small = all(g < math.pi - 1e-9 for g in gaps)
        n_pts += 1
        if all_small:
            cons_small.append((si, a))
        else:
            far_arc += 1
        gap_min = min(gap_min, min(gaps)); gap_max = max(gap_max, max(gaps))
        key = tuple(round(g/math.pi, 3) for g in sorted(gaps, reverse=True))
        prof_hist[key] = prof_hist.get(key, 0) + 1

out = {
    'accepted': len(accepted),
    'points_tabulated': n_pts,
    'excluded_pattern_points': len(cons_small),
    'far_arc_points': far_arc,
    'dict_res_direct': dict_res_A,
    'dict_res_companion_solve': dict_res_B,
    't1_res': t1_res,
    'gap_min_over_pi': gap_min/math.pi,
    'gap_max_over_pi': gap_max/math.pi,
    'cons_small_examples': cons_small[:10],
    'fails': fails[:10],
}
print(json.dumps(out, indent=1))
json.dump(out, open('t349_v7_margin_result.json', 'w'), indent=1)
check(len(accepted) > 0, 'ZERO accepted margin solutions')
check(dict_res_B < 1e-6, 'companion-solve dictionary residual too large')
check(t1_res < 1e-6, 'T1 residual too large on v=7')
print('ALL_CHECKS_PASS' if not fails else 'FAILS: ' + str(fails[:5]))
