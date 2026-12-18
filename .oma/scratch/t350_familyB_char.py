# t350_familyB_char.py - EXACT RNG replay of t349_v7_diag.py (seed 349, family A
# 300 restarts consuming the stream first, then family B 100), save every family-B
# incidence-pass solution, and characterize each precisely:
#   * full gate margin table (signed distances from every threshold)
#   * concyclicity: spread of the 35 triple circumradii, max |Ri - R|
#   * incidence min-margin vs the 1e-3 cutoff; extraR min-margin vs 1e-3*R
#   * corrected 3-line-per-point gap classification (Fano: exactly 3 lines/point)
#   * tau-dictionary + T1 residuals (reused from margin2, gap bug fixed)
#   * jitter-reconvergence isolation + motion-invariant distance signature
# Question answered: which gate separates these 26 from the excluded
# consistent+small-gap class, and are they tolerance artifacts or genuine?
import json, math, itertools
import numpy as np
from scipy.optimize import least_squares

FANO = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
DESIGN = set(FANO)
ALL_TRIPLES = list(itertools.combinations(range(7), 3))


def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-12:
        return None, None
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


def pts_of(z):
    return [tuple(z[i:i+2]) for i in range(0, 14, 2)]


def sig_of(pts):
    return sorted(round(math.dist(pts[i], pts[j]), 4)
                  for i in range(7) for j in range(i+1, 7))


rng = np.random.default_rng(349)
# ---- family A: exact replay (RNG-stream consumption must match diag byte-for-byte)
for restart in range(300):
    x0 = rng.standard_normal(15)
    try:
        least_squares(resid_fn, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    except Exception:
        pass

# ---- family B: exact replay + save incidence-pass solutions
saved = []   # (z, resid_max)
n_convB = 0; n_inc_pass = 0
for restart in range(100):
    angs = np.sort(rng.uniform(0, 2*math.pi, 7))
    R0 = 1.0 + 0.1*rng.standard_normal()
    x0 = np.array([R0*math.cos(a) for a in angs] + [R0*math.sin(a) for a in angs] + [R0])
    x0 = x0 + 0.3*rng.standard_normal(15)
    try:
        sol = least_squares(resid_fn, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    except Exception:
        continue
    z = sol.x
    m = max(abs(v) for v in sol.fun)
    if m > 1e-7:
        continue
    n_convB += 1
    pts = pts_of(z)
    R = z[14]
    if R <= 1e-6:
        continue
    bad = 0
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        for j in range(7):
            if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3:
                bad += 1
    if bad == 0:
        n_inc_pass += 1
        saved.append((z, m))

print('family B replay: converged', n_convB, 'incidence-pass', n_inc_pass, flush=True)

# ---- dedupe + characterize
chars = []
sigs = []
for z, resid in saved:
    pts = pts_of(z)
    R = z[14]
    sig = sig_of(pts)
    if any(max(abs(a-b) for a, b in zip(sig, s)) < 1e-3 for s in sigs):
        continue
    sigs.append(sig)
    rec = {'resid_max': resid, 'R': R}
    # gate margins
    inc_margin = math.inf; inc_n_viol = 0
    centers = {}
    for t in FANO:
        o, Ri = circum(*[pts[i] for i in t])
        centers[t] = o
        for j in range(7):
            if j not in t:
                dv = abs(math.dist(o, pts[j]) - R)
                inc_margin = min(inc_margin, dv)
                if dv < 1e-3:
                    inc_n_viol += 1
    rec['inc_margin'] = inc_margin
    rec['inc_violations'] = inc_n_viol
    extra_margins = []
    extra_n_within = 0
    blow_max = 0.0
    rad_spread = []
    for t in ALL_TRIPLES:
        o, Ri = circum(*[pts[i] for i in t])
        if Ri is None:
            rad_spread.append(None)
            continue
        blow_max = max(blow_max, Ri)
        rad_spread.append(Ri)
        if t not in DESIGN:
            extra_margins.append(abs(Ri - R))
            if abs(Ri - R) < 1e-3 * R:
                extra_n_within += 1
    rec['extraR_min_margin'] = min(extra_margins) if extra_margins else None
    rec['extraR_n_within_1e3R'] = extra_n_within
    rec['blow_max_R'] = blow_max
    rs = [x for x in rad_spread if x is not None]
    rec['trip_radii_min'] = min(rs); rec['trip_radii_max'] = max(rs)
    rec['trip_radii_spread'] = max(rs) - min(rs)
    rec['n_degenerate_triples'] = sum(1 for x in rad_spread if x is None)
    rec['full_gate_pass'] = (inc_n_viol == 0 and extra_n_within == 0
                             and blow_max <= 1e6)
    # concyclicity verdict
    rec['concyclic_num'] = rec['trip_radii_spread'] < 1e-6
    # tau-dictionary + T1 residuals (margin2 code, unchanged: per-line solve)
    dict_res = 0.0; t1_res = 0.0
    for a in range(7):
        lines = [t for t in FANO if a in t]
        for t in lines:
            o = centers[t]
            xs = [x for x in t if x != a]
            M = []; rhs = []
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                M.append([dx, dy]); rhs.append((dx*dx+dy*dy)/2)
            det = M[0][0]*M[1][1] - M[0][1]*M[1][0]
            if abs(det) < 1e-12:
                continue
            vx = (rhs[0]*M[1][1] - rhs[1]*M[0][1])/det
            vy = (M[0][0]*rhs[1] - M[1][0]*rhs[0])/det
            for x in xs:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                dict_res = max(dict_res, abs(vx*dx+vy*dy - (dx*dx+dy*dy)/2)/(R*R))
        for t in lines:
            o = centers[t]
            mid = ((pts[a][0]+o[0])/2, (pts[a][1]+o[1])/2)
            v1 = (mid[0]-pts[a][0], mid[1]-pts[a][1]); n1 = math.hypot(*v1)
            for x in [y for y in t if y != a]:
                dx, dy = pts[x][0]-pts[a][0], pts[x][1]-pts[a][1]
                dc2 = dx*dx+dy*dy
                if dc2 < 1e-12:
                    continue
                cp = (R*R*dx/dc2, R*R*dy/dc2)
                t1_res = max(t1_res, abs((cp[0]-v1[0])*v1[0] + (cp[1]-v1[1])*v1[1])/(n1*R))
    rec['dict_res'] = dict_res; rec['t1_res'] = t1_res
    # corrected gap classification: 3 lines/point -> 3 gaps
    gap_stats = []
    for a in range(7):
        lines = [t for t in FANO if a in t]
        taus = []
        for t in lines:
            o = centers[t]
            taus.append(((o[0]-pts[a][0])/R, (o[1]-pts[a][1])/R))
        angs = sorted(math.atan2(ty, tx) % (2*math.pi) for tx, ty in taus)
        gaps = [(angs[(i+1) % 3] - angs[i]) % (2*math.pi) for i in range(3)]
        all_small = all(g < math.pi - 1e-9 for g in gaps)
        gap_stats.append({'all_gaps_lt_pi': all_small,
                          'min_gap_pi': min(gaps)/math.pi,
                          'max_gap_pi': max(gaps)/math.pi})
    rec['gap_stats'] = gap_stats
    rec['n_points_positively_spanning'] = sum(1 for g in gap_stats if g['all_gaps_lt_pi'])
    rec['n_points_excluded_pattern'] = sum(1 for g in gap_stats if g['all_gaps_lt_pi'])
    # jitter-reconvergence isolation
    jittered = z + 1e-6*rng.standard_normal(15)
    try:
        sol2 = least_squares(resid_fn, jittered, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        sig2 = sig_of(pts_of(sol2.x))
        rec['isolated'] = max(abs(a-b) for a, b in zip(sig, sig2)) < 1e-2
    except Exception:
        rec['isolated'] = False
    chars.append(rec)

out = {
    'n_saved': len(saved), 'n_distinct': len(chars),
    'n_convergedB': n_convB, 'n_inc_pass': n_inc_pass,
    'solutions': chars,
}
json.dump(out, open('t350_familyB_char_result.json', 'w'), indent=1)
print('distinct', len(chars), flush=True)
for i, c in enumerate(chars):
    print(i, 'inc_margin=%.2e' % c['inc_margin'],
          'extra_min=%.2e' % (c['extraR_min_margin'] or -1),
          'extra_within=%d' % c['extraR_n_within_1e3R'],
          'spread=%.2e' % c['trip_radii_spread'],
          'fullpass=%s' % c['full_gate_pass'],
          'span=%d' % c['n_points_positively_spanning'],
          'iso=%s' % c['isolated'], flush=True)
