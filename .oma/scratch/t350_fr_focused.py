# t350_fr_focused.py - focused verification for the F_r lemma port:
#  (1) EXACT witness refuting claim (A): two unit circles C1 (center 0) and
#      C2 (center (2,0)) meet at the shared vertex v=(1,0); T1 = equilateral
#      triple on C1 through v, T2 = {v} + two points on C2. All radii exact
#      (both circles radius 1); GP verified with margins; all 10 radii listed.
#  (2) Mechanism check of the 2 t350_fr_lemma_precheck near-misses: E off the
#      Thales circle by delta => R({1,3,4}) deviation scales as delta^2
#      (stationary phase), while exact-on-circle forces {0,1,3,4} concyclic
#      (GP fails) - so those hits are tolerance-level, and the shared-edge
#      base's Thales locus is GP-blocked.
#  (3) Size-3 radius-class exploration at tight tolerance + GP margins
#      (structured 3-circle constructions + random search), to test whether
#      (B) |F_r| <= 3 and "size-3 spans exactly 4 points" survive exactly.
#  (4) Rotation family: rotate (B,C) about the shared vertex A by random
#      angles - congruent triangles => equal radii, sharing 1 vertex; GP rate.
import json, math, itertools
import numpy as np

TRIPLES = list(itertools.combinations(range(5), 3))

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-13:
        return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    return (ux, uy), math.hypot(ax-ux, ay-uy)

def gp_margins(pts):
    """return (ok, min_collinear_cross, min_concyclic_center_dist): the GP
    margins. ok = no 3 collinear (cross >= 1e-6) and no 4 concyclic (some
    triple-center pair differs by >= 1e-4 within each 4-subset)."""
    min_cross = math.inf
    for a, b, c in itertools.combinations(range(len(pts)), 3):
        cross = ((pts[b][0]-pts[a][0])*(pts[c][1]-pts[a][1])
                 - (pts[b][1]-pts[a][1])*(pts[c][0]-pts[a][0]))
        min_cross = min(min_cross, abs(cross))
    min_cd = math.inf
    n = len(pts)
    for S in itertools.combinations(range(n), 4):
        cs = []
        for T in itertools.combinations(S, 3):
            o, _ = circum(*[pts[i] for i in T])
            if o is None:
                return False, 0.0, 0.0
            cs.append(o)
        # 4 concyclic iff ALL centers equal; margin = closest pair of DISTINCT
        # centers; if all within 1e-6 -> concyclic
        agree = all(math.dist(cs[0], c) < 1e-6 for c in cs[1:])
        if agree:
            return False, min_cross, 0.0
        # margin: min distance between any two centers that differ by > 1e-6
        for c1, c2 in itertools.combinations(cs, 2):
            dv = math.dist(c1, c2)
            if dv > 1e-6:
                min_cd = min(min_cd, dv)
    return min_cross >= 1e-6, min_cross, min_cd

def all_radii(pts):
    return [circum(*[pts[i] for i in T]) for T in TRIPLES]

out = {}

# ---- (1) exact witness
C1 = (0.0, 0.0); C2 = (2.0, 0.0); r = 1.0
v = (1.0, 0.0)  # shared vertex, on both circles
A2 = (-0.5, math.sqrt(3)/2); A3 = (-0.5, -math.sqrt(3)/2)  # equilateral on C1
P = (2.0, 1.0); Q = (2.0, -1.0)  # on C2
pts = [v, A2, A3, P, Q]
ok, mc, mcd = gp_margins(pts)
rad = all_radii(pts)
rec1 = {'gp_ok': ok, 'min_collinear_cross': mc, 'min_concyclic_center_dist': mcd,
        'radii': [None if Ri is None else Ri for _, Ri in rad],
        'collision_pairs': []}
for (T1, R1), (T2, R2) in itertools.combinations(
        [(T, Ri) for T, (_, Ri) in zip(TRIPLES, rad)], 2):
    if R1 is not None and R2 is not None and abs(R1 - R2) < 1e-12:
        rec1['collision_pairs'].append({'T1': list(T1), 'T2': list(T2),
                                        'inter': len(set(T1) & set(T2)),
                                        'R': R1})
rec1['n_distinct_radii'] = len(set(round(Ri, 9) for _, Ri in rad if Ri is not None))
out['exact_witness'] = rec1

# ---- (2) Thales mechanism
base = [(0, 0), (1, 0), (2, 2), (0, -3)]
Tc = (0.5, -1.5); rT = math.sqrt(10)/2   # Thales circle: diameter (1,0)-(0,-3)
# note: (0,0) lies on it (right angle at origin) -> exact-on-circle E forces
# {0,1,3,4} concyclic -> GP fails. Off-circle E: R deviation ~ delta^2.
mech = []
for delta in [1e-2, 1e-3, 1e-4, 1e-5]:
    # E off the circle radially, near the recorded hit direction
    ang = math.atan2(0.079096 - (-1.5), 0.58203 - 0.5)
    E = (Tc[0] + (rT + delta)*math.cos(ang), Tc[1] + (rT + delta)*math.sin(ang))
    p5 = [tuple(map(float, p)) for p in base] + [E]
    ok5, mc5, mcd5 = gp_margins(p5)
    _, R012 = circum(*[p5[i] for i in (0, 1, 2)])
    _, R134 = circum(*[p5[i] for i in (1, 3, 4)])
    mech.append({'delta': delta, 'gp_ok': ok5, 'min_concyclic_center_dist': mcd5,
                 'R012': R012, 'R134': R134, 'abs_dev': abs(R012 - R134)})
out['thales_mechanism'] = mech

# ---- (3) size-3 class exploration
# (3a) structured: 3 circles radius 1, pairwise through needed vertices,
#      triples T12 (on K12), T13 (on K13), T23 (on K23) - search random
#      circle triples for a GP 5-set with a size-3 radius class.
nptest = np.random.default_rng(3503)
size3_hits = []
for it in range(30000):
    # random 5-set, tight grouping, GP margin required
    pts = [(float(nptest.uniform(-3, 3)), float(nptest.uniform(-3, 3))) for _ in range(5)]
    ok6, mc6, mcd6 = gp_margins(pts)
    if not ok6 or mcd6 < 1e-3:
        continue
    rad = all_radii(pts)
    groups = []
    for T, (_, Ri) in zip(TRIPLES, rad):
        if Ri is None:
            continue
        for g in groups:
            if abs(g[0] - Ri) < 1e-9 * max(1.0, abs(Ri)):
                g[1].append(T)
                break
        else:
            groups.append((Ri, [T]))
    for Ri, Ts in groups:
        if len(Ts) == 3:
            span = sorted(set(itertools.chain.from_iterable(Ts)))
            inters = [len(set(a) & set(b)) for a, b in itertools.combinations(Ts, 2)]
            size3_hits.append({'pts': [[round(c, 6) for c in p] for p in pts],
                               'span': len(span), 'inters': inters,
                               'mcd': mcd6})
            if len(size3_hits) >= 6:
                break
    if len(size3_hits) >= 6:
        break
out['size3_random_tight'] = {'n_hits': len(size3_hits), 'examples': size3_hits}

# ---- (4) rotation family (broad exact inter-1 collision family)
nrot = 0; nrot_gp = 0; worst = math.inf
for it in range(3000):
    A = (0.0, 0.0)
    B = (float(nptest.uniform(0.5, 2.0)), float(nptest.uniform(-1.5, 1.5)))
    C = (float(nptest.uniform(0.5, 2.0)), float(nptest.uniform(-1.5, 1.5)))
    th = float(nptest.uniform(0.3, 2.5))
    ca, sa = math.cos(th), math.sin(th)
    Bp = (ca*B[0] - sa*B[1], sa*B[0] + ca*B[1])
    Cp = (ca*C[0] - sa*C[1], sa*C[0] + ca*C[1])
    pts = [A, B, C, Bp, Cp]
    nrot += 1
    ok7, mc7, mcd7 = gp_margins(pts)
    if not ok7:
        continue
    nrot_gp += 1
    rad = all_radii(pts)
    R_ABC = rad[TRIPLES.index((0, 1, 2))][1]
    R_ABpCp = rad[TRIPLES.index((0, 3, 4))][1]
    worst = min(worst, abs(R_ABC - R_ABpCp))
    if abs(R_ABC - R_ABpCp) < 1e-9:
        # exact inter-1 collision under GP: another (A) refuter; record margin
        out.setdefault('rotation_inter1_gp', []).append(
            {'th': th, 'mcd': mcd7, 'dev': abs(R_ABC - R_ABpCp)})
        if len(out.get('rotation_inter1_gp', [])) >= 3:
            break
out['rotation_family'] = {'n': nrot, 'n_gp': nrot_gp,
                          'n_recorded_inter1': len(out.get('rotation_inter1_gp', []))}

# ---- (3b) mirror construction scan: size-3 radius class spanning 4 points
# a=(0,0), b=(2,0), r free; K1 = radius-r circle through a,b (center (1,h),
# h=sqrt(r^2-1)); c on K1; d = mirror(c) across line ab (x-axis) => d on the
# mirrored circle K2 (also radius r through a,b) => R(abc)=R(abd)=r; scan c
# for R(acd) = r (case (ii) realization). Roots via sign-change bisection.
def mirror_case(r, t):
    h = math.sqrt(max(r*r - 1.0, 0.0))
    # c on K1: (cx-1)^2 + (cy-h)^2 = r^2
    cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
    a = (0.0, 0.0); b = (2.0, 0.0); d = (cx, -cy)
    _, R_acd = circum(a, (cx, cy), d)
    if R_acd is None:
        return None
    return R_acd - r

scan = []
for r in [1.2, 1.5, 2.0, 3.0]:
    prev_t = None; prev_v = None
    roots = []
    for i in range(20001):
        t = 2*math.pi*i/20000
        v = mirror_case(r, t)
        if v is None:
            prev_t, prev_v = t, v
            continue
        if prev_v is not None and prev_v * v < 0:
            lo, hi = prev_t, t
            for _ in range(80):
                mid = (lo+hi)/2
                vm = mirror_case(r, mid)
                if vm is None:
                    break
                if vm * prev_v < 0:
                    hi = mid
                else:
                    lo = mid; prev_v = vm
            roots.append((lo+hi)/2)
        prev_t, prev_v = t, v
    for t in roots:
        h = math.sqrt(max(r*r - 1.0, 0.0))
        cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
        pts = [(0.0, 0.0), (2.0, 0.0), (cx, cy), (cx, -cy)]
        ok8, mc8, mcd8 = gp_margins(pts)
        rads = [circum(*[pts[i] for i in T])[1] for T in
                itertools.combinations(range(4), 3)]
        scan.append({'r': r, 't': t, 'gp4_ok': ok8, 'mcd': mcd8,
                     'triple_radii': rads,
                     'equal_count': sum(1 for x in rads if abs(x - r) < 1e-7)})
out['mirror_size3_scan'] = scan

json.dump(out, open('t350_fr_focused_result.json', 'w'), indent=1)
print(json.dumps(out, indent=1)[:4000])
