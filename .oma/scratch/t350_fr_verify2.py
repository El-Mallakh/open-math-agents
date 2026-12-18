# t350_fr_verify2.py - tight verification of the mirror-construction roots and
# 5-point extension; plus a fixed generic exact witness for claim (A).
#  (1) Re-find mirror roots at r in [1.05, 4], refine to 1e-14, report the
#      four triple radii with FULL precision, the pairwise distances, and the
#      non-concyclicity center distances. Test: are all four radii equal to r
#      at 1e-12 while the 4-set is non-concyclic (margin > 1e-3)?
#  (2) Add a generic 5th point e (random, then GP-repaired by resampling);
#      verify the 5-set is GP with margins; report the radius class of the
#      collided radius (size >= 4 expected) and the count of distinct radii.
#  (3) Fixed exact witness for (A): C1 = unit circle at origin, C2 = unit
#      circle at (d, 0), d in (0, 2); shared vertices v, w; T1 = {v} + two
#      GENERIC points on C1; T2 = {v} + two GENERIC points on C2; verify GP
#      with margins and R(T1) = R(T2) = 1 exactly (structural).
import json, math, itertools
import numpy as np

nptest = np.random.default_rng(3504)

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-13:
        return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    return (ux, uy), math.hypot(ax-ux, ay-uy)

def gp_margins(pts):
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
        if all(math.dist(cs[0], c) < 1e-6 for c in cs[1:]):
            return False, min_cross, 0.0
        for c1, c2 in itertools.combinations(cs, 2):
            dv = math.dist(c1, c2)
            if dv > 1e-6:
                min_cd = min(min_cd, dv)
    return min_cross >= 1e-6, min_cross, min_cd

def mirror_case(r, t):
    h = math.sqrt(max(r*r - 1.0, 0.0))
    cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
    _, R_acd = circum((0.0, 0.0), (cx, cy), (cx, -cy))
    if R_acd is None:
        return None
    return R_acd - r

out = {'mirror_roots': [], 'five_ext': [], 'witnessA': []}

# ---- (1)+(2) mirror roots + 5-point extension
for r in [1.05, 1.2, 1.5, 2.0, 2.5, 3.0, 4.0]:
    roots = []
    prev_v = None
    for i in range(40001):
        t = 2*math.pi*i/40000
        v = mirror_case(r, t)
        if v is None:
            prev_v = None
            continue
        if prev_v is not None and prev_v * v < 0:
            lo, hi = t - 2*math.pi/40000, t
            plo = prev_v
            for _ in range(100):
                mid = (lo+hi)/2
                vm = mirror_case(r, mid)
                if vm is None:
                    break
                if vm * plo < 0:
                    hi = mid
                else:
                    lo = mid; plo = vm
            roots.append((lo+hi)/2)
        prev_v = v
    for t in roots:
        h = math.sqrt(max(r*r - 1.0, 0.0))
        cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
        pts4 = [(0.0, 0.0), (2.0, 0.0), (cx, cy), (cx, -cy)]
        rads4 = [circum(*[pts4[i] for i in T])[1]
                 for T in itertools.combinations(range(4), 3)]
        dev = max(abs(x - r) for x in rads4)
        ok4, mc4, mcd4 = gp_margins(pts4)
        # centers of the four triples (concyclicity margin)
        rec = {'r': r, 't': t, 'radii_dev_max': dev,
               'radii': rads4, 'gp4_ok': ok4, 'mcd4': mcd4,
               'all_equal_1e12': dev < 1e-12, 'nonconcyclic_1e3': mcd4 > 1e-3}
        out['mirror_roots'].append(rec)
        if not (rec['all_equal_1e12'] and ok4 and mcd4 > 1e-3):
            continue
        # (2) 5-point extension: sample generic e until GP with margins
        for attempt in range(200):
            e = (float(nptest.uniform(-3, 5)), float(nptest.uniform(-3, 3)))
            pts5 = pts4 + [e]
            ok5, mc5, mcd5 = gp_margins(pts5)
            if ok5 and mc5 > 1e-3 and mcd5 > 1e-3:
                break
        else:
            continue
        rads5 = [circum(*[pts5[i] for i in T]) for T in
                 itertools.combinations(range(5), 3)]
        Rs = [Ri for _, Ri in rads5 if Ri is not None]
        cls = [T for T, (_, Ri) in zip(itertools.combinations(range(5), 3), rads5)
               if Ri is not None and abs(Ri - r) < 1e-9]
        out['five_ext'].append({'r': r, 't': t, 'gp5': True, 'mc5': mc5, 'mcd5': mcd5,
                                'class_size_at_r': len(cls), 'class_triples': [list(c) for c in cls],
                                'n_distinct_radii_1e9': len(set(round(x, 9) for x in Rs)),
                                'min_pair_radius_gap': min(abs(a-b) for a, b in itertools.combinations(sorted(set(round(x, 9) for x in Rs)), 2)) if len(set(round(x, 9) for x in Rs)) > 1 else None})

# ---- (3) fixed generic witness for (A)
for it in range(200):
    d0 = float(nptest.uniform(0.6, 1.8))
    r0 = 1.0
    half = math.sqrt(max(r0*r0 - (d0/2)**2, 0.0))
    v = (d0/2, half); w = (d0/2, -half)
    a1 = float(nptest.uniform(0, 2*math.pi)); a2 = float(nptest.uniform(0, 2*math.pi))
    a3 = float(nptest.uniform(0, 2*math.pi)); a4 = float(nptest.uniform(0, 2*math.pi))
    p1 = (r0*math.cos(a1), r0*math.sin(a1)); p2 = (r0*math.cos(a2), r0*math.sin(a2))
    q1 = (d0 + r0*math.cos(a3), r0*math.sin(a3)); q2 = (d0 + r0*math.cos(a4), r0*math.sin(a4))
    # order: 0=v, 1=p1, 2=p2, 3=q1, 4=q2 ; T1={0,1,2} on C1, T2={0,3,4} on C2
    pts = [v, p1, p2, q1, q2]
    ok, mc, mcd = gp_margins(pts)
    if not ok or mc < 1e-3 or mcd < 1e-3:
        continue
    R1 = circum(*[pts[i] for i in (0, 1, 2)])[1]
    R2 = circum(*[pts[i] for i in (0, 3, 4)])[1]
    out['witnessA'].append({'d': d0, 'R_T1': R1, 'R_T2': R2,
                            'dev': abs(R1 - R2), 'mc': mc, 'mcd': mcd,
                            'inter': len(set((0, 1, 2)) & set((0, 3, 4)))})
    if len(out['witnessA']) >= 5:
        break

json.dump(out, open('t350_fr_verify2_result.json', 'w'), indent=1)
print('mirror roots:', len(out['mirror_roots']),
      'all_equal_1e12 & GP:', sum(1 for x in out['mirror_roots'] if x['all_equal_1e12'] and x['gp4_ok'] and x['nonconcyclic_1e3']))
for x in out['five_ext']:
    print('five_ext r=%.2f class=%d distinct=%d mingap=%s' % (x['r'], x['class_size_at_r'], x['n_distinct_radii_1e9'], x['min_pair_radius_gap']))
print('witnessA:', len(out['witnessA']), 'max dev', max((x['dev'] for x in out['witnessA']), default=None))
for x in out['mirror_roots'][:12]:
    print('root r=%.2f dev=%.2e mcd4=%.3e eq12=%s gp=%s' % (x['r'], x['radii_dev_max'], x['mcd4'], x['all_equal_1e12'], x['gp4_ok']))
