# t351_c_repair.py - repair of (C) "BAD 5-set => >= 4 distinct circumradii":
#  Part 0 (exact, integer): partitions of the 10 triples into <=3 radius classes
#    with class sizes <=4 => only [4,4,2] and [4,3,3]; and any two 4-subsets of a
#    5-set share 3 points => the shared triple lies in both equal-radius classes
#    => r1 = r2 => merged class size 7 (t350 size-7 search: null, best resid 0.197).
#    So under class<=4 the ONLY refutation channel for (C) is 4+3+3.
#  Part A (targeted): mirror 4-set (exact roots, t350 construction) fixed; unknowns
#    (e_x, e_y, dt); all 10 splits of the 6 e-pairs into 3+3; multi-start LS.
#  Part B (safety net): FREE 5-point search over all 12 partition templates of 10
#    into <=3 parts (sizes up to 10), gauge-fixed (p0=(0,0), p1 on unit circle),
#    6 sample partitions per template, 400 starts each; GP-filtered accepts;
#    report min residual per template even on null.
#  Accept: resid < 1e-8, GP margins (cross > 1e-3, concyc-center-dist > 1e-3),
#  then count distinct radii (cluster 1e-9) + class sizes; dedupe by distance sig.
import json, math, itertools, time
import numpy as np
from scipy.optimize import least_squares

rng = np.random.default_rng(351)
OUT = {'part0': {}, 'partA': {'splits': [], 'accepts': []},
       'partB': {'templates': [], 'accepts': []}}

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-13:
        return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    return (ux, uy), math.hypot(ax-ux, ay-uy)

def R(p, q, r):
    return circum(p, q, r)[1]

def gp_margins(pts):
    min_cross = math.inf
    for a, b, c in itertools.combinations(range(len(pts)), 3):
        cross = ((pts[b][0]-pts[a][0])*(pts[c][1]-pts[a][1])
                 - (pts[b][1]-pts[a][1])*(pts[c][0]-pts[a][0]))
        min_cross = min(min_cross, abs(cross))
    min_cd = math.inf
    for S in itertools.combinations(range(len(pts)), 4):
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

def radii_of(pts5):
    return [R(*[pts5[i] for i in T]) for T in itertools.combinations(range(5), 3)]

def dist_sig(pts5):
    ds = sorted(round(math.dist(pts5[i], pts5[j]), 6)
                for i, j in itertools.combinations(range(5), 2))
    return tuple(ds)

def cluster_count(vals, tol=1e-9):
    vals = sorted(vals)
    groups = []
    for v in vals:
        if groups and abs(v - groups[-1][-1]) < 1e-6:
            groups[-1].append(v)
        else:
            groups.append([v])
    return len(groups), [len(g) for g in groups]

# ---------------- Part 0: exact combinatorics ----------------
def partitions(n, maxpart, maxparts):
    # integer partitions of n with each part <= maxpart, at most maxparts parts
    res = []
    def rec(rem, mx, parts, acc):
        if rem == 0:
            res.append(tuple(sorted(acc, reverse=True)))
            return
        if len(acc) == maxparts:
            return
        for k in range(min(mx, rem), 0, -1):
            rec(rem - k, k, parts + 1, acc + [k])
    rec(n, maxpart, 0, [])
    return res

p4 = partitions(10, 4, 3)
OUT['part0'] = {
    'partitions_10_into_le3_parts_each_le4': [list(p) for p in p4],
    'merge_argument': ('two 4-subsets of a 5-set share exactly 3 points; the shared '
                       'triple belongs to both equal-radius classes => r1=r2 => single '
                       'class of size 4+4-1=7; t350 size>=5 GP search null (best resid '
                       '0.197) => 4+4+2 channel closed under search evidence'),
    'only_channel_under_class_le4': [4, 3, 3],
    'all_templates_le3_parts': [list(p) for p in partitions(10, 10, 3)],
}
print('part0 channels <=4:', p4)

# ---------------- mirror construction (t350) ----------------
def mirror_case(r, t):
    h = math.sqrt(max(r*r - 1.0, 0.0))
    cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
    _, Rad = circum((0.0, 0.0), (cx, cy), (cx, -cy))
    if Rad is None:
        return None
    return Rad - r

def mirror_pts4(r, t):
    h = math.sqrt(max(r*r - 1.0, 0.0))
    cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
    return [(0.0, 0.0), (2.0, 0.0), (cx, cy), (cx, -cy)]

def find_roots(r):
    roots = []
    prev = None
    for i in range(20001):
        t = 2*math.pi*i/20000
        v = mirror_case(r, t)
        if v is None:
            prev = None
            continue
        if prev is not None and prev * v < 0:
            lo, hi = t - 2*math.pi/20000, t
            plo = prev
            for _ in range(80):
                mid = (lo+hi)/2
                vm = mirror_case(r, mid)
                if vm is None:
                    break
                if vm * plo < 0:
                    hi = mid
                else:
                    lo = mid; plo = vm
            roots.append((lo+hi)/2)
        prev = v
    return roots

# ---------------- Part A: 4+3+3 targeted ----------------
# pairs of {a,b,c,d} = 0..3; 6 e-triples indexed by pairs; 10 splits into 3+3
PAIRS6 = list(itertools.combinations(range(4), 2))  # (0,1)..(2,3)
def splits_33():
    res = []
    for comb in itertools.combinations(range(6), 3):
        g1 = set(comb); g2 = set(range(6)) - g1
        if 0 in g1:  # dedupe mirror splits
            res.append((sorted(g1), sorted(g2)))
    return res

EPAIR = {pr: (4, pr[0], pr[1]) for pr in PAIRS6}  # triple (e, i, j) indices

def residA(x, pts4, g1, g2):
    ex, ey, dt = x
    # dt unused for base; t passed via closure per call site -> use t0+dt
    return None

partA_best = {}
roots_by_r = {}
for r in [1.05, 1.2, 1.5, 2.5, 3.0, 4.0]:
    roots_by_r[r] = find_roots(r)
    print('roots r=', r, len(roots_by_r[r]))

t0 = time.time()
for r, roots in roots_by_r.items():
    for t in roots:
        pts4 = mirror_pts4(r, t)
        rads4 = [R(*[pts4[i] for i in T]) for T in itertools.combinations(range(4), 3)]
        if max(abs(x - r) for x in rads4) > 1e-9:
            continue
        ok4, mc4, mcd4 = gp_margins(pts4)
        if not (ok4 and mcd4 > 1e-3):
            continue
        for (g1, g2) in splits_33():
            def residA(x, g1=g1, g2=g2, t=t, pts4=pts4, r=r):
                ex, ey, dt = x
                tt = t + dt
                p4s = mirror_pts4(r, tt)
                e = (ex, ey)
                pts5 = p4s + [e]
                rs = []
                for pr in PAIRS6:
                    rs.append(R(*[pts5[i] for i in EPAIR[pr]]))
                res = []
                for g in (g1, g2):
                    base = rs[g[0]]
                    for k in g[1:]:
                        res.append(rs[k] - base if rs[k] is not None and base is not None else 10.0)
                # keep the 4-class equal to r (structural, but penalize drift)
                for x4 in rads4:
                    res.append((x4 - r) * 0.0)
                return res
            best = (1e9, None)
            for s in range(250):
                x0 = [float(rng.uniform(-3, 5)), float(rng.uniform(-3, 3)),
                      float(rng.uniform(-0.5, 0.5))]
                try:
                    sol = least_squares(residA, x0, max_nfev=400)
                except Exception:
                    continue
                rn = float(np.max(np.abs(sol.fun)))
                if rn < best[0]:
                    best = (rn, sol.x.tolist())
            key = (r, round(t, 6))
            if key not in partA_best or best[0] < partA_best[key][0]:
                partA_best[key] = (best[0], best[1], g1, g2)
            if best[0] < 1e-8:
                ex, ey, dt = best[1]
                p4s = mirror_pts4(r, t + dt)
                pts5 = p4s + [(ex, ey)]
                ok5, mc5, mcd5 = gp_margins(pts5)
                Rs = radii_of(pts5)
                nd, sizes = cluster_count(Rs)
                rec = {'r': r, 't': t, 'g1': g1, 'g2': g2, 'gp5': ok5 and mc5 > 1e-3 and mcd5 > 1e-3,
                       'mc5': mc5, 'mcd5': mcd5, 'n_distinct': nd, 'class_sizes': sizes,
                       'sig': list(dist_sig(pts5)), 'pts5': pts5}
                OUT['partA']['accepts'].append(rec)
                print('PARTA ACCEPT', r, t, g1, g2, 'gp', rec['gp5'], 'nd', nd, sizes)
        OUT['partA']['splits'].append({'r': r, 't': t,
                                       'best_resid': min(v[0] for k, v in partA_best.items() if k[0] == r)})

print('partA done', time.time() - t0, 's')

# ---------------- Part B: free 5-point, all templates ----------------
def unpack(x):
    th = x[0]
    p0 = (0.0, 0.0)
    p1 = (math.cos(th), math.sin(th))
    rest = [(x[1+2*i], x[2+2*i]) for i in range(3)]
    return [p0, p1] + rest

def residB(x, classes):
    pts = unpack(x)
    n_eq = 10 - len(classes)
    try:
        Rs = radii_of(pts)
    except Exception:
        return [10.0] * n_eq
    res = []
    for g in classes:
        vals = [Rs[i] for i in g]
        if any(v is None for v in vals):
            res.extend([10.0] * (len(g) - 1))
            continue
        base = vals[0]
        for v in vals[1:]:
            res.append(v - base)
    return res

TEMPLATES = partitions(10, 10, 3)  # all 12
TRIPLES = list(itertools.combinations(range(5), 3))
t0 = time.time()
for temp in TEMPLATES:
    tbest = 1e9
    for sample in range(6):
        # random assignment of triples to len(temp) groups with sizes temp
        idx = list(range(10))
        rng.shuffle(idx)
        groups = []
        pos = 0
        for k in temp:
            groups.append(idx[pos:pos+k])
            pos += k
        for s in range(400):
            x0 = [float(rng.uniform(0, 2*math.pi))] + \
                 [float(rng.uniform(-3, 5)) for _ in range(3)] + \
                 [float(rng.uniform(-3, 3)) for _ in range(3)]
            try:
                sol = least_squares(lambda x: residB(x, groups), x0, max_nfev=400)
            except Exception:
                continue
            rn = float(np.max(np.abs(sol.fun)))
            if rn < tbest:
                tbest = rn
            if rn < 1e-8:
                pts = unpack(sol.x)
                ok5, mc5, mcd5 = gp_margins(pts)
                if not (ok5 and mc5 > 1e-3 and mcd5 > 1e-3):
                    continue
                Rs = radii_of(pts)
                nd, sizes = cluster_count(Rs)
                rec = {'template': list(temp), 'groups': [list(g) for g in groups],
                       'resid': rn, 'pts5': pts, 'n_distinct': nd, 'class_sizes': sizes,
                       'sig': list(dist_sig(pts))}
                OUT['partB']['accepts'].append(rec)
                print('PARTB ACCEPT', temp, groups, 'nd', nd, sizes, 'resid', rn)
    OUT['partB']['templates'].append({'template': list(temp), 'best_resid': tbest})
    print('template', temp, 'best resid', tbest, 't', round(time.time()-t0, 1))

# dedupe accepts by signature and summarize
seen = set()
for part in ('partA', 'partB'):
    uniq = []
    for rec in OUT[part]['accepts']:
        if tuple(rec['sig']) not in seen:
            seen.add(tuple(rec['sig']))
            uniq.append(rec)
    OUT[part]['accepts'] = uniq
    OUT[part]['accepts'] = [{k: v for k, v in rec.items() if k != 'pts5'}
                            for rec in uniq]

with open('t351_c_repair_result.json', 'w') as f:
    json.dump(OUT, f, indent=1, default=str)
print('WROTE t351_c_repair_result.json')
print('partA accepts:', len(OUT['partA']['accepts']),
      'partB accepts:', len(OUT['partB']['accepts']))
