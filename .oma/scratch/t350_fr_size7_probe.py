# t350_fr_size7_probe.py - can a radius class reach size >= 5? Requires two
# overlapping 4-equal-radius 4-subsets sharing a triple {a,b,c}: e with
# R(abe)=R(ace)=R(bce)=r. Overdetermined (3 conditions, 2 unknowns) but the
# mirror construction had exact roots, so probe: least-squares minimize the
# 3-residual system over e from many random starts near a root construction.
import json, math, itertools
import numpy as np
from scipy.optimize import least_squares

nptest = np.random.default_rng(3505)

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-13:
        return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    return (ux, uy), math.hypot(ax-ux, ay-uy)

def mirror_case(r, t):
    h = math.sqrt(max(r*r - 1.0, 0.0))
    cx = 1.0 + r*math.cos(t); cy = h + r*math.sin(t)
    _, R_acd = circum((0.0, 0.0), (cx, cy), (cx, -cy))
    if R_acd is None:
        return None
    return R_acd - r

# find one exact root
root_t = None
for r in [1.2, 1.5, 2.0]:
    prev_v = None
    for i in range(20001):
        t = 2*math.pi*i/20000
        v = mirror_case(r, t)
        if v is None:
            prev_v = None
            continue
        if prev_v is not None and prev_v * v < 0:
            lo, hi = t - 2*math.pi/20000, t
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
            root_t = (lo+hi)/2
            break
        prev_v = v
    if root_t is not None:
        break
assert root_t is not None
h = math.sqrt(max(r*r - 1.0, 0.0))
cx = 1.0 + r*math.cos(root_t); cy = h + r*math.sin(root_t)
a = np.array([0.0, 0.0]); b = np.array([2.0, 0.0])
c = np.array([cx, cy]); d = np.array([cx, -cy])
pts4 = [a, b, c, d]
print('r =', r, 'root_t =', root_t)
print('4-set radii:', [circum(*[tuple(pts4[i]) for i in T])[1]
                       for T in itertools.combinations(range(4), 3)])

def sys_e(e):
    e = tuple(e)
    out = []
    for T in [(0, 1, 4), (0, 2, 4), (1, 2, 4)]:
        P = [tuple(pts4[i]) if i < 4 else e for i in T]
        _, Ri = circum(*P)
        out.append(1e3 if Ri is None else Ri - r)
    return out

def gp_ok_margined(pts5, marg=1e-3):
    min_cross = math.inf
    for ia, ib, ic in itertools.combinations(range(5), 3):
        cross = ((pts5[ib][0]-pts5[ia][0])*(pts5[ic][1]-pts5[ia][1])
                 - (pts5[ib][1]-pts5[ia][1])*(pts5[ic][0]-pts5[ia][0]))
        min_cross = min(min_cross, abs(cross))
    min_cd = math.inf
    for S in itertools.combinations(range(5), 4):
        cs = []
        for T in itertools.combinations(S, 3):
            o, _ = circum(*[pts5[i] for i in T])
            if o is None:
                return False
            cs.append(o)
        if all(math.dist(cs[0], c) < 1e-6 for c in cs[1:]):
            return False
        for c1, c2 in itertools.combinations(cs, 2):
            dv = math.dist(c1, c2)
            if dv > 1e-6:
                min_cd = min(min_cd, dv)
    return min_cross >= marg and min_cd >= marg

best = None
n_trivial = 0
n_concyclic = 0
for it in range(400):
    e0 = np.array([float(nptest.uniform(-2, 4)), float(nptest.uniform(-3, 3))])
    try:
        sol = least_squares(sys_e, e0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    except Exception:
        continue
    m = max(abs(x) for x in sol.fun)
    ee = sol.x
    trivial = (math.dist(tuple(ee), tuple(d)) < 1e-6
               or math.dist(tuple(ee), tuple(c)) < 1e-6)
    if m < 1e-10 and trivial:
        n_trivial += 1
        continue   # e == d or e == c: degenerate duplicate-point artifact
    if m < 1e-10 and not trivial:
        # GP check: e on K1(ab) makes {a,b,c,e} concyclic (the 1-dim solution
        # family of the constraint system) - reject, keep searching
        pts5 = [tuple(p) for p in pts4] + [tuple(ee)]
        if gp_ok_margined(pts5):
            best = (m, ee.copy())
            break
        n_concyclic += 1
        continue
    if best is None or m < best[0]:
        best = (m, ee.copy())
print('trivial (e==d or e==c) skipped:', n_trivial,
      '| concyclic-family (e on K1/K2) rejected:', n_concyclic)
if best is None:
    print('ALL solutions trivial - no nontrivial size>=5 class by search')
    json.dump({'r': r, 'root_t': root_t, 'all_trivial': True,
               'n_trivial_skips': n_trivial, 'n_concyclic_rejected': n_concyclic},
              open('t350_fr_size7_result.json', 'w'), indent=1)
    raise SystemExit(0)
print('best NONTRIVIAL 3-constraint residual:', best[0], 'at e =', best[1])
if best[0] < 1e-9:
    e = tuple(best[1])
    pts5 = [tuple(p) for p in pts4] + [e]
    rads = [circum(*[pts5[i] for i in T])[1]
            for T in itertools.combinations(range(5), 3)]
    cls = sum(1 for x in rads if x is not None and abs(x - r) < 1e-7)
    print('SIZE-5+ CLASS FOUND: class size', cls)
    json.dump({'r': r, 'root_t': root_t, 'e': e, 'class_size': cls,
               'radii': rads}, open('t350_fr_size7_result.json', 'w'), indent=1)
else:
    print('no nontrivial size>=5 class found (min residual %.3e, %d trivial skips)'
          % (best[0], n_trivial))
    json.dump({'r': r, 'root_t': root_t, 'best_residual': best[0],
               'n_trivial_skips': n_trivial, 'n_concyclic_rejected': n_concyclic,
               'e_best': list(map(float, best[1]))},
              open('t350_fr_size7_result.json', 'w'), indent=1)
