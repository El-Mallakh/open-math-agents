# t348b_crux_full.py - full-coverage rerun: the t348 crux tabulation on ALL
# margin solutions (t347 saved only the first 20 of 114). Same residual system
# and acceptance criteria as t347 P4, seeded for reproducibility.
import json, math
from collections import Counter
import numpy as np
from scipy.optimize import least_squares

TRIPLES = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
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

def ang(v): return math.atan2(v[1], v[0]) % (2*math.pi)
def orient(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
def star_true(poles):
    p0, p1, p2 = poles
    s0, s1, s2 = orient(p0,p1,(0,0)), orient(p1,p2,(0,0)), orient(p2,p0,(0,0))
    return (s0>1e-9 and s1>1e-9 and s2>1e-9) or (s0<-1e-9 and s1<-1e-9 and s2<-1e-9)

rng = np.random.default_rng(347)   # t347 seed convention
accepted = []
for restart in range(400):
    x0 = rng.standard_normal(9)
    def resid(z):
        pts = [(z[0],z[1]),(z[2],z[3]),(z[4],z[5]),(z[6],z[7])]
        R = z[8]
        out = []
        for t in TRIPLES:
            o, Ri = circum(*[pts[i] for i in t])
            out.append(1e3 if Ri is None else Ri - R)
        return out
    try:
        sol = least_squares(resid, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
    except Exception:
        continue
    z = sol.x
    if max(abs(v) for v in sol.fun) > 1e-7: continue
    pts = [tuple(z[i:i+2]) for i in range(0, 8, 2)]
    R = z[8]
    if R <= 1e-6: continue
    okm = True
    for t in TRIPLES:
        o, Ri = circum(*[pts[i] for i in t])
        for j in range(4):
            if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3: okm = False
    for t in __import__('itertools').combinations(range(4), 3):
        o, Ri = circum(*[pts[i] for i in t])
        if Ri is None or Ri > 1e6: okm = False
    if not okm: continue
    accepted.append((pts, R))
print('accepted:', len(accepted))

# tabulation over ALL accepted solutions
tab = Counter()
mg_hull = []; mg_int = []
dict_res = 0.0; eq_res = 0.0; t1_res = 0.0
for pts, R in accepted:
    centers = {t: circum(*[pts[i] for i in t])[0] for t in TRIPLES}
    for t in TRIPLES:
        o = centers[t]
        _, Ri = circum(*[pts[i] for i in t])
        eq_res = max(eq_res, abs(Ri - R)/R)
    inside = []
    for i in range(4):
        j, l, m = [x for x in range(4) if x != i]
        s = [orient(pts[j],pts[l],pts[i]), orient(pts[l],pts[m],pts[i]), orient(pts[m],pts[j],pts[i])]
        inside.append(all(v > 1e-9 for v in s) or all(v < -1e-9 for v in s))
    for ai in range(4):
        a = pts[ai]
        inv = {}
        for ci in range(4):
            if ci == ai: continue
            c = pts[ci]
            dc2 = (c[0]-a[0])**2 + (c[1]-a[1])**2
            inv[ci] = (R*R*(c[0]-a[0])/dc2, R*R*(c[1]-a[1])/dc2)
        taus = []
        for t in TRIPLES:
            if ai not in t: continue
            o = centers[t]
            for x in [y for y in t if y != ai]:
                dx, dy = pts[x][0]-a[0], pts[x][1]-a[1]
                ox, oy = o[0]-a[0], o[1]-a[1]
                dict_res = max(dict_res, abs((ox*dx+oy*dy) - (dx*dx+dy*dy)/2)/(R*R))
            taus.append(((o[0]-a[0])/R, (o[1]-a[1])/R))
            mid = ((a[0]+o[0])/2, (a[1]+o[1])/2)
            v1 = (mid[0]-a[0], mid[1]-a[1]); n1 = math.hypot(*v1)
            for x in [y for y in t if y != ai]:
                cp = inv[x]
                t1_res = max(t1_res, abs((cp[0]-v1[0])*v1[0] + (cp[1]-v1[1])*v1[1])/(n1*R))
        th = sorted(ang(t) for t in taus)
        g = [th[1]-th[0], th[2]-th[1], th[0]+2*math.pi-th[2]]
        mg = max(g)
        allSmall = mg < math.pi - 1e-9
        st = star_true([inv[ci] for ci in range(4) if ci != ai])
        hull = not inside[ai]
        tab[(hull, allSmall, st)] += 1
        (mg_hull if hull else mg_int).append(mg/math.pi)

print('tab (hull, allSmall, STAR):', dict(tab))
print('eq rad res:', eq_res, 'dict res:', dict_res, 't1 res:', t1_res)
print('maxgap/pi hull: min %.4f max %.4f (n=%d)' % (min(mg_hull), max(mg_hull), len(mg_hull)))
print('maxgap/pi interior: min %.4f max %.4f (n=%d)' % (min(mg_int), max(mg_int), len(mg_int)))
viol34 = sum(n for (h, aS, st), n in tab.items() if h and (aS or st))
viol5 = sum(n for (h, aS, st), n in tab.items() if aS != st)
print('C3/C4 violations:', viol34, ' C5 disagreements:', viol5)
sep_lo, sep_hi = max(mg_int), min(mg_hull)
print('SEPARATION: interior maxgap/pi <= %.4f  <  hull mingap/pi >= %.4f (boundary pi)' % (sep_lo, sep_hi))
check(eq_res < 1e-7 and dict_res < 1e-7, 'residual checks')
check(viol34 == 0, 'C3/C4 violated')
check(viol5 == 0, 'C5 violated')
check(sep_lo < 1.0 < sep_hi, 'separation gap does not straddle pi')
check(len(accepted) >= 100, 'too few accepted solutions')
print('FAILS:', fails)
print('ALL_CHECKS_PASS' if not fails else 'FAILURES')
json.dump({'accepted': len(accepted),
           'tab': {str(k): v for k, v in tab.items()},
           'mg_hull_min': min(mg_hull), 'mg_hull_max': max(mg_hull),
           'mg_int_min': min(mg_int), 'mg_int_max': max(mg_int),
           'res': [eq_res, dict_res, t1_res], 'fails': fails},
          open('t348b_crux_full_result.json', 'w'), indent=1)
json.dump([{'pts': p, 'R': r} for p, r in accepted], open('t348_all_solutions.json', 'w'))
