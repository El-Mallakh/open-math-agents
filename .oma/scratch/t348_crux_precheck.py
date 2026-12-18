# t348_crux_precheck.py - THE CRUX probe (t347 queue item 1):
# center-direction dictionary + hull-vertex gap/(STAR) cross-tabulation on the
# REAL v=4 margin solutions saved by t347 (p4_accepted, 114 solutions), plus a
# convex-biased margin search (A2) targeting the convex-position region.
#
# Dictionary (exact linear algebra, circumcenter identity):
#   circle Gamma_i radius R through a with companion points x, y, center o:
#     (D1) <o-a, x-a> = |x-a|^2 / 2   (and same for y)  [perp bisector]
#     (D2) tau_i = (o-a)/R unit center-direction; cos angle(tau_i, e_x) = rho_x/(2R)
#   => tau_i is PINNED by the two companion directions + distances.
# Tests per solution per point a:
#   C1 equal-radius: ||o-a| - R| small on every triple circle
#   C2 dictionary identity residual (D1) ~ 0 (scaled by R^2)
#   C3 HULL-vertex necessary condition: some consecutive gap of sorted tau
#      directions >= pi (far-arc)  [t347: hull vertex => every link cycle (STAR)-false]
#   C4 hull vertex => (STAR)-false (0 not in int conv of the 3 inverted poles)
#   C5 theorem-agreement: allSmall (max gap < pi) <=> (STAR) on real solutions
#   C6 T1 incidence on real solutions: inverted companions on the tangent line
#      at mid(a,o); side-sign pattern of companions on each tangent recorded
# A2: convex-biased scipy search (initial guesses from convex quadrilaterals):
#   does ANY convex-position margin solution exist? (t347: 0/400 generic)
import json, math, itertools, random, time
from collections import Counter

SOL = json.load(open('t347_angular_precheck_result.json'))['p4_accepted']
TRIPLES = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
fails = []
def check(cond, msg):
    if not cond:
        fails.append(msg)

def circum(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-12: return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    o = (ux, uy)
    return o, math.dist(o, p)

def ang(v):
    return math.atan2(v[1], v[0]) % (2*math.pi)

def gaps3(taus):
    th = sorted(ang(t) for t in taus)
    g = [th[1]-th[0], th[2]-th[1], (th[0]+2*math.pi)-th[2]]
    return max(g), g

def orient(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])

def star_true(poles):  # is origin strictly inside triangle poles (rel. coords)?
    p0, p1, p2 = poles
    s0, s1, s2 = orient(p0,p1,(0,0)), orient(p1,p2,(0,0)), orient(p2,p0,(0,0))
    return (s0>1e-9 and s1>1e-9 and s2>1e-9) or (s0<-1e-9 and s1<-1e-9 and s2<-1e-9)

stats = Counter()
maxgap_hull = []; maxgap_interior = []
biggest_pair_is = Counter()   # which tau-pair carries the far arc at hull vertices
tab = Counter()               # (hull, allSmall, star)
t1_res_max = 0.0; dict_res_max = 0.0; eqrad_res_max = 0.0
signpat = Counter()
for sol in SOL:
    pts = [tuple(p) for p in sol['points']]; R = sol['R']
    centers = {}
    for t in TRIPLES:
        o, Ri = circum(*[pts[i] for i in t])
        centers[t] = o
        eqrad_res_max = max(eqrad_res_max, abs(Ri - R)/R)
    # hull status per point: inside(i, others)?
    inside = []
    for i in range(4):
        rest = [j for j in range(4) if j != i]
        j, l, m = rest
        s = [orient(pts[j],pts[l],pts[i]), orient(pts[l],pts[m],pts[i]), orient(pts[m],pts[j],pts[i])]
        inside.append(all(v > 1e-9 for v in s) or all(v < -1e-9 for v in s))
    for ai in range(4):
        a = pts[ai]
        thru = [t for t in TRIPLES if ai in t]
        taus = []; edges = []
        inv = {}
        for ci in range(4):
            if ci == ai: continue
            c = pts[ci]
            dc2 = (c[0]-a[0])**2 + (c[1]-a[1])**2
            inv[ci] = ((a[0] + R*R*(c[0]-a[0])/dc2 - a[0]), (a[1] + R*R*(c[1]-a[1])/dc2 - a[1]))
        ok_local = True
        for t in thru:
            o = centers[t]
            comp = sorted(x for x in t if x != ai)
            # D1 dictionary identity for both companions
            for x in comp:
                dx, dy = pts[x][0]-a[0], pts[x][1]-a[1]
                ox, oy = o[0]-a[0], o[1]-a[1]
                res = (ox*dx + oy*dy) - (dx*dx+dy*dy)/2
                dict_res_max = max(dict_res_max, abs(res)/(R*R))
            tau = ((o[0]-a[0])/R, (o[1]-a[1])/R)
            taus.append(tau)
            edges.append(tuple(comp))
            # C6 T1 incidence + side signs on tangent line at mid(a,o)
            mid = ((a[0]+o[0])/2, (a[1]+o[1])/2)
            v1 = (mid[0]-a[0], mid[1]-a[1])
            n1 = math.hypot(*v1)
            d = (-v1[1]/n1, v1[0]/n1)
            signs = []
            for x in comp:
                cp = inv[x]
                t1res = abs((cp[0]-(mid[0]-a[0]))*v1[0] + (cp[1]-(mid[1]-a[1]))*v1[1]) / (n1*R)
                t1_res_max = max(t1_res_max, t1res)
                sgn = (cp[0]*d[0] + cp[1]*d[1])
                signs.append(1 if sgn > 1e-9 else (-1 if sgn < -1e-9 else 0))
            signpat[tuple(sorted(signs))] += 1
        pole3 = [inv[ci] for ci in range(4) if ci != ai]
        if len(set(edges)) != 3 or len(pole3) != 3:
            ok_local = False
        mg, g = gaps3(taus)
        allSmall = mg < math.pi - 1e-9
        st = star_true(pole3)
        hull = not inside[ai]
        tab[(hull, allSmall, st)] += 1
        if hull:
            maxgap_hull.append(mg/math.pi)
            # which tau-pair carries the max gap (index in thru order)
            th = sorted(((ang(t), i) for i, t in enumerate(taus)))
            gapw = [(th[(k+1) % 3][0] - th[k][0]) % (2*math.pi) for k in range(3)]
            kmax = gapw.index(max(gapw))
            i1, i2 = th[kmax][1], th[(kmax+1) % 3][1]
            biggest_pair_is[tuple(sorted((min(i1,i2), max(i1,i2))))] += 1
        else:
            maxgap_interior.append(mg/math.pi)
        stats['hull' if hull else 'interior'] += 1
        if not ok_local:
            stats['degenerate_local'] += 1

print('C1 equal-radius residual max (rel):', eqrad_res_max)
print('C2 dictionary identity residual max (rel):', dict_res_max)
print('C6 T1 incidence residual max (rel):', t1_res_max)
check(eqrad_res_max < 1e-7, 'C1 equal-radius residual too big')
check(dict_res_max < 1e-7, 'C2 dictionary identity violated')
check(t1_res_max < 1e-5, 'C6 T1 incidence violated')
print('point stats:', dict(stats))
print('tab (hull, allSmall, STAR):', dict(tab))
viol_c34 = sum(1 for (h, aS, st), n in tab.items() if h and (aS or st))
print('C3/C4 hull-vertex violations (allSmall or STAR at a hull vertex):', viol_c34)
check(viol_c34 == 0, 'C3/C4 violated: hull vertex with allSmall or STAR')
viol_c5 = sum(1 for (h, aS, st), n in tab.items() if aS != st)
print('C5 allSmall!=STAR cells:', viol_c5)
check(viol_c5 == 0, 'C5 theorem-agreement violated on real solutions')
if maxgap_hull:
    print('max-gap/pi at hull vertices: min %.3f med %.3f max %.3f' % (
        min(maxgap_hull), sorted(maxgap_hull)[len(maxgap_hull)//2], max(maxgap_hull)))
if maxgap_interior:
    print('max-gap/pi at interior points: min %.3f med %.3f max %.3f' % (
        min(maxgap_interior), sorted(maxgap_interior)[len(maxgap_interior)//2], max(maxgap_interior)))
print('far-arc carrier pair (position in thru-order):', dict(biggest_pair_is))
print('tangent side-sign patterns (sorted) over all (point,circle):', dict(signpat))

# ---------------- A2: convex-biased margin search ----------------
def a2_run(n_restart=400, seed=348):
    import numpy as np
    from scipy.optimize import least_squares
    rng = np.random.default_rng(seed)
    accepted = []; stats2 = Counter()
    def resid(z):
        pts = [(z[0],z[1]),(z[2],z[3]),(z[4],z[5]),(z[6],z[7])]
        R = z[8]
        out = []
        for t in TRIPLES:
            o, Ri = circum(*[pts[i] for i in t])
            out.append(1e3 if Ri is None else Ri - R)
        return out
    for restart in range(n_restart):
        th = np.sort(rng.uniform(0, 2*math.pi, 4))
        rr = rng.uniform(0.7, 1.3, 4)
        pts0 = [(rr[k]*math.cos(th[k]), rr[k]*math.sin(th[k])) for k in range(4)]
        x0 = np.array([v for p in pts0 for v in p] + [float(rng.uniform(0.5, 2.0))])
        x0[:8] += rng.normal(0, 0.3, 8)
        try:
            soln = least_squares(resid, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        except Exception:
            continue
        z = soln.x
        if max(abs(v) for v in soln.fun) > 1e-7:
            continue
        pts = [tuple(z[i:i+2]) for i in range(0, 8, 2)]
        R = z[8]
        if R <= 1e-6:
            continue
        okm = True
        for t in TRIPLES:
            o, Ri = circum(*[pts[i] for i in t])
            for j in range(4):
                if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3:
                    okm = False
        if not okm:
            stats2['margin_fail'] += 1
            continue
        any_inside = False
        for i in range(4):
            j, l, m = [x for x in range(4) if x != i]
            s = [orient(pts[j],pts[l],pts[i]), orient(pts[l],pts[m],pts[i]), orient(pts[m],pts[j],pts[i])]
            if all(v > 1e-9 for v in s) or all(v < -1e-9 for v in s):
                any_inside = True
        stats2['convex' if not any_inside else 'nonconvex'] += 1
        accepted.append({'restart': restart, 'R': R, 'convex_position': not any_inside,
                         'points': pts})
    return accepted, stats2

print('A2 convex-biased search running...')
acc2, st2 = a2_run()
print('A2 stats:', dict(st2))
conv2 = [a for a in acc2 if a['convex_position']]
print('A2 convex-position margin solutions:', len(conv2))
check(len(conv2) == 0, 'A2 FOUND convex-position margin solution - mechanism claim broken')
if conv2:
    json.dump(conv2, open('t348_convex_solutions.json', 'w'))

print('FAILS:', fails)
print('ALL_CHECKS_PASS' if not fails else 'FAILURES')
json.dump({'stats': dict(stats), 'tab': {str(k): v for k, v in tab.items()},
           'res': {'eqrad': eqrad_res_max, 'dict': dict_res_max, 't1': t1_res_max},
           'a2_stats': dict(st2), 'a2_convex': len(conv2), 'fails': fails},
          open('t348_crux_precheck_result.json', 'w'), indent=1)
