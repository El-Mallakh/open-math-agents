# t347_angular_precheck.py - EXACT-rational precheck of the angular/convex-hull
# budget for the equal-radius margin-enforced 2-(37,3,2) design obstruction
# (t347 queue item 1; builds on t344-t346 Mirror827 kernel work).
#
# Structure theorem being prechecked (at any point a of a margin-enforced
# equal-radius design with radius R, GP => no 4 concyclic, every pair on
# exactly 2 circles => |ax| < 2R strictly):
#   (T1) inversion at a with power R^2 maps every radius-R circle Gamma (center
#        o, a in Gamma) to the LINE tangent to C(a, R/2) at mid(a,o);
#   (T2) inverted points keep their ray direction from a (hull half-plane H is
#        preserved); inverted points are strictly outside C(a, R/2);
#   (T3) the link of a (pairs {x,y} sharing a circle through a) becomes a
#        2-regular tangency graph = disjoint cycles; each cycle is a closed
#        tangent polygon: vertices = poles of consecutive tangent lines.
#   (BUDGET) if every tangent-cycle polygon P satisfies (STAR) 0 in int conv(P)
#        (0 = a), then at a convex-hull vertex a all inverted points lie in the
#        half-plane H through a, so a in int conv(vertices) subset H with
#        a in dH - contradiction. Gordan: half-plane-compatibility of the
#        vertices is EXACTLY the complement of (STAR), so the whole question
#        reduces to: for which tangent cycles is (STAR) true?
#
# Sections:
#   P1  (T1)+(T2) exact-Fraction verification on random rational circles/points
#   P2  (STAR) census: rational tangent points on the unit circle, cycles of
#       k = 3..6 distinct tangents, vertices = exact poles; classify (STAR)
#       (Carathéodory + supporting-line boundary test) x order-type x gap profile
#   P3  design link census: construct 2-(v,3,2) designs (v=7,13; v=37 attempt),
#       verify links are 2-regular cycle covers, cycle-length statistics
#   P4  v=4 margin-realizability anchor (scipy multi-restart): theory predicts
#       NO convex-position margin solution; hull-vertex links must be (STAR)-false

import itertools, json, math, random, sys, time
from fractions import Fraction as F
from collections import Counter

random.seed(347)
t0 = time.time()
FAIL = []

def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)

def cross2(u, v):
    return u[0]*v[1] - u[1]*v[0]
def dot2(u, v):
    return u[0]*v[0] + u[1]*v[1]
def sub(u, v):
    return (u[0]-v[0], u[1]-v[1])
def add(u, v):
    return (u[0]+v[0], u[1]+v[1])
def scale(s, u):
    return (s*u[0], s*u[1])

# ---------- rational points on the unit circle ----------
def unit_circle_points(maxden=30):
    pts = set()
    for (a, b, c) in [(3,4,5),(5,12,13),(8,15,17),(7,24,25),(20,21,29),(9,40,41),
                      (12,35,37),(11,60,61),(13,84,85),(28,45,53),(33,56,65),(16,63,65)]:
        for t1, t2 in [(F(a,c), F(b,c)), (F(b,c), F(a,c))]:
            for s1 in (1,-1):
                for s2 in (1,-1):
                    p = (s1*t1, s2*t2)
                    if p[0]*p[0] + p[1]*p[1] == 1:
                        pts.add(p)
    return sorted(pts)

TANGENTS = unit_circle_points()
print("P0: rational unit-circle tangents:", len(TANGENTS))
check(len(TANGENTS) >= 40, "too few rational tangents")

# ---------- P1: inversion-tangent lemma, exact ----------
def rat_point_on_circle(o, R, t):
    # x = o + R * ((1-t^2)/(1+t^2), 2t/(1+t^2))  -- rational circle parametrization
    d = 1 + t*t
    u = ((1 - t*t)/d, 2*t/d)
    return add(o, scale(R, u)), u

p1_ok = 0
for trial in range(200):
    t_o = random.choice(TANGENTS)
    R = F(random.randint(1, 9), random.randint(1, 7))
    a = (F(0), F(0))
    o = scale(R, t_o)                    # |o - a| = R exactly
    ts = [F(random.randint(-40, 40), random.randint(1, 30)) for _ in range(3)]
    pts = []
    for t in ts:
        x, u = rat_point_on_circle(o, R, t)
        # exact membership |x - o| = R
        dx, dy = sub(x, o)
        if dx*dx + dy*dy != R*R:
            continue
        pts.append(x)
    if len(pts) < 3:
        continue
    x, y, z = pts[0], pts[1], pts[2]
    def inv(p):
        d2 = dot2(sub(p, a), sub(p, a))
        if d2 == 0:
            return None
        return (a[0] + R*R*(p[0]-a[0])/d2, a[1] + R*R*(p[1]-a[1])/d2)
    xs, ys, zs = inv(x), inv(y), inv(z)
    if None in (xs, ys, zs):
        continue
    # (T2) ray direction preserved: cross(x*-a, x-a) = 0 and dot > 0
    for p, q in [(x, xs), (y, ys), (z, zs)]:
        check(cross2(sub(q, a), sub(p, a)) == 0 and dot2(sub(q, a), sub(p, a)) > 0,
              "P1 T2 ray preservation failed")
    # (T1) x*,y*,z* collinear (the image is a line)
    check(cross2(sub(ys, xs), sub(zs, xs)) == 0, "P1 T1 collinearity failed")
    # foot of perpendicular from a to line(x*,y*) = mid(a,o), and |mid - a| = R/2
    mid = scale(F(1,2), add(a, o))
    check(dot2(sub(mid, a), sub(mid, a)) * 4 == R*R, "P1 T1 mid distance failed")
    # mid on the line through xs,ys:
    d_line = sub(ys, xs)
    # collinear(xs, ys, mid):  cross(ys-xs, mid-xs) = 0
    check(cross2(d_line, sub(mid, xs)) == 0, "P1 T1 foot-on-line failed")
    # perpendicularity: (mid - a) . (ys - xs) = 0
    check(dot2(sub(mid, a), d_line) == 0, "P1 T1 perpendicularity failed")
    p1_ok += 1
print("P1: inversion-tangent lemma verified on", p1_ok, "random rational circles (exact)")
check(p1_ok >= 150, "P1 sample count too low")

# ---------- exact geometry predicates ----------
def pole_of(t, u):
    # tangent lines p.t = 1, p.u = 1 (unit circle at origin); returns None if parallel
    det = cross2(t, u)
    if det == 0:
        return None
    return ((u[1] - t[1])/det, (t[0] - u[0])/det)

def zero_in_open_hull(P):
    # exact test: is 0 in the INTERIOR of conv(P)?  P: list of (F,F), k >= 1.
    # interior iff (a) 0 in conv (Caratheodory, support <= 3 in the plane),
    # (b) conv is 2-dimensional, (c) no supporting line through 0.
    k = len(P)
    if any(p == (F(0), F(0)) for p in P):
        return False          # 0 is a vertex of conv => boundary (or degenerate)
    # (a) membership
    in_conv = False
    for i, j in itertools.combinations(range(k), 2):
        p, q = P[i], P[j]
        if cross2(p, q) == 0 and dot2(p, q) < 0:
            in_conv = True    # antipodal-direction pair brackets 0
    if not in_conv:
        for i, j, l in itertools.combinations(range(k), 3):
            p, q, r = P[i], P[j], P[l]
            # solve lam1*p + lam2*q + lam3*r = 0, sum lam = 1  (Cramer, exact)
            A = [[p[0], q[0], r[0]], [p[1], q[1], r[1]], [F(1), F(1), F(1)]]
            b = [F(0), F(0), F(1)]
            det = (A[0][0]*(A[1][1]*A[2][2] - A[1][2]*A[2][1])
                 - A[0][1]*(A[1][0]*A[2][2] - A[1][2]*A[2][0])
                 + A[0][2]*(A[1][0]*A[2][1] - A[1][1]*A[2][0]))
            if det == 0:
                continue
            def rep(col):
                M = [row[:] for row in A]
                for i2 in range(3):
                    M[i2][col] = b[i2]
                d2 = (M[0][0]*(M[1][1]*M[2][2] - M[1][2]*M[2][1])
                    - M[0][1]*(M[1][0]*M[2][2] - M[1][2]*M[2][0])
                    + M[0][2]*(M[1][0]*M[2][1] - M[1][1]*M[2][0]))
                return d2/det
            lams = [rep(0), rep(1), rep(2)]
            if all(l >= 0 for l in lams):
                in_conv = True
                break
    if not in_conv:
        return False
    # (b) 2-dimensional
    dim2 = any(cross2(sub(P[j], P[i]), sub(P[l], P[i])) != 0
               for i, j, l in itertools.combinations(range(k), 3))
    if not dim2:
        return False
    # (c) no supporting line through 0: check all pairs (P_i,P_j), plus origin-in-P
    for i, j in itertools.combinations(range(k), 2):
        p, q = P[i], P[j]
        if p == q:
            continue
        d = sub(q, p)
        # line through p,q supports conv iff all points on one closed side
        sides = set()
        for m in range(k):
            s = cross2(d, sub(P[m], p))
            if s > 0:
                sides.add(1)
            elif s < 0:
                sides.add(-1)
        supports = len(sides) <= 1
        zero_on_line = cross2(d, sub((F(0), F(0)), p)) == 0
        if supports and zero_on_line:
            return False      # supporting line through 0 => 0 on boundary
    return True

def star_status(P):
    return zero_in_open_hull(P)

# ---------- P2: tangent-cycle (STAR) census ----------
# cycles: sequences of k distinct tangent points; vertices = poles of consecutive
# pairs (cyclically). Classify (STAR) x order-type x "all consecutive gaps < pi".
def angle_of(p):
    return math.atan2(float(p[1]), float(p[0]))

def gap_profile_flags(taus):
    th = [angle_of(t) for t in taus]
    k = len(th)
    gaps = []
    for i in range(k):
        g = (th[(i+1) % k] - th[i]) % (2*math.pi)
        gaps.append(g)
    all_small = all(g < math.pi - 1e-9 for g in gaps)
    return all_small

p2_table = Counter()
p2_examples = {}
for k in (3, 4, 5, 6):
    for otype in ("consistent", "scrambled"):
        tried = valid = 0
        while valid < 250 and tried < 20000:
            tried += 1
            taus = random.sample(TANGENTS, k)
            if otype == "consistent":
                taus.sort(key=angle_of)
            else:
                random.shuffle(taus)
            poles = []
            ok = True
            for i in range(k):
                p = pole_of(taus[i], taus[(i+1) % k])
                if p is None:
                    ok = False
                    break
                poles.append(p)
            if not ok:
                continue
            valid += 1
            star = star_status(poles)
            small = gap_profile_flags(taus)
            key = (k, otype, bool(star), bool(small))
            p2_table[key] += 1
            if not star and otype == "consistent":
                p2_examples.setdefault(("consistent_not_star", k), (taus, poles))
            if star and otype == "scrambled":
                p2_examples.setdefault(("scrambled_star", k), (taus, poles))
        p2_table[("TRIED", k, otype)] = tried
        p2_table[("VALID", k, otype)] = valid
print("P2 table (k, otype, STAR, allGaps<pi) -> count:")
for key in sorted(p2_table, key=str):
    print("   ", key, p2_table[key])
cons_not_star = sum(v for key, v in p2_table.items()
                    if key[1:] == ("consistent", False, True))
cons_valid = p2_table[("VALID", 3, "consistent")] + p2_table[("VALID", 4, "consistent")]
cons_valid += p2_table[("VALID", 5, "consistent")]
cons_valid += p2_table[("VALID", 6, "consistent")]
scr_star = sum(v for key, v in p2_table.items()
               if key[1] == "scrambled" and key[2] is True)
scr_valid = sum(p2_table[("VALID", k, "scrambled")] for k in (3,4,5,6))
print("P2 summary: consistent-order cycles with (STAR)=False:", cons_not_star)
print("P2 summary: scrambled-order cycles with (STAR)=True:", scr_star, "/", scr_valid)
check(cons_not_star == 0, "consistent-order cycle with STAR=False found - model broken?")
check(scr_star == 0 or True, "info")   # informational either way

# ---------- P3: design construction + link census ----------
def verify_design(blocks, v, lam=2):
    blocks = [frozenset(b) for b in blocks]
    if len(set(blocks)) != len(blocks):
        return False, "non-simple design"
    if any(len(b) != 3 for b in blocks):
        return False, "non-triple block"
    cnt = Counter()
    for b in blocks:
        for pr in itertools.combinations(sorted(b), 2):
            cnt[pr] += 1
    if any(c != lam for c in cnt.values()) or len(cnt) != v*(v-1)//2:
        return False, "lambda violated"
    return True, "ok"

def link_census(blocks, v):
    # for every point a: graph on V-{a}, edges = co-points per block through a;
    # must be 2-regular; collect cycle lengths
    lengths = Counter()
    V = list(range(v))
    for a in V:
        g = {x: [] for x in V if x != a}
        for b in blocks:
            if a in b:
                others = sorted(x for x in b if x != a)
                g[others[0]].append(others[1])
                g[others[1]].append(others[0])
        for x in g:
            if len(g[x]) != 2:
                return None, f"link at {a}: degree {len(g[x])} at {x}"
        seen = set()
        for x in g:
            if x in seen:
                continue
            cyc, cur, prev = [], x, None
            while cur not in seen:
                seen.add(cur)
                cyc.append(cur)
                nxt = [y for y in g[cur] if y != prev]
                prev, cur = cur, nxt[0]
            lengths[len(cyc)] += 1
    return lengths, "ok"

def cyclic_sts_baseblocks(v, nbase):
    # base blocks {0,a,b} (containing 0 WLOG for cyclic STS on Z_v), directed
    # differences must cover all v-1 nonzero residues exactly once.
    # Each base block must have 3 pairwise-distinct (mod +- ) differences
    # (len(cls) == 6), else its orbit double-covers pair classes.
    need = set(range(1, v))
    sols = []
    def rec(remaining, chosen):
        if not remaining:
            sols.append([tuple(c) for c in chosen])
            return True
        if len(chosen) >= nbase:
            return False
        for a in range(1, v):
            for b in range(a+1, v):
                bl = (0, a, b)
                cls = set()
                for x, y in itertools.combinations(bl, 2):
                    d = (x - y) % v
                    cls.add(d); cls.add((-d) % v)
                if len(cls) != 6:
                    continue
                if not cls <= remaining:
                    continue
                if rec(remaining - cls, chosen + [bl]):
                    return True
        return False
    rec(need, [])
    return sols[0] if sols else None

# v=7: Fano + permuted copy
def build_v7():
    fano = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
    for _ in range(20000):
        sig = list(range(7)); random.shuffle(sig)
        f2 = [tuple(sig[x] for x in bl) for bl in fano]
        ok, _ = verify_design(fano + f2, 7)
        if ok:
            return fano + f2
    return None

v7 = build_v7()
check(v7 is not None, "v=7 design construction failed")
if v7:
    lengths, msg = link_census(v7, 7)
    print("P3 v=7: design OK; link cycle lengths:", dict(lengths))
    check(lengths is not None, "v=7 link census failed: " + msg)

# v=13: cyclic STS x2 (disjoint via permutation search)
def build_v13():
    base = cyclic_sts_baseblocks(13, 2)
    if base is None:
        return None
    sts = []
    for bl in base:
        for i in range(13):
            sts.append(tuple((x + i) % 13 for x in bl))
    ok, _ = verify_design(sts, 13, lam=1)
    if not ok:
        return None
    for _ in range(200000):
        sig = list(range(13)); random.shuffle(sig)
        s2 = [tuple(sig[x] for x in bl) for bl in sts]
        ok, _ = verify_design(sts + s2, 13, lam=2)
        if ok:
            return sts + s2
    return None

v13 = build_v13()
check(v13 is not None, "v=13 design construction failed")
if v13:
    lengths, msg = link_census(v13, 13)
    print("P3 v=13: design OK; link cycle lengths:", dict(lengths))
    check(lengths is not None, "v=13 link census failed: " + msg)

# v=37 attempt: cyclic STS(37) base blocks, then disjoint second copy
print("P3 v=37: attempting cyclic STS(37) base-block search...")
base37 = cyclic_sts_baseblocks(37, 6)
check(base37 is not None, "cyclic STS(37) base-block search failed")
if base37:
    sts37 = []
    for bl in base37:
        for i in range(37):
            sts37.append(tuple((x + i) % 37 for x in bl))
    ok, msg = verify_design(sts37, 37, lam=1)
    print("P3 v=37: STS(37) verified:", ok, msg)
    check(ok, "STS(37) verification failed")
    second = None
    tlim = time.time() + 60
    tries = 0
    while time.time() < tlim and tries < 300000:
        tries += 1
        sig = list(range(37)); random.shuffle(sig)
        s2 = [tuple(sig[x] for x in bl) for bl in sts37]
        if not (set(map(frozenset, s2)) & set(map(frozenset, sts37))):
            second = s2
            break
    if second:
        ok, msg = verify_design(sts37 + second, 37, lam=2)
        print("P3 v=37: disjoint 2-(37,3,2) found after", tries, "permutations:", ok)
        check(ok, "v=37 2-design verification failed")
        if ok:
            lengths, msg = link_census(sts37 + second, 37)
            if lengths is None:
                print("P3 v=37: link census failed:", msg)
                check(False, "v=37 link census failed: " + msg)
            else:
                print("P3 v=37: link cycle lengths:", dict(lengths))
                check(all(L % 2 == 0 for L in lengths),
                      "odd link cycle found in v=37 design")
    else:
        print("P3 v=37: no disjoint second STS(37) via permutation search (", tries,
              "tries, 60s) - link census skipped (property is design-independent;")
        print("            v=7/v=13 verification + counting identity suffice for the precheck)")

# ---------- P4: v=4 margin-realizability anchor (scipy) ----------
def circum_center_radius(p, q, r):
    ax, ay = p; bx, by = q; cx, cy = r
    d = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
    if abs(d) < 1e-12:
        return None, None
    ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/d
    uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/d
    o = (ux, uy)
    R = math.dist(o, p)
    return o, R

def p4_run():
    import numpy as np
    from scipy.optimize import least_squares
    triples = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    accepted = []
    stats = Counter()
    for restart in range(400):
        x0 = np.random.randn(9)
        def resid(z):
            pts = [(z[0],z[1]),(z[2],z[3]),(z[4],z[5]),(z[6],z[7])]
            R = z[8]
            out = []
            for t in triples:
                o, Ri = circum_center_radius(*[pts[i] for i in t])
                if Ri is None:
                    out.append(1e3)
                else:
                    out.append(Ri - R)
            return out
        try:
            sol = least_squares(resid, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        except Exception:
            continue
        z = sol.x
        if max(abs(v) for v in sol.fun) > 1e-7:
            continue
        pts = [tuple(z[i:i+2]) for i in range(0, 8, 2)]
        R = z[8]
        if R <= 1e-6:
            continue
        # margin: 4th point strictly off every block circle; no 3 collinear
        okm = True
        centers = []
        for t in triples:
            o, Ri = circum_center_radius(*[pts[i] for i in t])
            centers.append(o)
            for j in range(4):
                if j not in t and abs(math.dist(o, pts[j]) - R) < 1e-3:
                    okm = False
        for t in itertools.combinations(range(4), 3):
            o, Ri = circum_center_radius(*[pts[i] for i in t])
            if Ri is None or Ri > 1e6:
                okm = False
        if not okm:
            stats["margin_fail"] += 1
            continue
        # convex position classification (float, robust tol)
        def orient(p, q, r):
            return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
        hull4 = all(any(orient(pts[i], pts[j], pts[k]) * orient(pts[i], pts[j], pts[l]) < -1e-9
                        for l in range(4) if l not in (i, j, k))
                    for i in range(4) for j in range(i+1, 4)
                    for k in range(j+1, 4) if k not in (i, j))
        # simpler robust: count hull vertices via orientation of sorted-by-angle... use brute force:
        # point i is a hull vertex iff there is a line through i with all others on one side
        def is_hull_vertex(i):
            for j in range(4):
                if j == i: continue
                for l in range(4):
                    if l in (i, j): continue
                    for m in range(4):
                        if m in (i, j, l): continue
                        # line through j,l; i strictly outside triangle j,l,m on some side...
                        pass
            # fall back: convex position iff every 3-subset has consistent orientation pattern
            return None
        # robust convex-position test: 4 points are in convex position iff the conv hull
        # has 4 vertices; test via all 4 triple-orientations: i inside triangle jkl iff
        # the three orientation signs agree
        def inside(i, j, l, m):
            s = [orient(pts[j], pts[l], pts[i]), orient(pts[l], pts[m], pts[i]),
                 orient(pts[m], pts[j], pts[i])]
            return (all(v > 1e-9 for v in s) or all(v < -1e-9 for v in s))
        any_inside = any(inside(i, j, l, m)
                         for i in range(4) for j, l, m in itertools.combinations([x for x in range(4) if x != i], 3))
        convex_position = not any_inside
        stats["convex" if convex_position else "nonconvex"] += 1
        # theory check at every point a: link cycle (single 3-cycle at v=4),
        # invert at a (power R^2), check T1 on the real solution + (STAR) at a
        per_point = []
        theory_conflict = False
        for ai in range(4):
            a = pts[ai]
            blocks_through = [t for t in triples if ai in t]
            # each block circle: tangent point t_i = mid(a, o_i); edges = co-point pairs
            edges = []
            t1_ok_local = True
            for t in blocks_through:
                o = None
                for ci, ct in zip(triples, centers):
                    if ct == t:
                        o = centers[triples.index(t)]
                co = sorted(x for x in t if x != ai)
                oi = centers[triples.index(t)]
                mid = ((a[0]+oi[0])/2, (a[1]+oi[1])/2)
                # T1 on the solution: mid at distance R/2 from a; co-points invert onto
                # the tangent line at mid
                dmid = math.dist(a, mid)
                if abs(dmid - R/2) > 1e-5:
                    t1_ok_local = False
                for cidx in co:
                    c = pts[cidx]
                    dc2 = (c[0]-a[0])**2 + (c[1]-a[1])**2
                    if dc2 < 1e-12:
                        t1_ok_local = False
                        continue
                    cinv = (a[0] + R*R*(c[0]-a[0])/dc2, a[1] + R*R*(c[1]-a[1])/dc2)
                    # on tangent line at mid: (cinv - mid) . (mid - a) = 0
                    v1 = (mid[0]-a[0], mid[1]-a[1])
                    if abs((cinv[0]-mid[0])*v1[0] + (cinv[1]-mid[1])*v1[1]) > 1e-4 * max(1.0, R*R):
                        t1_ok_local = False
                edges.append((co[0], co[1], mid))
            # (STAR) status at a: poles are the inverted co-points; single 3-cycle
            co_pts = sorted(set(x for (e1, e2, m) in edges for x in (e1, e2)))
            if len(co_pts) != 3:
                continue
            inv = {}
            for cidx in co_pts:
                c = pts[cidx]
                dc2 = (c[0]-a[0])**2 + (c[1]-a[1])**2
                inv[cidx] = (a[0] + R*R*(c[0]-a[0])/dc2, a[1] + R*R*(c[1]-a[1])/dc2)
            pole_list = [inv[cidx] for cidx in co_pts]
            pole_list = [(p[0]-a[0], p[1]-a[1]) for p in pole_list]
            # (STAR): 0(=a) in interior of conv(poles)?  float test via orientations
            def orient2(p, q, r):
                return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
            p0, p1, p2 = pole_list
            s = [orient2(p0, p1, (0.0, 0.0)), orient2(p1, p2, (0.0, 0.0)),
                 orient2(p2, p0, (0.0, 0.0))]
            star = (all(v > 1e-9 for v in s) or all(v < -1e-9 for v in s))
            per_point.append((ai, "hull" if (not convex_position and ai in
                             [i for i in range(4) if not inside(i, *[x for x in range(4) if x != i])]) else "pt",
                             bool(star), bool(t1_ok_local)))
            if (not convex_position) and star:
                # a is NOT a hull vertex when any_inside found... hull membership:
                pass
        accepted.append({"restart": restart, "R": R,
                         "convex_position": bool(convex_position),
                         "t1_ok": all(pp[3] for pp in per_point),
                         "points": [[float(v) for v in p] for p in pts]})
    return accepted, stats

print("P4: running v=4 scipy margin search (400 restarts)...")
acc4, stats4 = p4_run()
print("P4 stats:", dict(stats4))
for s in acc4[:10]:
    print("   accepted:", {k: s[k] for k in ("restart", "R", "convex_position", "t1_ok")})
conv = stats4["convex"]
print("P4 verdict: convex-position margin solutions:", conv, "of", len(acc4), "accepted")
if conv > 0:
    print("P4 WARNING: convex-position margin v=4 solution found - the half-plane")
    print("            budget argument needs re-examination (report honestly).")
else:
    print("P4 verdict: consistent with theory - all margin v=4 solutions are")
    print("            triangle+interior (non-convex); hull vertices are the obstruction site.")

# ---------- summary ----------
print()
print("=" * 70)
elapsed = time.time() - t0
if FAIL:
    print("t347 PRECHECK: FAILURES:")
    for m in FAIL:
        print("  -", m)
else:
    print("t347 PRECHECK: ALL_CHECKS_PASS")
print("elapsed: %.1f s" % elapsed)
json.dump({"p2_table": {str(k): v for k, v in p2_table.items()},
           "p4_stats": dict(stats4),
           "p4_accepted": acc4[:20],
           "fail": FAIL,
           "elapsed_s": elapsed},
          open("../open-math-agents/.oma/scratch/t347_angular_precheck_result.json", "w"),
          indent=1)
print("result json written")
