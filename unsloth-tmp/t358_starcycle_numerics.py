# t358: orbit-4 star-cycle analysis - NUMERICS (El-Mallakh lane, Erdos827...H3)
#
# Four checks backing the two new kernel theorems (star_cycle_parallelogram,
# no_complete_on_parallelogram) and the CORRECTION of the t357 A2 map:
#
# (a) orbit-4 star-cycle is REALIZABLE STANDALONE as a radius fiber:
#     {0,u,v,w} concyclic on circle(c,r2) (|c| = r2), X = {0,u,v,u-w,v-w};
#     F2 = {{0,u,v},{0,v,v-w},{0,u-w,v-w},{0,u,u-w}} all at radius r2
#     (centers chained by point reflections: c, v-c, c-w, u-c).
#     => t357's "kill orbit 4 as a class" residual was WRONG; the kill is the
#     F1 x F2 INTERACTION (parallelogram + complete-type impossibility).
#     Also runs the GP check on X and the no_442-falsification search
#     (any 4-family at a common r1 != r2 among the other 6 triples?).
# (b) mirror-chain algebra: sample star-cycle fibers through the chain
#     c2 = v2 - c1, c3 = v3 - c2, c4 = v4 - c3, v1 := v2 + v4 - v3;
#     verify all 4 star triples share the radius EXACTLY and the closing
#     identity v1 + v3 = v2 + v4 (parallelogram) holds by construction.
# (c) Theorem-2 sanity: random parallelograms - the 4 triple circumradii are
#     all equal ONLY for rectangles (concyclic parallelograms).
#     (Point symmetry already forces R123 = R134, R124 = R234.)
#
import itertools, json, math, random

random.seed(358)

def sub(p, q): return (p[0]-q[0], p[1]-q[1])
def add(p, q): return (p[0]+q[0], p[1]+q[1])
def neg(p): return (-p[0], -p[1])
def dot(p, q): return p[0]*q[0] + p[1]*q[1]
def cross(p, q): return p[0]*q[1] - p[1]*q[0]
def norm2(p): return dot(p, p)

def circumradius(a, b, c):
    # R = abc / 4K; degenerate (collinear) -> None
    A = math.sqrt(norm2(sub(b, c))); B = math.sqrt(norm2(sub(c, a))); C = math.sqrt(norm2(sub(a, b)))
    K2 = cross(sub(b, a), sub(c, a))  # 2*area
    if A == 0 or B == 0 or C == 0: return None
    R = (A*B*C) / (2*abs(K2))  # R = abc/(4K), K = |K2|/2
    return R

def circumcenter(a, b, c):
    # solve |x-a|^2 = |x-b|^2 = |x-c|^2 linear system
    d = 2*(b[0]-a[0]); e = 2*(b[1]-a[1])
    f = norm2(b) - norm2(a)
    g = 2*(c[0]-a[0]); h = 2*(c[1]-a[1])
    k = norm2(c) - norm2(a)
    den = d*h - g*e
    if abs(den) < 1e-12: return None  # collinear
    x = (f*h - k*e)/den; y = (d*k - g*f)/den
    return (x, y)

def is_collinear(a, b, c, eps=1e-9):
    return abs(cross(sub(b, a), sub(c, a))) < eps * max(1.0, math.sqrt(norm2(sub(b,a))*norm2(sub(c,a))))

def concyclic(pts):
    # 4 points concyclic (or degenerate) via the 4x4 determinant; robust: fit circle
    # through first 3 non-collinear, check 4th; if all collinear -> degenerate 'concyclic'
    n = len(pts)
    if n < 4: return None
    for tri in itertools.combinations(pts, 3):
        if is_collinear(*tri, eps=1e-9): continue
        o = circumcenter(*tri)
        if o is None: continue
        r = math.sqrt(norm2(sub(tri[0], o)))
        return all(abs(math.sqrt(norm2(sub(p, o))) - r) < 1e-7 for p in pts), o, r
    return True, None, None  # all collinear

def gp_ok(pts):
    # no 3 collinear, no 4 concyclic; returns (ok, reasons)
    reasons = []
    for tri in itertools.combinations(pts, 3):
        if is_collinear(*tri, eps=1e-9): reasons.append(("collinear", tri))
    for quad in itertools.combinations(pts, 4):
        res = concyclic(list(quad))
        if res is not True and res[0] is True:
            reasons.append(("concyclic", quad))
    return (len(reasons) == 0), reasons

# ---------------- (a) orbit-4 standalone realization ----------------
results_a = {"trials": 0, "gp_ok": 0, "fiber_ok": 0, "gp_examples": [], "falsification_hits": []}
for trial in range(2000):
    r2 = random.uniform(0.5, 3.0)
    ang_c = random.uniform(0, 2*math.pi)
    c = (r2*math.cos(ang_c), r2*math.sin(ang_c))  # |c| = r2 -> circle(c,r2) passes through 0
    # u, v, w on circle(c, r2), generic angles
    phis = sorted(random.sample([random.uniform(0, 2*math.pi) for _ in range(3)], 3))
    pts_c = [add(c, (r2*math.cos(p), r2*math.sin(p))) for p in phis]
    u, v, w = pts_c
    X = [(0.0, 0.0), u, v, sub(u, w), sub(v, w)]
    if len({(round(p[0],9), round(p[1],9)) for p in X}) < 5: continue  # accidental coincidence
    F2 = [{(0.0,0.0), u, v},
          {(0.0,0.0), v, sub(v, w)},
          {(0.0,0.0), sub(u, w), sub(v, w)},
          {(0.0,0.0), u, sub(u, w)}]
    results_a["trials"] += 1
    # fiber check: all 4 triples share circumradius r2 (centers free)
    radii = [circumradius(*list(t)) for t in F2]
    fiber_ok = all(r is not None and abs(r - r2) < 1e-7 for r in radii)
    if fiber_ok: results_a["fiber_ok"] += 1
    # GP check on X
    ok, reasons = gp_ok(X)
    if ok:
        results_a["gp_ok"] += 1
        if len(results_a["gp_examples"]) < 3:
            results_a["gp_examples"].append({"r2": r2, "c": c, "u": u, "v": v, "w": w,
                "X": X, "F2_radii": radii})
        # no_442 falsification search: remaining 6 triples, any 4-family at common r1?
        F2sets = [frozenset(t) for t in F2]
        rest = [t for t in itertools.combinations(X, 3) if frozenset(t) not in F2sets]
        rr = {tuple(sorted(t)): circumradius(*t) for t in rest}
        for quad in itertools.combinations(rest, 4):
            vals = [rr.get(tuple(sorted(t))) for t in quad]
            if any(x is None for x in vals): continue
            if max(vals) - min(vals) < 1e-7 and abs(vals[0] - r2) > 1e-7:
                results_a["falsification_hits"].append({"X": X, "quad": [list(t) for t in quad], "r1": vals[0], "r2": r2})
        # Theorem-2 control: any COMPLETE-type 4-subset of X (all 4 triple radii equal)?
        for S4 in itertools.combinations(X, 4):
            tr = [circumradius(*list(t)) for t in itertools.combinations(S4, 3)]
            if any(x is None for x in tr): continue
            if max(tr) - min(tr) < 1e-7:
                results_a.setdefault("complete_type_hits", []).append({"S4": S4, "radii": tr})

# ---------------- (b) mirror-chain sampling ----------------
# c1 random, r random, v1/v2 on circle(c1,r); v3 on circle(c2,r) with c2 = v2-c1;
# v4 on circle(c3,r) with c3 = v3-c2; v1 forced = v2+v4-v3 (closing identity).
results_b = {"trials": 0, "chain_ok": 0, "parallelogram_ok": 0, "gp_ok": 0, "gp_examples": []}
for trial in range(2000):
    r = random.uniform(0.5, 3.0)
    c1 = (r*math.cos(random.uniform(0,2*math.pi)), r*math.sin(random.uniform(0,2*math.pi)))  # |c1| = r? NO - c1 arbitrary; circle(c1,r) need not pass through 0!
    # T1 = {0,v1,v2} center c1 requires |c1-0| = r -> need |c1| = r. Redo: c1 on circle(0,r).
    ang = random.uniform(0, 2*math.pi)
    c1 = (r*math.cos(ang), r*math.sin(ang))
    def on_circle(o, rad):
        a = random.uniform(0, 2*math.pi)
        return add(o, (rad*math.cos(a), rad*math.sin(a)))
    v1 = on_circle(c1, r); v2 = on_circle(c1, r)
    c2 = sub(v2, c1)
    v3 = on_circle(c2, r)
    c3 = sub(v3, c2)
    v4 = on_circle(c3, r)
    c4 = sub(v4, c3)
    v1b = sub(add(v2, v4), v3)  # closing-forced v1 = v2 + v4 - v3
    results_b["trials"] += 1
    # verify: v1b must equal a point of circle(c1,r) AND circle(c4,r) (closing consistency)
    d1 = abs(math.sqrt(norm2(sub(v1b, c1))) - r)
    d4 = abs(math.sqrt(norm2(sub(v1b, c4))) - r)
    # all 4 star triples at radius r: {0,v1b,v2} c1; {0,v2,v3} c2; {0,v3,v4} c3; {0,v4,v1b} c4
    checks = [norm2(sub(c1,(0,0))), norm2(sub(c1,v2)), norm2(sub(c2,(0,0))), norm2(sub(c2,v3)),
              norm2(sub(c3,(0,0))), norm2(sub(c3,v4)), norm2(sub(c4,(0,0))), norm2(sub(c4,v1b))]
    chain_ok = all(abs(math.sqrt(x) - r) < 1e-7 for x in checks)
    par_ok = abs((v1b[0]+v3[0]) - (v2[0]+v4[0])) < 1e-9 and abs((v1b[1]+v3[1]) - (v2[1]+v4[1])) < 1e-9
    if chain_ok and d1 < 1e-7 and d4 < 1e-7: results_b["chain_ok"] += 1
    if par_ok: results_b["parallelogram_ok"] += 1
    X = [(0.0,0.0), v1b, v2, v3, v4]
    ok, reasons = gp_ok(X)
    if ok:
        results_b["gp_ok"] += 1
        if len(results_b["gp_examples"]) < 2:
            results_b["gp_examples"].append({"r": r, "c1": c1, "X": X})

# ---------------- (c) parallelogram scan: equal radii <=> rectangle ----------------
results_c = {"trials": 0, "all_equal": 0, "all_equal_nonrect": 0, "nonrect_examples": []}
for trial in range(3000):
    A = (random.uniform(-2,2), random.uniform(-2,2))
    q = (random.uniform(-2,2), random.uniform(-2,2))
    s = (random.uniform(-2,2), random.uniform(-2,2))  # B - A vector
    if abs(cross(q, s)) < 1e-6: continue  # degenerate
    v1 = A; v2 = add(A, q); v3 = add(A, s); v4 = add(add(A, q), s)
    # parallelogram order: v1, v2, v4, v3 (sides q and s); diagonal condition v1+v4 = v2+v3
    results_c["trials"] += 1
    radii = [circumradius(*list(t)) for t in [(v1,v2,v3),(v1,v2,v4),(v1,v3,v4),(v2,v3,v4)]]
    if any(x is None for x in radii): continue
    all_eq = max(radii) - min(radii) < 1e-7
    rectangle = abs(dot(q, s)) < 1e-9
    if all_eq:
        results_c["all_equal"] += 1
        if not rectangle:
            results_c["all_equal_nonrect"] += 1
            if len(results_c["nonrect_examples"]) < 3:
                results_c["nonrect_examples"].append({"v1":v1,"v2":v2,"v3":v3,"v4":v4,"radii":radii})

# ---------------- (c+) rectangle positive control ----------------
results_c["rect_control"] = []
for (w_, h_) in [((1.0, 0.0), (0.0, 2.0)), ((3.0, 1.0), (-1.0, 3.0))]:
    v1 = (0.0, 0.0); v2 = w_; v4 = h_; v3 = add(w_, h_)
    radii = [circumradius(*list(t)) for t in [(v1,v2,v3),(v1,v2,v4),(v1,v3,v4),(v2,v3,v4)]]
    res = concyclic([v1,v2,v3,v4])
    results_c["rect_control"].append({"radii": radii, "all_equal": max(radii)-min(radii) < 1e-9,
                                      "concyclic": res[0] if res is not True else None})

out = {"a_orbit4_standalone": results_a, "b_mirror_chain": results_b, "c_parallelogram_scan": results_c}
with open("t358_starcycle_result.json", "w") as f:
    json.dump(out, f, indent=1, default=str)
print(json.dumps({k: {kk: vv for kk, vv in v.items() if not kk.endswith("examples") and kk != "falsification_hits"}
                  for k, v in out.items()}, indent=1, default=str))
print("falsification_hits:", len(results_a["falsification_hits"]))
print("all_equal_nonrect (Theorem-2 violations):", results_c["all_equal_nonrect"])
