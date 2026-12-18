# t350_fr_lemma_precheck.py - PetrouilFan triple-family lemma port pre-check
# (board note 2807948, 2026-12-18T05:14Z). Claims under test, for a 5-set G in
# general position (no 3 collinear, no 4 concyclic):
#   (A) BAD G (some two triples share a circumradius): every two members of
#       every RADIUS class F_r share >= 2 vertices.
#   (B) every radius class of any 5-set has <= 3 triangles; size-3 classes span
#       exactly 4 points.
#   (C) BAD 5-set => >= 4 distinct circumradii among its 10 triangles (pigeonhole
#       from (B)).
# Per-CIRCLE refinement (same center AND radius) should be unconditionally true
# under GP: sharing <= 1 vertex would force >= 4 concyclic points.
# Adversarial constructions: (i) reflection-congruent triangles sharing 1 vertex
# (equal radii, DIFFERENT circles - the suspected refuter of (A) as stated);
# (ii) mofeed28's shared-edge example (0,0),(1,0),(2,2),(0,-3) + random 5th pt;
# (iii) structured 4-point-radius searches (size-4 classes).
import json, math, itertools, random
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

def gp_check(pts, tol=1e-9):
    # no 3 collinear
    for a, b, c in itertools.combinations(range(5), 3):
        cross = ((pts[b][0]-pts[a][0])*(pts[c][1]-pts[a][1])
                 - (pts[b][1]-pts[a][1])*(pts[c][0]-pts[a][0]))
        if abs(cross) < tol:
            return False
    # no 4 concyclic: for each 4-subset, 3 triple-circumcenters must agree
    for S in itertools.combinations(range(5), 4):
        cs = []
        for T in itertools.combinations(S, 3):
            o, _ = circum(*[pts[i] for i in T])
            if o is None:
                return False
            cs.append(o)
        for k in range(1, 3):
            if math.dist(cs[0], cs[k]) > 1e-6:
                break
        else:
            return False
    return True

def radius_classes(pts):
    """return list of classes: (radius, [(triple, center), ...]) grouped by
    circumradius within 1e-7 relative; plus same-circle grouping."""
    data = []
    for T in TRIPLES:
        o, Ri = circum(*[pts[i] for i in T])
        data.append((T, o, Ri))
    classes = []
    for T, o, Ri in data:
        for cl in classes:
            if abs(cl[0] - Ri) <= 1e-7 * max(1.0, abs(Ri)):
                cl[1].append((T, o))
                break
        else:
            classes.append((Ri, [(T, o)]))
    return data, classes

def circle_classes(pts):
    """group triples by (center, radius) - same-circle classes."""
    groups = []
    for T in TRIPLES:
        o, Ri = circum(*[pts[i] for i in T])
        placed = False
        for g in groups:
            if math.dist(g[0][1], o) <= 1e-7 and abs(g[0][2] - Ri) <= 1e-7 * max(1.0, abs(Ri)):
                g.append((T, o, Ri))
                placed = True
                break
        if not placed:
            groups.append([(T, o, Ri)])
    return [g for g in groups if len(g) >= 2]

rng = random.Random(350)
nptest = np.random.default_rng(350)

stats = {'n_tested': 0, 'n_gp': 0,
         'max_radius_class': 0, 'radius_class_hist': {},
         'n_bad': 0, 'bad_A_violations': [],   # (A): collision sharing <=1 vertex
         'n_distinct_hist': {}, 'C_violations': 0,
         'percircle_max': 0, 'percircle_A_violations': 0,
         'size3_span_hist': {}}

def analyze(pts, tag, adversarial=False):
    stats['n_tested'] += 1
    if not gp_check(pts):
        return
    stats['n_gp'] += 1
    data, classes = radius_classes(pts)
    for Ri, members in classes:
        k = len(members)
        stats['radius_class_hist'][k] = stats['radius_class_hist'].get(k, 0) + 1
        if k > stats['max_radius_class']:
            stats['max_radius_class'] = k
        if k >= 2:
            stats['n_bad'] += 1
            span = sorted(set(itertools.chain.from_iterable(T for T, _ in members)))
            if k == 3:
                stats['size3_span_hist'][len(span)] = stats['size3_span_hist'].get(len(span), 0) + 1
            for (T1, _), (T2, _) in itertools.combinations(members, 2):
                inter = len(set(T1) & set(T2))
                if inter <= 1:
                    rec = {'tag': tag, 'radii': Ri, 'inter': inter,
                           'T1': T1, 'T2': T2, 'pts': [[round(c, 6) for c in p] for p in pts]}
                    if len(stats['bad_A_violations']) < 12:
                        stats['bad_A_violations'].append(rec)
    nd = len(classes)
    stats['n_distinct_hist'][nd] = stats['n_distinct_hist'].get(nd, 0) + 1
    if nd < 4:
        stats['C_violations'] += 1
    cc = circle_classes(pts)
    for g in cc:
        if len(g) > stats['percircle_max']:
            stats['percircle_max'] = len(g)
        for (T1, o1, _), (T2, o2, _) in itertools.combinations(g, 2):
            if len(set(T1) & set(T2)) <= 1:
                stats['percircle_A_violations'] += 1

# ---- random GP 5-sets
N = 60000
for it in range(N):
    pts = [(float(nptest.uniform(0, 1)), float(nptest.uniform(0, 1))) for _ in range(5)]
    analyze(pts, 'random')

# ---- adversarial (i): reflection-congruent pairs sharing 1 vertex
n_refl_gp = 0; n_refl_coll = 0
for it in range(4000):
    A = (0.0, 0.0)
    B = (nptest.uniform(0.3, 2.0), nptest.uniform(-1.5, 1.5))
    C = (nptest.uniform(0.3, 2.0), nptest.uniform(-1.5, 1.5))
    th = nptest.uniform(0, math.pi)
    ca, sa = math.cos(2*th), math.sin(2*th)
    def refl(P):
        x, y = P[0], P[1]
        return (ca*x + sa*y, sa*x - ca*y)
    pts = [A, tuple(B), tuple(C), refl(B), refl(C)]
    if not gp_check(pts):
        continue
    n_refl_gp += 1
    data, classes = radius_classes(pts)
    for Ri, members in classes:
        if len(members) >= 2:
            n_refl_coll += 1
            break
    analyze(pts, 'reflection')
stats['reflection_gp'] = n_refl_gp
stats['reflection_with_collision'] = n_refl_coll

# ---- adversarial (ii): mofeed28 shared-edge example + random 5th point
base = [(0, 0), (1, 0), (2, 2), (0, -3)]
n_se_gp = 0; n_se_coll = 0
for it in range(4000):
    E = (nptest.uniform(-4, 4), nptest.uniform(-4, 4))
    pts = [tuple(map(float, p)) for p in base] + [tuple(map(float, E))]
    if not gp_check(pts):
        continue
    n_se_gp += 1
    data, classes = radius_classes(pts)
    for Ri, members in classes:
        if len(members) >= 2:
            n_se_coll += 1
            break
    analyze(pts, 'shared_edge')
stats['shared_edge_gp'] = n_se_gp
stats['shared_edge_with_collision'] = n_se_coll

# ---- adversarial (iii): 3 triples equal radius spanning 5 points (pairwise
# shared-1 allowed): search small integer lattices for equal-circumradius triples
found5 = []
coords = [i/2 for i in range(-8, 9)]
seen_pts = set()
tri_r = {}
for T in itertools.combinations(range(17), 3):  # placeholder small search below
    pass
# targeted: grid points, compute circumradii of triples, group near-equal,
# check union size 5 with pairwise intersections <= 1
from collections import defaultdict
grid = [(x, y) for x in coords[::4] for y in coords[::4]]  # coarse grid
rad_map = defaultdict(list)
for T in itertools.combinations(range(len(grid)), 3):
    o, Ri = circum(*[grid[i] for i in T])
    if Ri is not None:
        rad_map[round(Ri, 6)].append(T)
hits = 0
ex = []
for Ri, Ts in rad_map.items():
    if len(Ts) < 3:
        continue
    for T1, T2, T3 in itertools.combinations(Ts, 3):
        u = set(T1) | set(T2) | set(T3)
        if len(u) == 5 and all(len(set(a) & set(b)) <= 1
                               for a, b in [(T1, T2), (T1, T3), (T2, T3)]):
            up = [grid[i] for i in sorted(u)]
            if not gp_check(up):
                continue
            hits += 1
            if len(ex) < 5:
                ex.append({'radius': Ri, 'triples': [list(t) for t in (T1, T2, T3)],
                           'pts': [list(grid[i]) for i in sorted(u)]})
stats['grid_triple_union5_hits'] = hits
stats['grid_triple_union5_examples'] = ex

out = stats
print(json.dumps({k: v for k, v in out.items()
                  if k not in ('bad_A_violations', 'grid_triple_union5_examples')}, indent=1))
json.dump(out, open('t350_fr_lemma_precheck_result.json', 'w'), indent=1)
print('violations sample:', json.dumps(out['bad_A_violations'][:3], indent=1))
