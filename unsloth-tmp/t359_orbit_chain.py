# t359: spread-class analysis - Part A (exact S5 orbit enumeration) + Part C
# (exact center-chain linear analysis per orbit representative).
#
# Setup: 5-point set X, 4-family F of 3-subsets all at a common circumradius.
# Under GP (no 4 concyclic), any two members Ti, Tj sharing a PAIR {a,b}
# have centers obeying the t357 dichotomy; equal centers would put Ti u Tj
# (4 points) on one circle -> excluded -> REFLECTION c_j = a + b - c_i forced.
# Part C solves the resulting linear system EXACTLY (Fractions) for every
# orbit representative and classifies:
#   KILL-coincide : some p_a - p_b forced 0 (contradicts card-5 distinctness)
#   KILL-concyclic: some c_i - c_j forced 0 (Ti u Tj concyclic, GP violation)
#   RELATION      : nontrivial forced point relation (Theorem-1/2 machinery)
#   THALES        : some 2*c_i - p_a - p_b forced 0 (center = midpoint)
#   FREE          : consistent system -> realizability is numeric (Part B)
import itertools, json
from fractions import Fraction
from collections import Counter

UNIV = list(itertools.combinations(range(5), 3))
FAMS = list(itertools.combinations(UNIV, 4))
PERMS = list(itertools.permutations(range(5)))

def canon(fam):
    best = None
    for p in PERMS:
        img = tuple(sorted(tuple(sorted(p[x] for x in t)) for t in fam))
        if best is None or img < best:
            best = img
    return best

orbits = {}
for fam in FAMS:
    orbits.setdefault(canon(fam), []).append(fam)
orb_list = sorted(orbits.items(), key=lambda kv: (-len(kv[1]), kv[0]))
print("orbit sizes:", [len(v) for k, v in orb_list])
assert sum(len(v) for _, v in orb_list) == 210

def invariants(fam):
    pairc = Counter(); ptdeg = Counter(); pts = set()
    for t in fam:
        for x in t: ptdeg[x] += 1; pts.add(x)
        for pr in itertools.combinations(sorted(t), 2): pairc[pr] += 1
    return dict(maxpair=max(pairc.values()), span=len(pts),
                pairstar=any(m >= 3 for m in pairc.values()),
                pstar4=any(d == 4 for d in ptdeg.values()),
                degrees=sorted(ptdeg.values(), reverse=True))

def classify(inv):
    if inv["pairstar"]: return "pairstar"
    if inv["span"] == 4: return "complete"
    if inv["pstar4"]: return "orbit4"       # point-star + 4-cycle (t358)
    return "spread"

# ---------- exact linear algebra ----------
def nullspace(rows, nvars):
    M = [list(r) for r in rows]
    pivots = []; r = 0
    for c in range(nvars):
        pr = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if pr is None: continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append(c); r += 1
    free = [c for c in range(nvars) if c not in pivots]
    basis = []
    for fc in free:
        v = [Fraction(0)] * nvars; v[fc] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -M[i][fc]
        basis.append(v)
    return basis  # rowspace(membership) == orthogonal complement of this

def forced(basis, f):
    return all(sum(fi * vi for fi, vi in zip(f, v)) == 0 for v in basis)

# variable layout: 0..7 = centers c0..c3 (x,y), 8..17 = points p0..p4 (x,y)
def cx(i): return 2 * i
def cy(i): return 2 * i + 1
def px(a): return 8 + 2 * a
def py(a): return 9 + 2 * a
NVARS = 18

def chain_analysis(fam):
    # edges: pairs (i,j) with |Ti n Tj| == 2 (shared pair), equation c_i + c_j = p_a + p_b
    rows = []
    edges = []
    for i, j in itertools.combinations(range(4), 2):
        inter = sorted(set(fam[i]) & set(fam[j]))
        if len(inter) == 2:
            a, b = inter
            edges.append((i, j, a, b))
            # x-component row: c_i.x + c_j.x - p_a.x - p_b.x = 0
            row = [Fraction(0)] * NVARS
            row[cx(i)] = 1; row[cx(j)] = 1
            row[px(a)] = -1; row[px(b)] = -1
            rows.append(row)
            # y-component row
            row = [Fraction(0)] * NVARS
            row[cy(i)] = 1; row[cy(j)] = 1
            row[py(a)] = -1; row[py(b)] = -1
            rows.append(row)
    basis = nullspace(rows, NVARS)
    res = {"dim_V": len(basis), "edges": edges, "kills": [], "relations": [], "thales": []}
    # forced center coincidences (x AND y both forced -> centers equal)
    for i, j in itertools.combinations(range(4), 2):
        fx = [Fraction(0)] * NVARS; fx[cx(i)] = 1; fx[cx(j)] = -1
        fy = [Fraction(0)] * NVARS; fy[cy(i)] = 1; fy[cy(j)] = -1
        if forced(basis, fx) and forced(basis, fy):
            res["kills"].append(("center-coincide", i, j))
    # forced point coincidences (x AND y)
    for a, b in itertools.combinations(range(5), 2):
        fx = [Fraction(0)] * NVARS; fx[px(a)] = 1; fx[px(b)] = -1
        fy = [Fraction(0)] * NVARS; fy[py(a)] = 1; fy[py(b)] = -1
        if forced(basis, fx) and forced(basis, fy):
            res["kills"].append(("point-coincide", a, b))
    # Thales: 2*c_i = p_a + p_b forced (a != b), both components
    for i in range(4):
        for a, b in itertools.combinations(range(5), 2):
            fx = [Fraction(0)] * NVARS
            fx[cx(i)] = 2; fx[px(a)] = -1; fx[px(b)] = -1
            fy = [Fraction(0)] * NVARS
            fy[cy(i)] = 2; fy[py(a)] = -1; fy[py(b)] = -1
            if forced(basis, fx) and forced(basis, fy):
                res["thales"].append((i, a, b))
    # forced point-only relations: project basis to point coords, relations = left-nullspace
    point_rows = [[v[8 + k] for k in range(10)] for v in basis]
    if point_rows:
        rel = nullspace(point_rows, 10)  # functionals alpha on point-space (x0,y0,...,y4)
        # convert to (point, coord) pairs, merge x/y of same pattern
        rels = []
        for alpha in rel:
            terms = []
            for a in range(5):
                if alpha[2 * a] != 0 or alpha[2 * a + 1] != 0:
                    terms.append((a, alpha[2 * a], alpha[2 * a + 1]))
            if terms: rels.append(terms)
        res["relations"] = rels
    # rank of the point projection (exact)
    rank = 0
    if point_rows:
        Mr = [list(r) for r in point_rows]; rr = 0
        for c in range(10):
            pr = next((k for k in range(rr, len(Mr)) if Mr[k][c] != 0), None)
            if pr is None: continue
            Mr[rr], Mr[pr] = Mr[pr], Mr[rr]
            pv = Mr[rr][c]
            Mr[rr] = [x / pv for x in Mr[rr]]
            for k in range(len(Mr)):
                if k != rr and Mr[k][c] != 0:
                    fq = Mr[k][c]
                    Mr[k] = [x - fq * y for x, y in zip(Mr[k], Mr[rr])]
            rr += 1
        rank = rr
    res["dim_piV"] = rank
    return res

out = {"orbits": []}
for rep, members in orb_list:
    inv = invariants(rep)
    cls = classify(inv)
    ca = chain_analysis(rep)
    entry = {"rep": [list(t) for t in rep], "size": len(members),
             "class": cls, "inv": inv, "chain": ca}
    out["orbits"].append(entry)
    print("=" * 70)
    print(f"orbit size {len(members)}  class={cls}  rep={rep}")
    print(f"  invariants: {inv}")
    print(f"  chain edges (i,j,shared pair): {ca['edges']}")
    print(f"  dim V = {ca['dim_V']}, dim pi(V) = {ca['dim_piV']}")
    print(f"  kills: {ca['kills']}")
    print(f"  thales: {ca['thales']}")
    print(f"  point relations: {ca['relations']}")

with open("t359_chain_result.json", "w") as fh:
    json.dump(out, fh, indent=1, default=str)
print("WROTE t359_chain_result.json")
