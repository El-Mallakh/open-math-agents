# t340: HIGH-PRECISION verification of the v=6 scipy hit (queue item 1 follow-up).
# scipy found max|residual| ~ 2.8e-17 for the UNIQUE 2-(6,3,2) design (10 triples,
# all must share circumradius R). Question: true root or float artifact?
# Method: mpmath 80-digit Gauss-Newton polish of the SAME polynomial system
#   r_T = a2*b2*c2 - R^2 * Q_T,  Q_T = 2(a2b2+b2c2+c2a2) - a4-b4-c4
# If residual -> < 1e-50 : genuine root (system consistent).
# Then verify (all at 80 digits):
#  (a) all 10 design triples have equal circumradius (residuals ~ 0, Q_T > 0)
#  (b) general position: no 3 of the 6 points collinear (20 determinants != 0)
#  (c) margin: every radius-R circle through a design triple contains EXACTLY
#      3 of the 6 points (the other 10 triples have circumradius != R)
import json, os
import mpmath as mp
mp.mp.dps = 80

HERE = os.path.dirname(os.path.abspath(__file__))
res = json.load(open(os.path.join(HERE, "t340_v6_result.json")))
DESIGN = [tuple(t) for t in res["design"]]
z0 = res["points"]

def unpack(z):
    # z = 9-vector: 8 coords + log R ; gauge p0=(0,0), p1=(1,0)
    p = [mp.mpf(0), mp.mpf(0), mp.mpf(1), mp.mpf(0)] + [mp.mpf(z[i]) for i in range(8)]
    R = mp.e ** mp.mpf(z[8])
    return [(p[2*i], p[2*i+1]) for i in range(6)], R

def Q(a, b, c):
    a2 = (b[0]-c[0])**2 + (b[1]-c[1])**2
    b2 = (a[0]-c[0])**2 + (a[1]-c[1])**2
    c2 = (a[0]-b[0])**2 + (a[1]-b[1])**2
    return a2, b2, c2, 2*(a2*b2+b2*c2+c2*a2) - a2*a2 - b2*b2 - c2*c2

def F(z):
    p, R = unpack(z)
    out = []
    for (i, j, k) in DESIGN:
        a2, b2, c2, q = Q(p[i], p[j], p[k])
        out.append(a2*b2*c2 - R*R*q)
    return out

# Gauss-Newton in log-coordinates (x8 free: coords 2..5 + logR), numeric Jacobian
flat = [x for pt in res["points"] for x in pt]  # 12 values; gauge p0=(0,0), p1=(1,0)
assert flat[0] == 0.0 and flat[1] == 0.0 and flat[2] == 1.0 and flat[3] == 0.0
z = [mp.mpf(flat[4 + i]) for i in range(8)] + [mp.mpf(mp.log(res["R"]))]
# note: unpack uses z[8] as logR and coords from z[0..7] - keep consistent
free = list(range(9))
h = mp.mpf("1e-30")
for it in range(60):
    F0 = F(z)
    n = len(F0)
    m = len(z)
    # numeric Jacobian (column j)
    J = [[mp.mpf(0)]*m for _ in range(n)]
    for j in range(m):
        zp = list(z); zp[j] += h
        zm = list(z); zm[j] -= h
        Fp = F(zp); Fm = F(zm)
        for i in range(n):
            J[i][j] = (Fp[i] - Fm[i]) / (2*h)
    # normal equations J^T J d = -J^T F  (Gaussian elimination, 9x9)
    A = [[sum(J[k][i]*J[k][j] for k in range(n)) for j in range(m)] + [-sum(J[k][i]*F0[k] for k in range(n))] for i in range(m)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        if A[col][col] == 0: break
        for r in range(m):
            if r != col and A[r][col] != 0:
                f = A[r][col]/A[col][col]
                for cc in range(col, m+1):
                    A[r][cc] -= f*A[col][cc]
    d = [A[i][m]/A[i][i] if A[i][i] != 0 else mp.mpf(0) for i in range(m)]
    step = max(abs(x) for x in d)
    z = [z[i] + d[i] for i in range(m)]
    if it % 10 == 0 or step < mp.mpf("1e-60"):
        print(f"iter {it}: max|F| = {max(abs(x) for x in F(z)):.3e}  step = {step:.3e}")
    if step < mp.mpf("1e-60"):
        break

p, R = unpack(z)
Fz = F(z)
maxres = max(abs(x) for x in Fz)
print(f"\nPOLISHED: max|residual| = {maxres:.3e}   R = {mp.nstr(R, 25)}")
print(f"TRUE ROOT: {maxres < mp.mpf('1e-40')}")

# (b) general position: all C(6,3)=20 determinants nonzero (no 3 collinear)
import itertools
dets = []
for (i, j, k) in itertools.combinations(range(6), 3):
    (x1,y1),(x2,y2),(x3,y3) = p[i],p[j],p[k]
    dets.append(abs((x2-x1)*(y3-y1)-(x3-x1)*(y2-y1)))
print(f"min |3-pt determinant| over all 20 triples = {mp.nstr(min(dets), 6)} (must be > 0)")

# (a) equal circumradius of design triples, Q_T > 0
Rs = []
for (i, j, k) in DESIGN:
    a2, b2, c2, q = Q(p[i], p[j], p[k])
    assert q > 0, "degenerate triple!"
    Rs.append(mp.sqrt(a2*b2*c2/q))
print(f"design circumradii: min={mp.nstr(min(Rs),20)} max={mp.nstr(max(Rs),20)} spread={mp.nstr(max(Rs)-min(Rs),3)}")

# (c) margin: non-design triples must NOT have circumradius R
count_extra = 0
for (i, j, k) in itertools.combinations(range(6), 3):
    if (i,j,k) in DESIGN or (k,j,i) in DESIGN or (j,k,i) in DESIGN or (i,k,j) in DESIGN or (j,i,k) in DESIGN or (k,i,j) in DESIGN:
        continue
    a2, b2, c2, q = Q(p[i], p[j], p[k])
    if q <= 0:
        print("  non-design triple degenerate!"); continue
    Rt = mp.sqrt(a2*b2*c2/q)
    if abs(Rt - R) < mp.mpf("1e-30"):
        count_extra += 1
        print(f"  EXTRA concyclic triple {i,j,k}: R_T = {mp.nstr(Rt,20)} vs R = {mp.nstr(R,20)}")
print(f"extra radius-R concyclic triples beyond the 10 design blocks: {count_extra}")

json.dump({"points": [[mp.nstr(x, 50) for x in pt] for pt in p], "R": mp.nstr(R, 50),
           "max_residual_hp": mp.nstr(maxres, 6), "true_root": bool(maxres < mp.mpf("1e-40")),
           "min_determinant": mp.nstr(min(dets), 10), "extra_concyclic": count_extra},
          open(os.path.join(HERE, "t340_v6_hp_result.json"), "w"))
print("saved t340_v6_hp_result.json")
