# t342 precheck: rigidity of the v=6 all-concyclic true root.
# Parameterization: p0=(0,0), p1=(1,0) fixed; free z = (p2..p5 in R^2, logR) -> 9 params.
# Questions:
#  (a) rank of J_design (10 design-triple residuals, 10x9) at the true root ->
#      design-constrained solution set dimension 9 - rank near this point.
#  (b) rank of J_all (20x9): does adding the 10 non-design equations cut further (0 => redundant)?
#  (c) do the 10 non-design residuals vanish to HIGH order along any candidate family
#      direction in ker(J_design)? (sample ker directions, evaluate |r_T| at small steps)
import json, os, itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
hp = json.load(open(os.path.join(HERE, "t340_v6_hp_result.json")))
P = np.array([[float(a), float(b)] for a, b in hp["points"]], dtype=np.float64)
R = float(hp["R"])
DESIGN = [tuple(t) for t in json.load(open(os.path.join(HERE, "t340_design_v6_rep.json")))]
ALL20 = list(itertools.combinations(range(6), 3))
NONDES = [t for t in ALL20 if t not in set(DESIGN)]
idx = {t: i for i, t in enumerate(ALL20)}
assert len(DESIGN) == 10 and len(NONDES) == 10

def resid(p, R, out_all=False):
    out = []
    for (i, j, k) in ALL20:
        A, B, C = p[i], p[j], p[k]
        a2 = ((B-C)**2).sum(); b2 = ((A-C)**2).sum(); c2 = ((A-B)**2).sum()
        Q = 2*(a2*b2+b2*c2+c2*a2) - a2*a2 - b2*b2 - c2*c2
        out.append(a2*b2*c2 - R*R*Q)
    out = np.array(out, dtype=np.float64)
    return (out, out[[idx[t] for t in DESIGN]], out[[idx[t] for t in NONDES]]) if out_all else out

def to_z(P, R):
    z = []
    for q in P[2:]:
        z += [q[0], q[1]]
    z.append(np.log(R))
    return np.array(z, dtype=np.float64)

def to_P(z):
    p = np.zeros((6, 2))
    p[0] = (0.0, 0.0); p[1] = (1.0, 0.0)
    for i in range(4):
        p[2+i] = [z[2*i], z[2*i+1]]
    return p, np.exp(z[8])

z0 = to_z(P, R)
r_all, r_des, r_non = resid(P, R, out_all=True)
scale = max(1.0, np.abs(r_des).max())
print(f"||r_des||inf = {np.abs(r_des).max():.3e}   ||r_non||inf = {np.abs(r_non).max():.3e}  scale={scale:.3e}")

def jac(which, h=1e-7):
    n = 9
    rows = 20 if which == "all" else 10
    J = np.zeros((rows, n))
    for a in range(n):
        z1 = z0.copy(); z2 = z0.copy()
        z1[a] += h; z2[a] -= h
        p1, R1 = to_P(z1); p2, R2 = to_P(z2)
        if which == "all":
            f1 = resid(p1, R1); f2 = resid(p2, R2)
        else:
            f1 = resid(p1, R1, out_all=True)[1]; f2 = resid(p2, R2, out_all=True)[1]
        J[:, a] = (f1 - f2) / (2*h)
    return J / scale  # normalize rows scale

Js = {}
for name in ("design", "all"):
    J = jac(name); Js[name] = J
    s = np.linalg.svd(J, compute_uv=False)
    tol = max(J.shape) * np.finfo(np.float64).eps * s[0] * 1e3
    rank = int((s > tol).sum())
    print(f"J_{name}: shape {J.shape}  rank={rank}  svals: {np.array2string(s, precision=3)}")

# (c) sample ker(J_design) directions: do non-design residuals grow quadratically?
Jd = Js["design"]
U, s, Vt = np.linalg.svd(Jd)
tol = 9 * np.finfo(np.float64).eps * s[0] * 1e3
kerrank = int((s > tol).sum())
if kerrank < 9:
    V = Vt[kerrank:].T  # 9 x (9-kerrank) basis of approximate kernel
    print(f"ker approx dim {9-kerrank}; sampling directions, step t in 1e-3..1e-1:")
    for d_i in range(V.shape[1]):
        d = V[:, d_i] / max(1e-12, np.abs(V[:, d_i]).max())
        for t in (1e-1, 1e-2, 1e-3):
            z = z0 + t*d
            p, Rr = to_P(z)
            _, _, rn = resid(p, Rr, out_all=True)
            print(f"  dir{d_i} t={t:g}: max|r_non|={np.abs(rn).max():.3e}")
else:
    print("J_design full rank: solution ISOLATED (rigid) -> no continuous family; margin question is global, probe decides")
json.dump({"note": "t342 rigidity precheck", "print_above": True}, open(os.path.join(HERE, "t342_jacobian_rank.json"), "w"))
