# t340b: MARGIN-enforced strong probe (the meaningful question).
# t340a established: equal-circumradius WITHOUT margin is trivial (concyclic set),
# so any obstruction must use "each radius-R circle contains EXACTLY 3 points".
# Margin-free solutions found by the optimizer are ALL concyclic (all 20 triples
# equiradial) -> margin fails for them. This probe searches for NON-concyclic
# margin solutions: design residuals = 0 AND for the 10 non-design triples T:
#   Q_T <= 0 (degenerate/collinear - fine) OR |r_T| bounded away from 0.
# Method: barrier rows b_T = relu(DELTA - |r_T|/scale) appended to least_squares.
import json, os, itertools
import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
DESIGN = [tuple(t) for t in json.load(open(os.path.join(HERE, "t340_design_v6_rep.json")))]
ALL20 = list(itertools.combinations(range(6), 3))
NONDES = [t for t in ALL20 if t not in set(DESIGN)]
assert len(DESIGN) == 10 and len(NONDES) == 10

DELTA = 1e-3  # barrier: push |r_T|/scale above DELTA for non-design triples

def raw_res(p, R):
    out = []
    for (i, j, k) in ALL20:
        A, B, C = p[i], p[j], p[k]
        a2 = ((B-C)**2).sum(); b2 = ((A-C)**2).sum(); c2 = ((A-B)**2).sum()
        Q = 2*(a2*b2+b2*c2+c2*a2) - a2*a2 - b2*b2 - c2*c2
        out.append(a2*b2*c2 - R*R*Q)
    return np.array(out)

def residuals(z):
    p = np.array([[0.0,0.0],[1.0,0.0],
                  [z[0],z[1]],[z[2],z[3]],[z[4],z[5]],[z[6],z[7]]])
    R = np.exp(z[8])
    r = raw_res(p, R)
    scale = max(1.0, np.abs(r[:10]).max())
    rows = list(r[:10])
    for t in NONDES:
        i, j, k = t
        rT = r[ALL20.index(t)]
        rows.append(max(0.0, DELTA - abs(rT)/scale))
    return np.array(rows)

def margin_ok(p, R, tol=1e-9):
    r = raw_res(p, R)
    scale = max(1.0, np.abs(r[:10]).max())
    for t in NONDES:
        rT = r[ALL20.index(t)]
        if abs(rT)/scale <= tol:
            return False, t
    return True, None

rng = np.random.default_rng(3401)
best = None
nmarg = 0
N = 3000
for it in range(N):
    z0 = np.concatenate([rng.uniform(-2,2,8), [rng.uniform(np.log(0.4), np.log(3))]])
    try:
        sol = least_squares(residuals, z0, method="trf", xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
    except Exception:
        continue
    r = residuals(sol.x)
    mx = np.abs(r[:10]).max()
    z = sol.x
    p = np.array([[0.0,0.0],[1.0,0.0],[z[0],z[1]],[z[2],z[3]],[z[4],z[5]],[z[6],z[7]]])
    R = float(np.exp(z[8]))
    ok, _ = margin_ok(p, R)
    score = (0 if ok else 1, mx)
    if best is None or score < best[0]:
        best = (score, z.copy(), ok)
    if ok and mx < 1e-10:
        nmarg += 1

score, z, ok = best
p = np.array([[0.0,0.0],[1.0,0.0],[z[0],z[1]],[z[2],z[3]],[z[4],z[5]],[z[6],z[7]]])
R = float(np.exp(z[8]))
print(f"v=6 UNIQUE design, margin-enforced probe: {N} scipy restarts, barrier DELTA={DELTA}")
print(f"best: margin_ok={ok}  max|design residual|={score[1]:.3e}  R={R:.6f}")
print(f"restarts with margin_ok AND residual<1e-10: {nmarg}")
print("VERDICT:", "MARGIN REALIZED!" if (ok and score[1] < 1e-10) else "NOT MARGIN-REALIZED (strong evidence)")
json.dump({"margin_ok": bool(ok), "max_res": float(score[1]), "R": R,
           "points": p.tolist(), "restarts": N, "hits": nmarg},
          open(os.path.join(HERE, "t340_v6_margin_result.json"), "w"))
