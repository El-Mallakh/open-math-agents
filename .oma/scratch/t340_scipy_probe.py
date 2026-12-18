# t340: STRONG realizability probe (queue item 1, turn 340)
# Claim tested: does there exist 6 points (general position) + R > 0 such that
# every triple of the UNIQUE 2-(6,3,2) design has circumradius exactly R?
# Method: scipy.optimize.least_squares on POLYNOMIAL residuals
#   r_T = a^2 b^2 c^2 - R^2 * Q_T,  Q_T = 2(a^2b^2+b^2c^2+c^2a^2) - a^4-b^4-c^4  (=16*Area^2)
# r_T = 0  <=>  R_T^2 = R^2 when Q_T > 0 (nondegenerate). No sqrt guards needed.
# Gauge: p0=(0,0), p1=(1,0) kills translation/rotation/scale (3 dof).
# Free vars: p2..p5 (8 coords) + R = 9 unknowns vs 10 equations (overdetermined 10:9).
import json, os, itertools, numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
DESIGN = [tuple(t) for t in json.load(open(os.path.join(HERE, "t340_design_v6_rep.json")))]
assert len(DESIGN) == 10 and all(len(t)==3 for t in DESIGN)

def residuals(z):
    # z = [x2,y2,x3,y3,x4,y4,x5,y5, R]  (log-R to keep R>0)
    p = np.array([[0.0,0.0],[1.0,0.0],
                  [z[0],z[1]],[z[2],z[3]],[z[4],z[5]],[z[6],z[7]]])
    R = np.exp(z[8])
    out = []
    for (i,j,k) in DESIGN:
        A,B,C = p[i],p[j],p[k]
        a2 = ((B-C)**2).sum(); b2 = ((A-C)**2).sum(); c2 = ((A-B)**2).sum()
        Q = 2*(a2*b2+b2*c2+c2*a2) - a2*a2 - b2*b2 - c2*c2
        out.append(a2*b2*c2 - R*R*Q)
    return np.array(out)

rng = np.random.default_rng(340)
best = None
n_ok = 0
N = 4000
for it in range(N):
    z0 = np.concatenate([rng.uniform(-2,2,8), [rng.uniform(np.log(0.1), np.log(5))]])
    try:
        sol = least_squares(residuals, z0, method="trf", xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
    except Exception:
        continue
    r = residuals(sol.x)
    mx = np.abs(r).max()
    if best is None or mx < best[0]:
        best = (mx, sol.x.copy())
    if mx < 1e-18: n_ok += 1

mx, z = best
p = np.array([[0.0,0.0],[1.0,0.0],[z[0],z[1]],[z[2],z[3]],[z[4],z[5]],[z[6],z[7]]])
R = float(np.exp(z[8]))
# check Q_T > 0 (nondegenerate) at best
qs = []
for (i,j,k) in DESIGN:
    A,B,C = p[i],p[j],p[k]
    a2 = ((B-C)**2).sum(); b2 = ((A-C)**2).sum(); c2 = ((A-B)**2).sum()
    qs.append(2*(a2*b2+b2*c2+c2*a2) - a2*a2 - b2*b2 - c2*c2)
print(f"v=6 UNIQUE design, {N} scipy restarts (poly residuals, tol 1e-15)")
print(f"best max|residual| = {mx:.3e}   R = {R:.6f}   min Q_T = {min(qs):.3e}")
print(f"restarts with max|res| < 1e-18: {n_ok}")
print("VERDICT:", "REALIZED?" if mx < 1e-12 else "NOT REALIZED (strong evidence)")
json.dump({"best_max_res": float(mx), "R": R, "points": p.tolist(), "design": [list(t) for t in DESIGN]},
          open(os.path.join(HERE, "t340_v6_result.json"),"w"))
