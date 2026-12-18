# t359 spreadA GP-failure diagnosis + parameterization-free least_squares check
import itertools, json, math, random
import numpy as np
from scipy.optimize import least_squares

random.seed(3591)
exec(open("t359_spread_numerics.py").read().split("# ---------- samplers")[0])  # reuse harness

def rand_pt(rng, R=2.0):
    return (rng.uniform(-R, R), rng.uniform(-R, R))

def sample_spreadA_cfg(rng):
    p0,p1,p2 = rand_pt(rng), rand_pt(rng), rand_pt(rng)
    c0 = circumcenter(p0,p1,p2)
    if c0 is None: return None
    R = dist(p0,c0)
    if R < 1e-9: return None
    p3 = (p0[0]+p1[0]+p2[0]-2*c0[0], p0[1]+p1[1]+p2[1]-2*c0[1])
    c3 = (p1[0]+p2[0]-c0[0], p1[1]+p2[1]-c0[1])
    phi = rng.uniform(0,2*math.pi)
    p4 = (c3[0]+R*math.cos(phi), c3[1]+R*math.sin(phi))
    return [p0,p1,p2,p3,p4]

# --- (1) which GP margin fails, and is the violation EXACT (forced identity)? ---
hist = {"coll":0, "concyc":0, "dist":0, "multi":0}
worst = {"coll":(1e9,None), "concyc":(1e9,None), "dist":(1e9,None)}
exact_concyc = 0; n = 0
for _ in range(400):
    X = sample_spreadA_cfg(random)
    if X is None: continue
    n += 1
    fails = []
    cm_min, cm_arg = 1e9, None
    for t in itertools.combinations(range(5),3):
        m = coll_margin(X[t[0]],X[t[1]],X[t[2]])
        if m < cm_min: cm_min, cm_arg = m, t
    qm_min, qm_arg = 1e9, None
    for q in itertools.combinations(range(5),4):
        m = concyc_margin([X[k] for k in q])
        if m < qm_min: qm_min, qm_arg = m, q
    dmin = min(dist(X[a],X[b]) for a,b in itertools.combinations(range(5),2))
    if cm_min <= 1e-6: hist["coll"] += 1; fails.append("coll")
    if qm_min <= 1e-6: hist["concyc"] += 1; fails.append("concyc")
    if dmin <= 1e-6: hist["dist"] += 1; fails.append("dist")
    if len(fails) > 1: hist["multi"] += 1
    if cm_min < worst["coll"][0]: worst["coll"] = (cm_min, cm_arg)
    if qm_min < worst["concyc"][0]: worst["concyc"] = (qm_min, qm_arg)
    if dmin < worst["dist"][0]: worst["dist"] = (dmin, None)
    if qm_min < 1e-12: exact_concyc += 1
print("spreadA diagnosis over", n, "configs:")
print("  failure counts:", hist)
print("  worst coll margin:", worst["coll"])
print("  worst concyc margin:", worst["concyc"], " (#configs with concyc dev < 1e-12 =", exact_concyc, ")")
print("  worst dist:", worst["dist"])

# --- (2) parameterization-free least_squares multistart on spreadA rep ---
F = [(0,1,2),(0,1,3),(0,2,3),(1,2,4)]
def residuals(z):
    X = [(z[2*i], z[2*i+1]) for i in range(5)]
    rs = [circumradius(*[X[i] for i in t]) for t in F]
    if any(r is None for r in rs): return [1e6]*3
    base = rs[0] if rs[0] > 1e-9 else 1e-9
    return [(r-base)/base for r in rs[1:]]
conv = 0; gpok = 0; examples = []
for trial in range(600):
    z0 = np.array([random.uniform(-2,2) for _ in range(10)])
    try:
        sol = least_squares(residuals, z0, xtol=1e-12, ftol=1e-12, max_nfev=4000)
    except Exception:
        continue
    if max(abs(r) for r in residuals(sol.x)) > 1e-9: continue
    conv += 1
    X = [(sol.x[2*i], sol.x[2*i+1]) for i in range(5)]
    ok, margins = gp_ok_strict(X)
    if ok:
        gpok += 1
        if len(examples) < 3: examples.append((X, margins))
print("least_squares spreadA: converged(non-degenerate) =", conv, " GP-valid =", gpok)
for X, m in examples:
    print("  GP-valid example margins (coll, concyc, dmin):", m)
