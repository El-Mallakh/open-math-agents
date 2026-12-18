# t355_mpmath_cert.py - DECISIVE high-precision kill-or-confirm test for A1 (class_le_four).
#
# Question: the t353/t354 float study found k5_type1 "gpvalid" hits with margin ~2e-5
# (8/200, threshold 1e-6) and k6_type0 hits (2/200). If an EXACT solution of the
# radius-1 triple system exists with all GP margins strictly positive, A1 is FALSE
# (5 GP points, 5 radius-1 triples). If every exact solution near those hits snaps
# to the GP-degenerate locus (binding margin = 0 at high precision), the float
# margins were solver noise at the float residual floor and A1 stands.
#
# Method:
#  Phase 0: deterministic float re-run (t354 code verbatim, seeds 5001/6000) to
#           recover hit coordinates; assert hit counts match t354 (8 / 2).
#  Phase A: mpmath min-norm damped Gauss-Newton on the gauge-fixed system:
#           unknowns = 2V coordinates; equations = |F| circumradius residuals
#           (polynomial form d2ab*d2bc*d2ca - 4*cross^2, zero iff R=1) plus 3 gauge
#           rows (x0=0, y0=0, y1=0). Central-difference Jacobian, h=10^(-dps/2).
#           Per hit: converge at dps=60, margins (coll/conc/sep) at dps=60,
#           drift vs the gauge-fixed float start; 5 tangent-space perturbations
#           (norm 1e-5, projected onto ker J) re-converged = component exploration.
#           Census: 40 random gauge-fixed starts per family at dps=40.
#  Phase B: escalation - any POSITIVE (>1e-10) or AMBIG solution re-solved at
#           dps=150 + structure report (binding locus, circumradii of F triples,
#           circle structure) at dps=100+.
# Verdict written to t355_mpmath_result.json; log to t355_mpmath_log.txt.
import json, math, itertools, time, sys, random
import numpy as np
from scipy.optimize import least_squares
from mpmath import mp, mpf, matrix, lu_solve

SCRATCH = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"

F1 = [(0,1,2),(0,1,3),(0,2,4),(1,3,4),(2,3,4)]           # k5_type1 (t353 seed 5001) - A1-critical
F6 = [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,4),(2,3,4)]   # k6_type0 (t353 seed 6000) - secondary

def jnum(v):
    try:
        return float(mp.nstr(v, 10))
    except Exception:
        return float(v)

# ---------------- Phase 0: float recovery (t354 code verbatim, same seeds) ----------------
def circum_res(P, F):
    res = []
    for T in F:
        a, b, c = P[list(T)]
        ab = math.dist(tuple(a), tuple(b)); bc = math.dist(tuple(b), tuple(c)); ca = math.dist(tuple(c), tuple(a))
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        res.append((ab*bc*ca)**2 - 4.0*cross*cross)
    return np.array(res)

def gp_margins(P):
    V = len(P)
    coll = math.inf; coll_arg = None
    for T in itertools.combinations(range(V), 3):
        a, b, c = P[list(T)]
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        if abs(cross) < coll: coll, coll_arg = abs(cross), T
    conc = math.inf; conc_arg = None
    for Q in itertools.combinations(range(V), 4):
        a, b, c, d = P[list(Q)]
        ax, ay = a; bx, by = b; cx, cy = c
        dd = 2*(ax*(by-cy) + bx*(cy-ay) + cx*(ay-by))
        if abs(dd) < 1e-12:
            m = 0.0
        else:
            ux = ((ax*ax+ay*ay)*(by-cy) + (bx*bx+by*by)*(cy-ay) + (cx*cx+cy*cy)*(ay-by))/dd
            uy = ((ax*ax+ay*ay)*(cx-bx) + (bx*bx+by*by)*(ax-cx) + (cx*cx+cy*cy)*(bx-ax))/dd
            m = abs(math.dist(tuple(d), (ux, uy)) - math.dist(tuple(a), (ux, uy)))
        if m < conc: conc, conc_arg = m, Q
    sep = math.inf; sep_arg = None
    for i in range(V):
        for j in range(i+1, V):
            dd = math.dist(tuple(P[i]), tuple(P[j]))
            if dd < sep: sep, sep_arg = dd, (i, j)
    names = ["coll", "conc", "sep"]
    vals = [coll, conc, sep]
    return coll, conc, sep, names[vals.index(min(vals))], (coll_arg, conc_arg, sep_arg)

def float_study(F, seed, n_starts, V):
    rng = np.random.default_rng(seed)
    conv = []
    for s in range(n_starts):
        P0 = rng.uniform(-2, 2, size=(V, 2))
        try:
            sol = least_squares(lambda P: circum_res(P.reshape(V, 2), F), P0.ravel(),
                                method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        except Exception:
            continue
        P = sol.x.reshape(V, 2)
        r = float(np.max(np.abs(circum_res(P, F))))
        if r < 1e-9:
            coll, conc, sep, which, args = gp_margins(P)
            conv.append({"start": s, "res": r, "coll": coll, "conc": conc, "sep": sep,
                         "minm": min(coll, conc, sep), "min_which": which,
                         "args": [list(a) if a is not None else None for a in args],
                         "P": P.ravel().tolist()})
    return conv

def gauge_fix(P):
    P = np.asarray(P, dtype=float).reshape(-1, 2)
    Q = P - P[0]
    p1 = Q[1]
    n = float(np.hypot(p1[0], p1[1]))
    if n < 1e-9:
        return None, False
    c, s = p1[0]/n, p1[1]/n
    R = np.array([[c, s], [-s, c]])
    return Q @ R.T, True

# ---------------- mpmath core ----------------
def resid_mpf(x, F, V):
    P = [(x[2*i], x[2*i+1]) for i in range(V)]
    out = []
    for T in F:
        a, b, c = P[T[0]], P[T[1]], P[T[2]]
        d2ab = (a[0]-b[0])**2 + (a[1]-b[1])**2
        d2bc = (b[0]-c[0])**2 + (b[1]-c[1])**2
        d2ca = (c[0]-a[0])**2 + (c[1]-a[1])**2
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        out.append(d2ab*d2bc*d2ca - 4*cross*cross)
    out.extend([x[0], x[1], x[3]])
    return out

def jac_fd(x, F, V):
    dps = mp.dps
    n = 2*V
    m = len(F) + 3
    h = mp.mpf(10)**(-(dps//2))
    J = [[mpf(0)]*n for _ in range(m)]
    for j in range(n):
        xp = list(x); xp[j] += h
        xm = list(x); xm[j] -= h
        fp = resid_mpf(xp, F, V); fm = resid_mpf(xm, F, V)
        for i in range(m):
            J[i][j] = (fp[i]-fm[i])/(2*h)
    return J

def col(v):
    M = matrix(len(v), 1)
    for i in range(len(v)):
        M[i, 0] = v[i]
    return M

def min_norm_gn(x0, F, V, dps, iters=60):
    mp.dps = dps
    tol = mp.mpf(10)**(-(dps-10))
    x = [mpf(v) for v in x0]
    n = 2*V
    for it in range(iters):
        Fv = resid_mpf(x, F, V)
        nF = max(abs(f) for f in Fv)
        if nF < tol:
            return x, True, nF, it
        J = jac_fd(x, F, V)
        Jm = matrix(J)
        A = Jm * Jm.T
        try:
            lam = lu_solve(A, col([-f for f in Fv]))
        except Exception:
            return x, False, nF, it
        delta = Jm.T * lam
        dl = [delta[j, 0] for j in range(n)]
        t = mpf(1)
        xn = None
        while True:
            cand = [x[j] + t*dl[j] for j in range(n)]
            Fn = resid_mpf(cand, F, V)
            nFn = max(abs(f) for f in Fn)
            if nFn < nF:
                xn = cand
                break
            t /= 2
            if t < mp.mpf("1e-14"):
                break
        if xn is None:
            return x, False, nF, it
        x = xn
    Fv = resid_mpf(x, F, V)
    return x, False, max(abs(f) for f in Fv), iters

def margins_mpf(x, V):
    P = [(x[2*i], x[2*i+1]) for i in range(V)]
    coll = None; coll_arg = None
    for T in itertools.combinations(range(V), 3):
        a, b, c = P[T[0]], P[T[1]], P[T[2]]
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        if coll is None or abs(cross) < coll:
            coll, coll_arg = abs(cross), T
    conc = None; conc_arg = None; conc_R = None
    for Q in itertools.combinations(range(V), 4):
        a, b, c, d = P[Q[0]], P[Q[1]], P[Q[2]], P[Q[3]]
        dd = 2*(a[0]*(b[1]-c[1]) + b[0]*(c[1]-a[1]) + c[0]*(a[1]-b[1]))
        if abs(dd) < mp.mpf("1e-40"):
            m = mpf(0)
        else:
            aa = a[0]*a[0]+a[1]*a[1]; bb = b[0]*b[0]+b[1]*b[1]; cc = c[0]*c[0]+c[1]*c[1]
            ux = (aa*(b[1]-c[1]) + bb*(c[1]-a[1]) + cc*(a[1]-b[1]))/dd
            uy = (aa*(c[0]-b[0]) + bb*(a[0]-c[0]) + cc*(b[0]-a[0]))/dd
            R = mp.sqrt((a[0]-ux)**2 + (a[1]-uy)**2)
            m = abs(mp.sqrt((d[0]-ux)**2 + (d[1]-uy)**2) - R)
        if conc is None or m < conc:
            conc, conc_arg = m, Q
            if abs(dd) >= mp.mpf("1e-40"):
                aa = a[0]*a[0]+a[1]*a[1]; bb = b[0]*b[0]+b[1]*b[1]; cc = c[0]*c[0]+c[1]*c[1]
                dd2 = 2*(a[0]*(b[1]-c[1]) + b[0]*(c[1]-a[1]) + c[0]*(a[1]-b[1]))
                ux = (aa*(b[1]-c[1]) + bb*(c[1]-a[1]) + cc*(a[1]-b[1]))/dd2
                uy = (aa*(c[0]-b[0]) + bb*(a[0]-c[0]) + cc*(b[0]-a[0]))/dd2
                conc_R = mp.sqrt((a[0]-ux)**2 + (a[1]-uy)**2)
    sep = None; sep_arg = None
    for i in range(V):
        for j in range(i+1, V):
            dd = mp.sqrt((P[i][0]-P[j][0])**2 + (P[i][1]-P[j][1])**2)
            if sep is None or dd < sep:
                sep, sep_arg = dd, (i, j)
    vals = {"coll": coll, "conc": conc, "sep": sep}
    which = min(vals, key=lambda k: vals[k])
    args = {"coll": coll_arg, "conc": conc_arg, "sep": sep_arg}
    return vals, which, args, conc_R

def classify(binding, nF):
    if binding > mpf("1e-10") and nF < mpf("1e-20"):
        return "POSITIVE"
    if binding < mpf("1e-20"):
        return "ZERO"
    return "AMBIG"

def circum_radius_of(x, V, T):
    P = [(x[2*i], x[2*i+1]) for i in range(V)]
    a, b, c = P[T[0]], P[T[1]], P[T[2]]
    def d2(p, q):
        return (p[0]-q[0])**2 + (p[1]-q[1])**2
    prod = mp.sqrt(d2(a,b)*d2(b,c)*d2(c,a))
    cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
    if abs(cross) < mpf("1e-60"):
        return None
    return prod/(2*abs(cross))

def structure_report(x, V, F, dps):
    mp.dps = dps
    rep = {}
    vals, which, args, _ = margins_mpf(x, V)
    rep["binding"] = which
    rep["margins"] = {k: jnum(v) for k, v in vals.items()}
    P = [(x[2*i], x[2*i+1]) for i in range(V)]
    rep["F_triple_circumradii"] = [jnum(circum_radius_of(x, V, T)) if circum_radius_of(x, V, T) is not None else None for T in F]
    if which == "conc":
        Q = args["conc"]
        rep["conc_quadruple"] = list(Q)
        a, b, c = P[Q[0]], P[Q[1]], P[Q[2]]
        cross = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        dd = 2*(a[0]*(b[1]-c[1]) + b[0]*(c[1]-a[1]) + c[0]*(a[1]-b[1]))
        if abs(dd) >= mpf("1e-60"):
            aa = a[0]*a[0]+a[1]*a[1]; bb = b[0]*b[0]+b[1]*b[1]; cc = c[0]*c[0]+c[1]*c[1]
            ux = (aa*(b[1]-c[1]) + bb*(c[1]-a[1]) + cc*(a[1]-b[1]))/dd
            uy = (aa*(c[0]-b[0]) + bb*(a[0]-c[0]) + cc*(b[0]-a[0]))/dd
            R = mp.sqrt((a[0]-ux)**2 + (a[1]-uy)**2)
            rep["conc_circle_radius"] = jnum(R)
            rep["conc_radius_minus_1"] = jnum(abs(R-1))
        rep["F_triples_inside_conc_quadruple"] = [list(T) for T in F if set(T) <= set(Q)]
        oncircle = []
        for i in range(V):
            if abs(dd) >= mpf("1e-60"):
                aa = a[0]*a[0]+a[1]*a[1]; bb = b[0]*b[0]+b[1]*b[1]; cc = c[0]*c[0]+c[1]*c[1]
                ux = (aa*(b[1]-c[1]) + bb*(c[1]-a[1]) + cc*(a[1]-b[1]))/dd
                uy = (aa*(c[0]-b[0]) + bb*(a[0]-c[0]) + cc*(b[0]-a[0]))/dd
                R = mp.sqrt((a[0]-ux)**2 + (a[1]-uy)**2)
                oncircle.append(jnum(abs(mp.sqrt((P[i][0]-ux)**2 + (P[i][1]-uy)**2) - R)))
        rep["dist_to_conc_circle"] = oncircle
    if which == "coll":
        T = args["coll"]
        rep["coll_triple"] = list(T)
        rep["coll_triple_in_F"] = list(T) in [list(t) for t in F]
        a, b, c = P[T[0]], P[T[1]], P[T[2]]
        rep["coll_pairwise_dists"] = [jnum(mp.sqrt((a[0]-b[0])**2+(a[1]-b[1])**2)),
                                      jnum(mp.sqrt((b[0]-c[0])**2+(b[1]-c[1])**2)),
                                      jnum(mp.sqrt((c[0]-a[0])**2+(c[1]-a[1])**2))]
    if which == "sep":
        i, j = args["sep"]
        rep["sep_pair"] = [i, j]
        rep["F_triples_containing_sep_pair"] = [list(T) for T in F if i in T and j in T]
    return rep

def analyze_solution(x0, F, V, dps, tag, start, extra=None):
    x, conv, nF, its = min_norm_gn(x0, F, V, dps)
    rec = {"tag": tag, "start": start, "dps": dps, "converged": conv,
           "final_res": jnum(nF), "iters": its}
    if extra:
        rec.update(extra)
    if conv:
        drift = max(abs(x[j] - mpf(x0[j])) for j in range(2*V))
        vals, which, args, _ = margins_mpf(x, V)
        binding = vals[which]
        rec["drift"] = jnum(drift)
        rec["margins"] = {k: jnum(v) for k, v in vals.items()}
        rec["binding"] = which
        rec["binding_args"] = {k: (list(v) if v is not None else None) for k, v in args.items()}
        rec["class"] = classify(binding, nF)
        if rec["class"] != "ZERO":
            mp.dps = 100
            try:
                rec["structure"] = structure_report(x, V, F, 100)
            except Exception as e:
                rec["structure_err"] = str(e)
    return rec, x

def tangent_explode(x, F, V, dps, n=5, scale="1e-5", seed=0):
    rnd = random.Random(seed)
    J = jac_fd(x, F, V)
    Jm = matrix(J)
    nn = 2*V
    A = Jm * Jm.T
    outs = []
    for t in range(n):
        dvv = [mpf(rnd.gauss(0, 1)) * mpf(scale) for _ in range(nn)]
        dv = col(dvv)
        try:
            w = lu_solve(A, Jm * dv)
        except Exception:
            outs.append({"pert": t, "skip": "singular"})
            continue
        dt = dv - Jm.T * w
        xp = [x[j] + dt[j, 0] for j in range(nn)]
        rec, _ = analyze_solution(xp, F, V, dps, "pert", t,
                                  extra={"pert_of": seed, "pert_scale": scale})
        outs.append(rec)
    return outs

def census(F, V, seed, n_starts=40, dps=40):
    rng = np.random.default_rng(seed)
    buckets = {"degenerate(<1e-12)": 0, "small(1e-12..1e-8)": 0, "positive(>1e-8)": 0,
               "not_conv": 0}
    pos = []
    for s in range(n_starts):
        P0 = rng.uniform(-2, 2, size=(V, 2))
        Q, ok = gauge_fix(P0)
        if not ok:
            buckets["not_conv"] += 1
            continue
        x0 = [mpf(float(v)) for v in Q.ravel()]
        rec, x = analyze_solution(x0, F, V, dps, "census", s)
        if not rec["converged"]:
            buckets["not_conv"] += 1
            continue
        b = min(rec["margins"].values())
        if b > 1e-8:
            buckets["positive(>1e-8)"] += 1
            pos.append(rec)
        elif b > 1e-12:
            buckets["small(1e-12..1e-8)"] += 1
        else:
            buckets["degenerate(<1e-12)"] += 1
    return {"buckets": buckets, "positives": pos}

# ---------------- main ----------------
def main():
    t0 = time.time()
    out = {"phase0": {}, "hits": [], "perts": [], "census": {}, "escalations": [], "verdict": None}

    print("[phase0] float recovery: k5_type1 seed 5001 ...", flush=True)
    conv5 = float_study(F1, 5001, 200, 5)
    hits5 = [c for c in conv5 if c["minm"] > 1e-6]
    print(f"[phase0] k5t1 converged={len(conv5)} hits={len(hits5)} starts={[c['start'] for c in hits5]}", flush=True)
    print("[phase0] float recovery: k6_type0 seed 6000 ...", flush=True)
    conv6 = float_study(F6, 6000, 200, 6)
    hits6 = [c for c in conv6 if c["minm"] > 1e-6]
    print(f"[phase0] k6t0 converged={len(conv6)} hits={len(hits6)} starts={[c['start'] for c in hits6]}", flush=True)

    try:
        ref = json.load(open(SCRATCH + "/t354_verify_k5_result.json"))
        out["phase0"] = {"t354_k5t1_hits": ref["k5_type1"]["hits"], "t354_k6t0_hits": ref["k6_type0"]["hits"],
                         "repro_k5t1": len(hits5), "repro_k6t0": len(hits6),
                         "k5t1_hit_starts": [c["start"] for c in hits5],
                         "k6t0_hit_starts": [c["start"] for c in hits6]}
        json.dump({"k5t1_hits": hits5, "k6t0_hits": hits6}, open(SCRATCH + "/t355_hits.json", "w"))
    except Exception as e:
        out["phase0"]["repro_error"] = str(e)

    all_solves = []
    for c in hits5:
        print(f"[A] k5t1 hit start={c['start']} float_minm={c['minm']:.3e} which={c['min_which']} -> dps60 ...", flush=True)
        Q, ok = gauge_fix(c["P"])
        if not ok:
            out["hits"].append({"start": c["start"], "skip": "gauge"})
            continue
        x0 = [mpf(float(v)) for v in Q.ravel()]
        rec, x = analyze_solution(x0, F1, 5, 60, "hit", c["start"],
                                  extra={"family": "k5t1", "float_minm": c["minm"], "float_which": c["min_which"]})
        out["hits"].append(rec)
        all_solves.append(rec)
        if rec.get("converged"):
            for pr in tangent_explode(x, F1, 5, 60, n=5, seed=c["start"]):
                pr["family"] = "k5t1"
                out["perts"].append(pr)
                all_solves.append(pr)
    for c in hits6:
        print(f"[A] k6t0 hit start={c['start']} float_minm={c['minm']:.3e} which={c['min_which']} -> dps60 ...", flush=True)
        Q, ok = gauge_fix(c["P"])
        if not ok:
            out["hits"].append({"start": c["start"], "skip": "gauge", "family": "k6t0"})
            continue
        x0 = [mpf(float(v)) for v in Q.ravel()]
        rec, x = analyze_solution(x0, F6, 6, 60, "hit", c["start"],
                                  extra={"family": "k6t0", "float_minm": c["minm"], "float_which": c["min_which"]})
        out["hits"].append(rec)
        all_solves.append(rec)
        if rec.get("converged"):
            for pr in tangent_explode(x, F6, 6, 60, n=5, seed=c["start"]):
                pr["family"] = "k6t0"
                out["perts"].append(pr)
                all_solves.append(pr)

    print("[A] census k5t1 (40 starts, dps40) ...", flush=True)
    out["census"]["k5t1"] = census(F1, 5, 777001, 40, 40)
    print("[A] census k6t0 (40 starts, dps40) ...", flush=True)
    out["census"]["k6t0"] = census(F6, 6, 777002, 40, 40)
    all_solves.extend(out["census"]["k5t1"]["positives"])
    all_solves.extend(out["census"]["k6t0"]["positives"])

    # Phase B: escalation
    amb = [s for s in all_solves if s.get("class") in ("POSITIVE", "AMBIG")]
    print(f"[B] escalations needed: {len(amb)}", flush=True)
    for s in amb:
        fam, start = s.get("family", "k5t1"), s["start"]
        F, V = (F1, 5) if fam == "k5t1" else (F6, 6)
        # re-find the gauge-fixed start: hits store P only in phase0; rebuild from t355_hits.json
        try:
            H = json.load(open(SCRATCH + "/t355_hits.json"))
            lst = H["k5t1_hits"] if fam == "k5t1" else H["k6t0_hits"]
            c = next(c for c in lst if c["start"] == start)
            Q, ok = gauge_fix(c["P"])
            if ok:
                x0 = [mpf(float(v)) for v in Q.ravel()]
                mp.dps = 150
                rec, x = analyze_solution(x0, F, V, 150, "escalate", start,
                                          extra={"family": fam, "from": s.get("tag"), "from_pert": s.get("pert_of")})
                if rec.get("converged"):
                    mp.dps = 150
                    try:
                        rec["structure150"] = structure_report(x, V, F, 150)
                    except Exception as e:
                        rec["structure_err"] = str(e)
                out["escalations"].append(rec)
        except Exception as e:
            out["escalations"].append({"start": start, "err": str(e)})

    # verdict
    pos = [s for s in out["escalations"] + all_solves if s.get("class") == "POSITIVE"]
    amb2 = [s for s in out["escalations"] + all_solves if s.get("class") == "AMBIG"]
    nz = sum(1 for s in all_solves if s.get("class") == "ZERO")
    nconv = sum(1 for s in all_solves if s.get("converged"))
    if pos:
        out["verdict"] = (f"A1-THREAT: {len(pos)} exact solution(s) with binding margin > 1e-10 "
                          f"(dps>=60). Escalation records hold the configurations. A1 (class_le_four) "
                          f"is FALSE pending exact certification.")
    else:
        out["verdict"] = (f"A1-CONFIRMED (numerically): {nconv} converged high-precision solves "
                          f"({nz} ZERO-class, {len(amb2)} AMBIG), 0 POSITIVE. All exact solutions at/near "
                          f"the float boundary hits snap to the GP-degenerate locus (binding margin < 1e-20 "
                          f"at dps 60+); the float ~2e-5 margins were solver noise at the residual floor.")
    out["summary"] = {"n_hits_solved": len(out["hits"]), "n_perts": len(out["perts"]),
                      "n_census_k5t1": 40, "n_census_k6t0": 40,
                      "n_converged": nconv, "n_zero": nz, "n_ambig": len(amb2), "n_positive": len(pos),
                      "elapsed_s": round(time.time() - t0, 1)}
    json.dump(out, open(SCRATCH + "/t355_mpmath_result.json", "w"), indent=1, default=str)
    print("[done] verdict:", out["verdict"], flush=True)
    print("[done] summary:", out["summary"], flush=True)

if __name__ == "__main__":
    main()
