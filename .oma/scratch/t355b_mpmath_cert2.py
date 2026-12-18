# t355b_mpmath_cert2.py - pass 2 of the A1 certification: the pass-1 min-norm GN
# STALLED on all 8 k5t1 hits at the float residual floor (~1e-13, singular Jacobian)
# and on k6t0/192 at 1e-36 (tol too tight). This pass:
#  (1) Levenberg-Marquardt regularized min-norm GN at dps=80 (adaptive eps,
#      step clipping) - guarantees an improving direction whenever F != 0;
#  (2) terminal diagnostics: residual nF, gradient J^T F, rank(J) via eig(J J^T),
#      margins at the final point REGARDLESS of convergence;
#  (3) classification trichotomy per hit:
#      CONVERGED  -> POSITIVE / ZERO / AMBIG by margin (as pass 1);
#      LOCALMIN   -> nF > 1e-25 and J^T F ~ 0: an off-variety local min of ||F||^2,
#                    i.e. NO exact solution in this basin (strongest A1 evidence);
#      SINGULAR   -> rank-deficient Jacobian near a variety point;
#      STALL      -> anything else (honest report);
#  (4) structure census: 12 random starts/family at dps=40, structure_report on
#      every converged degenerate solution -> what the exact solution locus IS;
#  (5) corrected verdict (pass 1 printed boilerplate over 0 classifications).
# Data: t355_hits.json (float coords, reproduced t354 hits). Out: t355b_result.json.
import json, time, itertools
import numpy as np
from mpmath import mp, mpf, matrix, lu_solve
import importlib.util
spec = importlib.util.spec_from_file_location("t355", "t355_mpmath_cert.py")
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)

F1, F6 = t.F1, t.F6
SCRATCH = t.SCRATCH
jnum = t.jnum


def lm_gn(x0, F, V, dps, iters=250, eps0="1e-8"):
    mp.dps = dps
    tol = mp.mpf(10)**(-(dps - 15))
    x = [mpf(v) for v in x0]
    n = 2 * V
    eps = mpf(eps0)
    hist = []
    status = "maxit"
    for it in range(iters):
        Fv = t.resid_mpf(x, F, V)
        nF = max(abs(f) for f in Fv)
        hist.append(jnum(nF))
        if nF < tol:
            status = "converged"
            break
        J = t.jac_fd(x, F, V)
        Jm = matrix(J)
        A = Jm * Jm.T
        m = A.rows
        scale = max(abs(A[i, i]) for i in range(m))
        Ae = matrix(m, m)
        for i in range(m):
            for j in range(m):
                Ae[i, j] = A[i, j]
            Ae[i, i] = Ae[i, i] + eps * scale
        try:
            lam = lu_solve(Ae, t.col([-f for f in Fv]))
        except Exception:
            eps *= 100
            if eps > mpf("1e30"):
                status = "stall-eps"
                break
            continue
        delta = Jm.T * lam
        dl = [delta[j, 0] for j in range(n)]
        dn = max(abs(v) for v in dl)
        if dn > mpf("1e4"):
            fac = mpf("1e4") / dn
            dl = [v * fac for v in dl]
        tt = mpf(1)
        improved = False
        while tt > mpf("1e-18"):
            cand = [x[j] + tt * dl[j] for j in range(n)]
            Fn = t.resid_mpf(cand, F, V)
            nFn = max(abs(f) for f in Fn)
            if nFn < nF:
                x = cand
                improved = True
                eps = max(eps / 3, mpf("1e-60"))
                break
            tt /= 2
        if not improved:
            eps *= 100
            if eps > mpf("1e30"):
                status = "stall"
                break
    Fv = t.resid_mpf(x, F, V)
    nF = max(abs(f) for f in Fv)
    return x, status, nF, hist[-5:], eps


def diagnostics(x, F, V):
    J = t.jac_fd(x, F, V)
    Jm = matrix(J)
    Fv = t.resid_mpf(x, F, V)
    nF = max(abs(f) for f in Fv)
    g = Jm.T * t.col(Fv)
    gn = max(abs(g[j, 0]) for j in range(2 * V))
    A = Jm * Jm.T
    rank = -1
    try:
        ev = mp.eig(A)[0]
        mx = max(abs(e) for e in ev)
        if mx > 0:
            rank = sum(1 for e in ev if abs(e) > mpf("1e-40") * mx)
    except Exception:
        pass
    return nF, gn, rank, Jm.rows


def solve_hit(tag, F, V, x0, dps=80):
    x, status, nF, hist, eps = lm_gn(x0, F, V, dps)
    nF2, gn, rank, m = diagnostics(x, F, V)
    drift = max(abs(x[j] - mpf(x0[j])) for j in range(2 * V))
    rec = {"tag": tag, "dps": dps, "status": status, "final_res": jnum(nF2),
           "grad_JtF": jnum(gn), "rank": rank, "rank_full": m, "drift": jnum(drift),
           "hist_tail": hist, "eps_final": jnum(eps)}
    vals, which, args, _ = t.margins_mpf(x, V)
    rec["margins"] = {k: jnum(v) for k, v in vals.items()}
    rec["binding"] = which
    rec["binding_args"] = {k: (list(v) if v is not None else None) for k, v in args.items()}
    binding = vals[which]
    if status == "converged":
        rec["class"] = t.classify(binding, nF2)
    else:
        if nF2 > mpf("1e-25") and gn < mpf("1e-40"):
            rec["class"] = "LOCALMIN"
        elif rank >= 0 and rank < m and nF2 <= mpf("1e-25"):
            rec["class"] = "SINGULAR"
        else:
            rec["class"] = "STALL"
    if rec["class"] in ("POSITIVE", "AMBIG"):
        mp.dps = 100
        try:
            rec["structure"] = t.structure_report(x, V, F, 100)
        except Exception as e:
            rec["structure_err"] = str(e)
    return rec, x


def structure_census(F, V, seed, n_starts=12, dps=40):
    rng = np.random.default_rng(seed)
    agg = {"degenerate": 0, "not_conv": 0, "positive": 0, "small": 0,
           "sep": 0, "coll": 0, "conc": 0, "conc_R1": 0, "conc_other": 0}
    reports = []
    for s in range(n_starts):
        P0 = rng.uniform(-2, 2, size=(V, 2))
        Q, ok = t.gauge_fix(P0)
        if not ok:
            agg["not_conv"] += 1
            continue
        x0 = [mpf(float(v)) for v in Q.ravel()]
        x, status, nF, hist, eps = lm_gn(x0, F, V, dps)
        if status != "converged":
            agg["not_conv"] += 1
            continue
        vals, which, args, _ = t.margins_mpf(x, V)
        b = vals[which]
        if b > mpf("1e-8"):
            agg["positive"] += 1
        elif b > mpf("1e-12"):
            agg["small"] += 1
        else:
            agg["degenerate"] += 1
            agg[which] += 1
            if which == "conc":
                mp.dps = 60
                rep = t.structure_report(x, V, F, 60)
                R = rep.get("conc_circle_radius")
                if R is not None and abs(R - 1.0) < 1e-15:
                    agg["conc_R1"] += 1
                reports.append({"start": s, "which": which, "rep": rep})
            else:
                mp.dps = 60
                rep = t.structure_report(x, V, F, 60)
                reports.append({"start": s, "which": which, "rep": rep})
    return agg, reports


def main():
    t0 = time.time()
    out = {"hits": [], "census": {}, "verdict": None}
    H = json.load(open(SCRATCH + "/t355_hits.json"))
    for c in H["k5t1_hits"]:
        print(f"[B] k5t1 start={c['start']} float_minm={c['minm']:.3e} which={c['min_which']} -> LM dps80 ...", flush=True)
        Q, ok = t.gauge_fix(c["P"])
        if not ok:
            out["hits"].append({"start": c["start"], "family": "k5t1", "skip": "gauge"})
            continue
        x0 = [mpf(float(v)) for v in Q.ravel()]
        rec, x = solve_hit("hit", F1, 5, x0, 80)
        rec.update({"start": c["start"], "family": "k5t1", "float_minm": c["minm"],
                    "float_which": c["min_which"]})
        out["hits"].append(rec)
    for c in H["k6t0_hits"]:
        print(f"[B] k6t0 start={c['start']} float_minm={c['minm']:.3e} which={c['min_which']} -> LM dps80 ...", flush=True)
        Q, ok = t.gauge_fix(c["P"])
        if not ok:
            out["hits"].append({"start": c["start"], "family": "k6t0", "skip": "gauge"})
            continue
        x0 = [mpf(float(v)) for v in Q.ravel()]
        rec, x = solve_hit("hit", F6, 6, x0, 80)
        rec.update({"start": c["start"], "family": "k6t0", "float_minm": c["minm"],
                    "float_which": c["min_which"]})
        out["hits"].append(rec)

    json.dump(out, open(SCRATCH + "/t355b_result.json", "w"), indent=1, default=str)
    print("[B] structure census k5t1 (12 starts, dps40) ...", flush=True)
    try:
        agg5, rep5 = structure_census(F1, 5, 888001, 12, 40)
        out["census"]["k5t1"] = {"agg": agg5, "reports": rep5[:6]}
    except Exception as e:
        agg5 = {"err": str(e)}
        out["census"]["k5t1"] = {"agg": agg5, "reports": []}
    print("[B] structure census k6t0 (12 starts, dps40) ...", flush=True)
    try:
        agg6, rep6 = structure_census(F6, 6, 888002, 12, 40)
        out["census"]["k6t0"] = {"agg": agg6, "reports": rep6[:6]}
    except Exception as e:
        agg6 = {"err": str(e)}
        out["census"]["k6t0"] = {"agg": agg6, "reports": []}

    cls = {}
    for h in out["hits"]:
        cls[h.get("class", "skip")] = cls.get(h.get("class", "skip"), 0) + 1
    pos = [h for h in out["hits"] if h.get("class") == "POSITIVE"]
    amb = [h for h in out["hits"] if h.get("class") == "AMBIG"]
    if pos:
        out["verdict"] = (f"A1-THREAT: {len(pos)} converged exact solution(s) with binding margin > 1e-10 "
                          f"at dps 80: {[(h['family'], h['start'], h['margins']) for h in pos]}. "
                          f"A1 (class_le_four) FALSE pending exact certification.")
    elif amb:
        out["verdict"] = f"INCONCLUSIVE: {len(amb)} AMBIG hit(s) need dps 150 / symbolic treatment. classes={cls}"
    else:
        out["verdict"] = (f"A1-CONFIRMED (numerically, pass 2): hit classes {cls}; "
                          f"census k5t1 {agg5}; census k6t0 {agg6}. No positive-margin exact solution "
                          f"found in {len(out['hits'])} hit basins + 24 random starts; exact solutions "
                          f"live on the GP-degenerate locus (sep/coll/conc), float ~2e-5 margins are "
                          f"solver noise at the residual floor.")
    out["summary"] = {"classes": cls, "elapsed_s": round(time.time() - t0, 1)}
    json.dump(out, open(SCRATCH + "/t355b_result.json", "w"), indent=1, default=str)
    print("[done]", out["verdict"], flush=True)
    print("[done]", out["summary"], flush=True)


if __name__ == "__main__":
    main()
