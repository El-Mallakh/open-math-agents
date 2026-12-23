# t361: coexistence margin census for the TWO remaining A2 geometric kills (El-Mallakh lane).
#
# Input: the 4 S5-orbit representatives from t361_pair_orbits.json:
#   (a) orbit4 x spreadB  (1 orbit, 60 classes)
#   (b,c,d) spreadB x spreadB (3 orbits: 120+60+30 = 210 classes)
#
# Method (per t359 NEXT-QUEUE plan: "radius conditions on the exhaustive
# parametric varieties, exact Fractions" -> first the float/high-precision
# census to find the winning structure, then kernelize):
#   1. Relabel F1 onto the canonical t358/t359 parametric family; sample the
#      F1 variety (every F1 radius membership holds BY CONSTRUCTION - asserted
#      at 1e-9 before use).
#   2. Residual system = F2 common-radius equations (scale-invariant ratios
#      R2sq(T_i)/R2sq(T_0) - 1, i=1..3) + the F1 variety constraint that is
#      not built into the parameterization (spreadB: p4 in circle(c3), 1 eq;
#      orbit4: none - 5 params, 3 residuals).
#   3. multistart scipy least_squares; converged := max|resid| < 1e-9.
#   4. At every converged solution: GP margins (t359 coll/concyc/dmin, the
#      MAX-deviation concyc fix per L40), R2/R1 relation, degeneracy
#      classification (which coincidence/collinearity/concyclicity binds).
#   5. POSITIVE CONTROL (L40 discipline): F2 := F1 on the same variety ->
#      residuals identically zero, must come back GP-valid or the harness is
#      broken and the real zeros are worthless.
import itertools, json, math, random, os, sys
import numpy as np
from scipy.optimize import least_squares

SCRATCH = os.path.dirname(os.path.abspath(__file__))
random.seed(361)
np.random.seed(361)

# ---------- geometry kit (t359 verbatim) ----------
def sub(p,q): return (p[0]-q[0], p[1]-q[1])
def dist(p,q): return math.dist(p,q)
def norm2(p): return p[0]*p[0]+p[1]*p[1]
def cross(p,q): return p[0]*q[1]-p[1]*q[0]

def circumcenter(a,b,c):
    d=2*(b[0]-a[0]); e=2*(b[1]-a[1]); f=norm2(b)-norm2(a)
    g=2*(c[0]-a[0]); h=2*(c[1]-a[1]); k=norm2(c)-norm2(a)
    den=d*h-g*e
    if abs(den)<1e-14: return None
    return ((f*h-k*e)/den, (d*k-g*f)/den)

def coll_margin(a,b,c):
    return abs(cross(sub(b,a),sub(c,a)))/(dist(a,b)*dist(b,c)*dist(c,a)+1e-300)

def concyc_margin(pts):
    best = 0.0
    for skip in range(4):
        tri = [pts[k] for k in range(4) if k != skip]
        if coll_margin(*tri) < 1e-12: continue
        o = circumcenter(*tri)
        if o is None: continue
        r = dist(tri[0],o)
        if r < 1e-12: continue
        dev = abs(dist(pts[skip],o)-r)/r
        if dev > best: best = dev
    return best

def gp_margins(X):
    cm = min(coll_margin(*t) for t in itertools.combinations(X,3))
    qm = min(concyc_margin(list(q)) for q in itertools.combinations(X,4))
    dmin = min(dist(p,q) for p,q in itertools.combinations(X,2))
    return cm, qm, dmin

def gp_ok_strict(X, cm_min=1e-6, qm_min=1e-6, d_min=1e-6):
    cm,qm,dmin = gp_margins(X)
    return (cm>cm_min and qm>qm_min and dmin>d_min), (cm,qm,dmin)

def r2sq(X, t):
    """squared circumradius of triple t on points X; None if degenerate."""
    a,b,c = X[t[0]],X[t[1]],X[t[2]]
    A2 = dist(b,c)**2; B2 = dist(c,a)**2; C2 = dist(a,b)**2
    K = cross(sub(b,a),sub(c,a))
    if abs(K) < 1e-13 or A2==0 or B2==0 or C2==0: return None
    return A2*B2*C2/(K*K)   # R^2 = (abc)^2/(16 Area^2) = a2b2c2/K^2

# ---------- canonical variety parameterizations ----------
def sample_spreadB_canon(p0,p1,p2,phi3,phi4):
    """t359 spread-B {012,013,024,134}; F1 radii hold by construction except
    the p4-in-circle(c3) cap, returned as the extra residual."""
    c0 = circumcenter(p0,p1,p2)
    if c0 is None: return None
    R = dist(p0,c0)
    if R < 1e-9: return None
    c1 = (p0[0]+p1[0]-c0[0], p0[1]+p1[1]-c0[1])
    c2_ = (p0[0]+p2[0]-c0[0], p0[1]+p2[1]-c0[1])
    p3 = (c1[0]+R*math.cos(phi3), c1[1]+R*math.sin(phi3))
    c3_ = (p1[0]+p3[0]-c1[0], p1[1]+p3[1]-c1[1])
    p4 = (c2_[0]+R*math.cos(phi4), c2_[1]+R*math.sin(phi4))
    X = [p0,p1,p2,p3,p4]
    cap = (dist(p4,c3_)**2 - R*R)/max(R*R,1e-300)
    return X, R, cap

def circle_circle_intpts(c2_,c3_,R):
    d = dist(c2_,c3_)
    if d < 1e-12 or d > 2*R: return []
    m = ((c2_[0]+c3_[0])/2,(c2_[1]+c3_[1])/2)
    h2 = R*R-(d/2)**2
    if h2 < 0: return []
    h = math.sqrt(h2)
    ux,uy = (c3_[0]-c2_[0])/d,(c3_[1]-c2_[1])/d
    px,py = -uy,ux
    return [(m[0]+h*px, m[1]+h*py),(m[0]-h*px, m[1]-h*py)]

SB_CANON = [[0,1,2],[0,1,3],[0,2,4],[1,3,4]]
O4_CANON = [[0,1,2],[0,1,3],[0,2,4],[0,3,4]]   # = t358 control set

def sample_orbit4_canon(rr, th, au, av, aw):
    c = (rr*math.cos(th), rr*math.sin(th))   # |c| = rr: circle through origin
    def onc(a): return (c[0]+rr*math.cos(a), c[1]+rr*math.sin(a))
    u,v,w = onc(au), onc(av), onc(aw)
    X = [(0.,0.), u, v, sub(u,w), sub(v,w)]
    return X, rr

# ---------- relabeling search ----------
def find_sigma(canon_fam, target_fam):
    """permutation s of range(5) with sorted([s[t] for t in cf]) == target for all."""
    tgt = sorted(sorted(t) for t in target_fam)
    for s in itertools.permutations(range(5)):
        mapped = sorted(sorted(s[i] for i in t) for t in canon_fam)
        if mapped == tgt: return s
    return None

def apply_sigma(X, s):
    """X in canonical labels -> X' with X'[s[i]] = X[i]."""
    Y = [None]*5
    for i,p in enumerate(X): Y[s[i]] = p
    return Y

# ---------- residual builders ----------
def f2_ratio_residuals(X, F2):
    r0 = r2sq(X, F2[0])
    if r0 is None or r0 <= 0: return None
    out = []
    for t in F2[1:]:
        r = r2sq(X, t)
        out.append(None if r is None else r/r0 - 1.0)
    return out

def degenerate_classify(X, tol=1e-7):
    cm,qm,dmin = gp_margins(X)
    flags = []
    if dmin < tol:
        i,j = min(itertools.combinations(range(5),2), key=lambda ij: dist(X[ij[0]],X[ij[1]]))
        flags.append(f"coincide({i},{j})")
    if cm < tol:
        t = min(itertools.combinations(range(5),3), key=lambda t: coll_margin(X[t[0]],X[t[1]],X[t[2]]))
        flags.append(f"collinear{list(t)}")
    if qm < tol:
        for q in itertools.combinations(range(5),4):
            if concyc_margin([X[k] for k in q]) < tol:
                flags.append(f"concyclic{list(q)}"); break
    return flags, (cm,qm,dmin)

# ---------- census driver ----------
def run_pair(tag, F1, F2, kind, n_verify=300, n_starts=400, control=False):
    canon = O4_CANON if kind=="orbit4" else SB_CANON
    s = find_sigma(canon, F1)
    assert s is not None, f"{tag}: no relabeling for F1={F1}"
    F2c = sorted(sorted(s[i] for i in t) for t in F2)  # F2 in canonical labels? NO - keep target labels
    # sample & verify F1 fiber-exactness
    verified = 0; fails = 0
    for _ in range(10*n_verify):
        if verified >= n_verify - 50: break
        if kind=="orbit4":
            rr = random.uniform(0.5,3.0); th = random.uniform(0,2*math.pi)
            Xc,R = sample_orbit4_canon(rr,th,*[random.uniform(0,2*math.pi) for _ in range(3)])
        else:
            # verification samples p4 from circle(c2) CAP circle(c3) so the
            # full fiber holds (the cap is the solver's residual, not this)
            p = [ (random.uniform(-2,2), random.uniform(-2,2)) for _ in range(3) ]
            c0 = circumcenter(*p)
            if c0 is None: fails+=1; continue
            R = dist(p[0],c0)
            if R < 1e-9: fails+=1; continue
            c1 = (p[0][0]+p[1][0]-c0[0], p[0][1]+p[1][1]-c0[1])
            c2_ = (p[0][0]+p[2][0]-c0[0], p[0][1]+p[2][1]-c0[1])
            ph3 = random.uniform(0,2*math.pi)
            p3 = (c1[0]+R*math.cos(ph3), c1[1]+R*math.sin(ph3))
            c3_ = (p[1][0]+p3[0]-c1[0], p[1][1]+p3[1]-c1[1])
            ints = circle_circle_intpts(c2_,c3_,R)
            if not ints: fails+=1; continue
            p4 = ints[random.randrange(len(ints))]
            Xc, R = [p[0],p[1],p[2],p3,p4], R
        X = apply_sigma(Xc, s)
        rs = [r2sq(X,t) for t in F1]
        if any(r is None for r in rs): fails+=1; continue
        if max(abs(r-rs[0])/rs[0] for r in rs) < 1e-9: verified+=1
        else: fails+=1
    assert verified >= 250, f"{tag}: variety verification too weak {verified}"

    if control: F2_use = [list(t) for t in F1]   # positive control: F2 := F1
    else:       F2_use = F2

    def unpack(u, kind):
        if kind=="orbit4":
            rr,th,au,av,aw = u
            Xc,R = sample_orbit4_canon(abs(rr),abs(th)%(2*math.pi),abs(au)%(2*math.pi),abs(av)%(2*math.pi),abs(aw)%(2*math.pi))
            return apply_sigma(Xc,s), None
        else:
            p0,p1,p2 = (u[0],u[1]),(u[2],u[3]),(u[4],u[5]); ph3,ph4 = u[6], u[7]
            out = sample_spreadB_canon(p0,p1,p2,ph3,ph4)
            if out is None: return None, None
            X,R,cap = out
            return apply_sigma(X,s), cap

    def resid(u):
        X, cap = unpack(u, kind)
        if X is None: return [1e3]*4
        rs = f2_ratio_residuals(X, F2_use)
        if rs is None or any(v is None for v in rs): return [1e3]*4
        if kind=="spreadB":
            return rs + [cap]
        return rs

    def variety_start():
        """parameters of a FULL variety point (cap satisfied) for spreadB:
        p4 from circle(c2) cap circle(c3), re-expressed as its angle phi4.
        Returns None if no intersection."""
        if kind=="orbit4":
            return [random.uniform(0.5,3.0), random.uniform(0,2*math.pi),
                    random.uniform(0,2*math.pi), random.uniform(0,2*math.pi), random.uniform(0,2*math.pi)]
        for _ in range(40):
            p = [ (random.uniform(-2,2), random.uniform(-2,2)) for _ in range(3) ]
            c0 = circumcenter(*p)
            if c0 is None: continue
            R = dist(p[0],c0)
            if R < 1e-6: continue
            c1 = (p[0][0]+p[1][0]-c0[0], p[0][1]+p[1][1]-c0[1])
            ph3 = random.uniform(0,2*math.pi)
            p3 = (c1[0]+R*math.cos(ph3), c1[1]+R*math.sin(ph3))
            c2_ = (p[0][0]+p[2][0]-c0[0], p[0][1]+p[2][1]-c0[1])
            c3_ = (p[1][0]+p3[0]-c1[0], p[1][1]+p3[1]-c1[1])
            ints = circle_circle_intpts(c2_,c3_,R)
            if not ints: continue
            p4 = ints[random.randrange(len(ints))]
            ph4 = math.atan2(p4[1]-c2_[1], p4[0]-c2_[0])
            return [p[0][0],p[0][1],p[1][0],p[1][1],p[2][0],p[2][1],ph3,ph4]
        return None

    def rand_start():
        if kind=="orbit4":
            return [random.uniform(0.5,3.0), random.uniform(0,2*math.pi),
                    random.uniform(0,2*math.pi), random.uniform(0,2*math.pi), random.uniform(0,2*math.pi)]
        for _ in range(20):
            u = [random.uniform(-2,2), random.uniform(-2,2),
                 random.uniform(-2,2), random.uniform(-2,2),
                 random.uniform(-2,2), random.uniform(-2,2),
                 random.uniform(0,2*math.pi), random.uniform(0,2*math.pi)]
            X, cap = unpack(u, kind)
            if X is None: continue
            if all(v is not None for v in f2_ratio_residuals(X, F2_use)) \
               and all(r is not None for r in [r2sq(X,t) for t in F1]):
                return u
        return None

    conv = 0; gpvalid = 0; same_r = 0; diff_r = 0
    deg_hist = {}; margins_best = []
    witnesses = []
    for k in range(n_starts):
        # half the starts sit on the (perturbed) variety, half are filtered-random
        if control or k % 2 == 0:
            u0 = variety_start()
            if u0 is None: continue
            if not control:
                j = random.randrange(len(u0))
                u0[j] += random.uniform(-0.3,0.3)
        else:
            u0 = rand_start()
            if u0 is None: continue
        try:
            sol = least_squares(resid, u0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
        except Exception:
            continue
        rn = np.max(np.abs(sol.fun)) if sol.fun is not None else 1.0
        if rn > 1e-9: continue
        conv += 1
        X, cap = unpack(sol.x, kind)
        ok, mg = gp_ok_strict(X)
        flags, _ = degenerate_classify(X)
        r1 = None
        rs1 = [r2sq(X,t) for t in F1]
        if all(r is not None for r in rs1): r1 = math.sqrt(rs1[0])
        rs2 = [r2sq(X,t) for t in F2_use]
        r2 = math.sqrt(rs2[0]) if all(r is not None for r in rs2) and rs2[0] else None
        if r1 and r2:
            if abs(r2-r1) <= 1e-7*max(r1,1): same_r += 1
            else: diff_r += 1
        key = tuple(sorted(flags)) if flags else ("GP-OK",)
        deg_hist[";".join(key)] = deg_hist.get(";".join(key),0)+1
        if ok:
            gpvalid += 1
            if len(witnesses) < 5: witnesses.append({"X":[[float(a),float(b)] for a,b in X], "margins":list(mg)})
        margins_best.append(max(mg))
    return {"tag":tag, "kind":kind, "control":control, "F1":F1, "F2":F2_use,
            "sigma":list(s), "verified":verified, "verify_fails":fails,
            "starts":n_starts, "converged":conv, "gp_valid":gpvalid,
            "same_radius":same_r, "diff_radius":diff_r,
            "degeneracy_hist":deg_hist,
            "best_margin_seen": max(margins_best) if margins_best else None,
            "witnesses":witnesses}

def main():
    orb = json.load(open(os.path.join(SCRATCH,"t361_pair_orbits.json")))
    out = {"census":[]}
    # positive controls first (L40)
    o4rep  = orb["orbits_orbit4xspreadB"][0]["rep"]
    sb1rep = orb["orbits_spreadBxspreadB"][0]["rep"]
    out["census"].append(run_pair("CONTROL_o4xF1", o4rep, o4rep, "orbit4", n_starts=120, control=True))
    out["census"].append(run_pair("CONTROL_sbxF1", sb1rep, sb1rep, "spreadB", n_starts=120, control=True))
    for c in out["census"]:
        print(f"{c['tag']}: conv {c['converged']}/{c['starts']} gpvalid {c['gp_valid']} same_r {c['same_radius']} diff_r {c['diff_radius']} hist {c['degeneracy_hist']}")
        assert c["converged"] >= 100 and c["gp_valid"] >= 100, "CONTROL FAILED - harness broken, stop"
    # real pairs
    out["census"].append(run_pair("o4xsB_rep", o4rep, orb["orbits_orbit4xspreadB"][0]["rep2"], "orbit4"))
    for i,o in enumerate(orb["orbits_spreadBxspreadB"]):
        out["census"].append(run_pair(f"sBsB_rep{i}", o["rep"], o["rep2"], "spreadB"))
    for c in out["census"][2:]:
        print(f"{c['tag']}: conv {c['converged']}/{c['starts']} gpvalid {c['gp_valid']} same_r {c['same_radius']} diff_r {c['diff_radius']} hist {c['degeneracy_hist']}")
    json.dump(out, open(os.path.join(SCRATCH,"t361_margin_result.json"),"w"), indent=1)
    print("saved t361_margin_result.json")

if __name__ == "__main__":
    main()
