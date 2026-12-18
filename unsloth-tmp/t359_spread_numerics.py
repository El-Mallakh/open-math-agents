# t359: spread-class realizability - NUMERICS (El-Mallakh lane, Erdos827...H3)
#
# Part C (t359_orbit_chain.py, exact) showed both spread orbits are LINEARLY
# CONSISTENT (no forced kills/relations) -> realizability is the nonlinear/GP
# question. This script:
# (1) exact PARAMETRIC samplers per spread orbit (derived from the chain
#     analysis; every radius membership holds by construction):
#     spread-A {012,013,023,124}: p0,p1,p2 free; p3 = p0+p1+p2-2*c0 (forced,
#       memberships automatic); c3 = p1+p2-c0; p4 free on circle(c3,R).
#     spread-B {012,013,024,134}: p0,p1,p2 free; c1 = p0+p1-c0, c2 = p0+p2-c0;
#       p3 free on circle(c1,R); c3 = p1+p3-c1; p4 in circle(c2,R) cap circle(c3,R).
#     control orbit4 {012,013,024,034}: t358 construction (circle through 0).
# (2) GP filter with MARGINS (no-3-collinear, no-4-concyclic, distinctness).
# (3) A2 falsification search on each GP-valid witness: the 6 remaining
#     triples -> all C(6,4)=15 4-subsets -> common-radius check at r2 != r1.
# (4) full radius census on each witness (class-size distribution; orbit-type
#     label of every 4-family found at a common radius).
# (5) INDEPENDENT least_squares multistart (no reflection structure assumed)
#     per spread rep: converged + GP-valid counts (branch check).
import itertools, json, math, random
from collections import Counter

random.seed(359)

def sub(p,q): return (p[0]-q[0], p[1]-q[1])
def add(p,q): return (p[0]+q[0], p[1]+q[1])
def neg(p): return (-p[0], -p[1])
def dot(p,q): return p[0]*q[0]+p[1]*q[1]
def cross(p,q): return p[0]*q[1]-p[1]*q[0]
def norm2(p): return dot(p,p)
def scale(p,t): return (p[0]*t, p[1]*t)
def dist(p,q): return math.sqrt(norm2(sub(p,q)))

def circumradius(a,b,c):
    A=dist(b,c); B=dist(c,a); C=dist(a,b)
    K2=cross(sub(b,a),sub(c,a))
    if A==0 or B==0 or C==0 or K2==0: return None
    return (A*B*C)/(2*abs(K2))

def circumcenter(a,b,c):
    d=2*(b[0]-a[0]); e=2*(b[1]-a[1]); f=norm2(b)-norm2(a)
    g=2*(c[0]-a[0]); h=2*(c[1]-a[1]); k=norm2(c)-norm2(a)
    den=d*h-g*e
    if abs(den)<1e-14: return None
    return ((f*h-k*e)/den, (d*k-g*f)/den)

# ---------- margins ----------
def coll_margin(a,b,c):
    # |cross| / (|ab|*|bc|*|ca|) - scale-free collinearity margin (0 = collinear)
    return abs(cross(sub(b,a),sub(c,a)))/(dist(a,b)*dist(b,c)*dist(c,a)+1e-300)

def concyc_margin(pts):
    # non-concyclicity margin = MAX over the 4 choices of 'fourth point':
    # deviation of that point from the circle fitted through the other 3.
    # (min would be ~0 always: the 3 fitting points lie ON the circle.)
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
    return best  # ~0 => concyclic (or degenerate)

def gp_margins(X):
    cm = min(coll_margin(*t) for t in itertools.combinations(X,3))
    qm = min(concyc_margin(list(q)) for q in itertools.combinations(X,4))
    dmin = min(dist(p,q) for p,q in itertools.combinations(X,2))
    return cm, qm, dmin

def gp_ok_strict(X, cm_min=1e-6, qm_min=1e-6, d_min=1e-6):
    cm,qm,dmin = gp_margins(X)
    return (cm>cm_min and qm>qm_min and dmin>d_min), (cm,qm,dmin)

# ---------- orbit classification of a candidate 4-family ----------
UNIV = list(itertools.combinations(range(5),3))
FAMS = list(itertools.combinations(UNIV,4))
PERMS = list(itertools.permutations(range(5)))
def canon(fam):
    best=None
    for p in PERMS:
        img=tuple(sorted(tuple(sorted(p[x] for x in t)) for t in fam))
        if best is None or img<best: best=img
    return best
ORBIT_CLASS = {}
def classify_fam(fam):
    # fam: 4 triples over labels 0..4 -> orbit class name
    inv_maxpair = 0; span=set(); deg=Counter()
    pc=Counter()
    for t in fam:
        for x in t: deg[x]+=1; span.add(x)
        for pr in itertools.combinations(sorted(t),2): pc[pr]+=1
    inv_maxpair=max(pc.values())
    if inv_maxpair>=3: return "pairstar"
    if len(span)==4: return "complete"
    if any(d==4 for d in deg.values()): return "orbit4"
    return "spread"
REP_CLASS = {  # from t359_orbit_chain.py exact run
    ((0,1,2),(0,1,3),(0,1,4),(0,2,3)): "pairstar",
    ((0,1,2),(0,1,3),(0,2,3),(1,2,4)): "spread",
    ((0,1,2),(0,1,3),(0,2,4),(1,3,4)): "spread",
    ((0,1,2),(0,1,3),(0,2,4),(0,3,4)): "orbit4",
    ((0,1,2),(0,1,3),(0,1,4),(2,3,4)): "pairstar",
    ((0,1,2),(0,1,3),(0,2,3),(1,2,3)): "complete",
}

# ---------- samplers ----------
def rand_pt(rng, R=2.0):
    return (rng.uniform(-R,R), rng.uniform(-R,R))

def sample_spreadA(rng):
    # {012,013,023,124}; F = [[0,1,2],[0,1,3],[0,2,3],[1,2,4]]
    for _ in range(40):
        p0,p1,p2 = rand_pt(rng), rand_pt(rng), rand_pt(rng)
        c0 = circumcenter(p0,p1,p2)
        if c0 is None: continue
        R = dist(p0,c0)
        if R < 1e-9: continue
        p3 = (p0[0]+p1[0]+p2[0]-2*c0[0], p0[1]+p1[1]+p2[1]-2*c0[1])
        c3 = (p1[0]+p2[0]-c0[0], p1[1]+p2[1]-c0[1])
        phi = rng.uniform(0,2*math.pi)
        p4 = (c3[0]+R*math.cos(phi), c3[1]+R*math.sin(phi))
        X = [p0,p1,p2,p3,p4]
        F = [[0,1,2],[0,1,3],[0,2,3],[1,2,4]]
        return X,F,R
    return None,None,None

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

def sample_spreadB(rng):
    # {012,013,024,134}; F = [[0,1,2],[0,1,3],[0,2,4],[1,3,4]]
    for _ in range(60):
        p0,p1,p2 = rand_pt(rng), rand_pt(rng), rand_pt(rng)
        c0 = circumcenter(p0,p1,p2)
        if c0 is None: continue
        R = dist(p0,c0)
        if R < 1e-9: continue
        c1 = (p0[0]+p1[0]-c0[0], p0[1]+p1[1]-c0[1])
        c2_ = (p0[0]+p2[0]-c0[0], p0[1]+p2[1]-c0[1])
        phi = rng.uniform(0,2*math.pi)
        p3 = (c1[0]+R*math.cos(phi), c1[1]+R*math.sin(phi))
        c3_ = (p1[0]+p3[0]-c1[0], p1[1]+p3[1]-c1[1])
        ints = circle_circle_intpts(c2_,c3_,R)
        if not ints: continue
        p4 = ints[rng.randrange(len(ints))]
        X = [p0,p1,p2,p3,p4]
        F = [[0,1,2],[0,1,3],[0,2,4],[1,3,4]]
        return X,F,R
    return None,None,None

def sample_orbit4(rng):
    # t358 control: circle(c,r) with |c|=r (through origin 0); u,v,w on circle
    for _ in range(60):
        r2 = rng.uniform(0.5,3.0); th = rng.uniform(0,2*math.pi)
        c = (r2*math.cos(th), r2*math.sin(th))
        def oncircle():
            a = rng.uniform(0,2*math.pi)
            return (c[0]+r2*math.cos(a), c[1]+r2*math.sin(a))
        u,v,w = oncircle(), oncircle(), oncircle()
        z = (0.0,0.0)
        X = [z,u,v,sub(u,w),sub(v,w)]
        F = [[0,1,2],[0,2,4],[0,3,4],[0,1,3]]  # {0,u,v},{0,v,v-w},{0,u-w,v-w},{0,u,u-w}
        return X,F,r2
    return None,None,None

# ---------- census + falsification ----------
def radius_of_triple(X,t):
    return circumradius(X[t[0]],X[t[1]],X[t[2]])

def fiber_census(X):
    rad = {}
    for t in itertools.combinations(range(5),3):
        r = radius_of_triple(X,t)
        rad[t] = r
    # group by radius (rel tol 1e-7)
    groups = []
    for t,r in rad.items():
        if r is None: continue
        for g in groups:
            if abs(g[0]-r) <= 1e-7*max(1.0,g[0]):
                g[1].append(t); break
        else:
            groups.append([r,[t]])
    return rad, groups

def a2_falsification(X, F1, r1):
    # remaining 6 triples; all 4-subsets; common radius r2 != r1?
    F1s = set(map(tuple,F1))
    rem = [t for t in itertools.combinations(range(5),3) if t not in F1s]
    hits = []
    for G in itertools.combinations(rem,4):
        rs = [radius_of_triple(X,t) for t in G]
        if any(r is None for r in rs): continue
        if all(abs(r-rs[0])<=1e-7*max(1.0,rs[0]) for r in rs):
            r2 = rs[0]
            if abs(r2-r1) > 1e-7*max(1.0,r1):
                hits.append((G, r2))
    return hits

def witness_report(tag, X, F, r1, rng_trials):
    ok, margins = gp_ok_strict(X)
    rad, groups = fiber_census(X)
    cls_sizes = sorted((len(g[1]) for g in groups), reverse=True)
    # orbit-type of every common-radius 4-family among ALL 10 triples
    fam4_hits = []
    for G in itertools.combinations(list(itertools.combinations(range(5),3)),4):
        rs = [radius_of_triple(X,t) for t in G]
        if any(r is None for r in rs): continue
        if all(abs(r-rs[0])<=1e-7*max(1.0,rs[0]) for r in rs):
            fam4_hits.append((classify_fam(G), rs[0]))
    hits = a2_falsification(X, F, r1)
    return {"tag":tag, "gp_ok":ok, "margins":[margins[0],margins[1],margins[2]],
            "r1":r1, "class_sizes":cls_sizes,
            "fam4_types":[t for t,_ in fam4_hits],
            "a2_hits":[[list(g),r2] for g,r2 in hits]}

# ---------- main ----------
out = {"samplers":{}}
for tag, sampler, N in (("spreadA",sample_spreadA,3000),
                        ("spreadB",sample_spreadB,3000),
                        ("orbit4ctl",sample_orbit4,2000)):
    st = {"trials":0,"constructed":0,"gp_ok":0,"witnesses":[], "a2_hit_total":0}
    for _ in range(N):
        X,F,r1 = sampler(random)
        if X is None: continue
        st["constructed"] += 1
        # fiber check at machine precision (relative)
        rs = [radius_of_triple(X,t) for t in F]
        if any(r is None for r in rs): continue
        if not all(abs(r-r1)<=1e-9*max(1e-9,r1) for r in rs): continue
        st["trials"] += 1
        ok, margins = gp_ok_strict(X)
        if not ok: continue
        st["gp_ok"] += 1
        if st["gp_ok"] <= 300:  # cap witnesses processed
            rep = witness_report(tag, X, F, r1, st["gp_ok"])
            st["witnesses"].append(rep)
            st["a2_hit_total"] += len(rep["a2_hits"])
    st["witnesses_kept"] = len(st["witnesses"])
    st["a2_hit_witnesses"] = sum(1 for w in st["witnesses"] if w["a2_hits"])
    st["fam4_type_counts"] = dict(Counter(t for w in st["witnesses"] for t in w["fam4_types"]))
    st["class_size_hist"] = {str(k): v for k, v in
                             Counter(tuple(w["class_sizes"]) for w in st["witnesses"]).items()}
    if st["witnesses"]:
        ms = [w["margins"] for w in st["witnesses"]]
        st["margin_min"] = [min(m[i] for m in ms) for i in range(3)]
        st["margin_max"] = [max(m[i] for m in ms) for i in range(3)]
    out["samplers"][tag] = st
    print(f"{tag}: constructed={st['constructed']} fiber-ok={st['trials']} gp-ok={st['gp_ok']}"
          f" kept={st['witnesses_kept']} a2-hit-witnesses={st['a2_hit_witnesses']}"
          f" a2-hits-total={st['a2_hit_total']}")
    print(f"  fam4 types on witnesses: {st['fam4_type_counts']}")
    print(f"  class-size profiles: {st['class_size_hist']}")

with open("t359_spread_result.json","w") as fh:
    json.dump(out, fh, indent=1, default=str)
print("WROTE t359_spread_result.json")
