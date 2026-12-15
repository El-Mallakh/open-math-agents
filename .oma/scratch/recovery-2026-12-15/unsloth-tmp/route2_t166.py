#!/usr/bin/env python3
"""route2_t166.py - verification suite for the t166 J-existence attack (70pt gate).

Object: fixed infinite shadow  J = P (+) F_5*eps,  P = g*F_5[g] (rng, no identity),
        g*eps = eps, eps^2 = 0.  Element j = (p, b): p = poly in F_5[g] with p[0]=0,
        b in F_5.  Mult: (p1,b1)(p2,b2) = (p1 p2, sigma(p1) b2 + sigma(p2) b1),
        sigma(p) = p(1) = sum of coeffs (ring hom J -> F_5 on the P-part).
Checks (t166 theory): C1 ring axioms; C2 clause (2) J = G+JG exact witnesses (G = F_5 g);
C3/C4 no idempotents / no j^2=-j (exhaustive deg<=2); C5 eps in J^k all k (T != 0);
C6 T = JT; C7 determinant-trick witness u=-g: (1+u)T=0 and 1-g NOT a unit in J+ = F_5(+J);
C8 tau: J->F_5 ring hom + J-action on T factors through tau (L5 applies => T finite, consistent);
C9 L5 kill mechanism: scalar-action shadow K = P (+) F_5^2: every F_5-subspace of T is an
   ideal => huge T breaks ACC => not Noetherian (KILL of scalar-action family);
C10 Dorroh J+ = F_5(+J) connected: idempotents exactly {(0,0),(1,0)} (exhaustive samples);
C11 L1 mechanism: J*G^k subset J^{k+1}; J = W_n + J*G^n exact witnesses (J/JG^n finite-dim);
C12 P = gF_5[g] Noetherian mechanism: g-stable subspaces are F_5[g]-stable (rng ideals = (g^k)).

File purpose: verification evidence for t166 lemmas. DELETE when H2 (mo-285146.R1.H2, 23pt)
is resolved/closed, or when the J question is settled (realization or kill) and this shadow
is unreferenced. Results JSON: route2_t166_results.json (same condition).
"""
import json, random, itertools
Q = 5
random.seed(166)
results = {}

def pn(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p

def pdeg(p):
    d = len(p)-1
    while d > 0 and p[d] == 0: d -= 1
    return d

def pmul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i+j] = (r[i+j]+a*b) % Q
    return pn(r)

def padd(p, q):
    n = max(len(p), len(q))
    return pn([((p[i] if i < len(p) else 0)+(q[i] if i < len(q) else 0)) % Q for i in range(n)])

def pscalar(c, p): return pn([(c*x) % Q for x in p])
def sigma(p): return sum(p) % Q          # p(1)

def jadd(j1, j2): return (padd(j1[0], j2[0]), (j1[1]+j2[1]) % Q)
def jneg(j): return (pscalar(-1, j[0]), (-j[1]) % Q)
def jmul(j1, j2): return (pmul(j1[0], j2[0]), (sigma(j1[0])*j2[1] + sigma(j2[0])*j1[1]) % Q)
def jzero(): return ([0], 0)
def jpscalar(c, j): return (pscalar(c, j[0]), (c*j[1]) % Q)

ZERO_E = ([0], 1)          # eps  (FIX t166: was (jzero(),1) - double-nested; harness bug #2 caught)
G = ([0, 1], 0)                # g

def pg(k):
    p = [0]*(k+1); p[k] = 1; return p
def jelem_g(k): return (pg(k), 0)

def ok(name, cond, detail=""):
    results[name] = {"pass": bool(cond), "detail": str(detail)[:300]}

def rpoly(dmax):
    while True:
        d = random.randint(1, dmax); p = [0]*(d+1); p[0] = 0
        for i in range(1, d+1): p[i] = random.randrange(Q)
        if any(p): return pn(p)

samp = [(rpoly(4), random.randrange(Q)) for _ in range(300)] + [([0], 0), ZERO_E, G]   # FIX t166 bug #3: (jzero(),0) was double-nested

# ---------- C1: ring axioms ----------
bad = 0
for _ in range(1500):
    a, b, c = [random.choice(samp) for _ in range(3)]
    if jmul(jmul(a, b), c) != jmul(a, jmul(b, c)): bad += 1
ok("C1_assoc", bad == 0, f"violations={bad}/1500")
bad = 0
for _ in range(2000):
    a, b = [random.choice(samp) for _ in range(2)]
    if jmul(a, b) != jmul(b, a): bad += 1
ok("C1_comm", bad == 0, f"violations={bad}/2000")
bad = 0
for _ in range(1500):
    a, b, c = [random.choice(samp) for _ in range(3)]
    if jmul(jadd(a, b), c) != jadd(jmul(a, c), jmul(b, c)): bad += 1
ok("C1_dist", bad == 0, f"violations={bad}/1500")
bad = 0
for a in samp[:200]:
    if jadd(a, jneg(a)) != jzero(): bad += 1
ok("C1_addgroup", bad == 0, f"violations={bad}/200")

# ---------- C2: clause (2)  J = G + J*G (exact witnesses) ----------
# (p,b) = a1*(g,0) + (h,b)*(g,0),  p = a1*g + g*h, h = (p - a1 g)/g in gF_5[g]; (h,b)*g = (hg, b)
bad = 0
for (p, b) in samp:
    a1 = p[1] if len(p) > 1 else 0
    rest = pn(list(p))
    if len(rest) > 1: rest[1] = 0                           # p - a1*g  (in g^2 F_5[g])   FIX bug #7 (index guard)
    h = rest[1:] if len(rest) > 1 else [0]                  # rest = g*h, h in gF_5[g]
    w1 = jpscalar(a1, G)                                     # a1*g in G
    w2 = jmul((h, b), G)                                     # (h,b)*g = (h g, b)
    if jadd(w1, w2) != (pn(p), b): bad += 1
ok("C2_JeqGplusJG", bad == 0, f"decomposition failures={bad}/{len(samp)}")

# ---------- C3/C4: no idempotents, no j^2=-j (exhaustive deg<=2) ----------
exh = [(pn([0, a, b]), c) for a in range(Q) for b in range(Q) for c in range(Q)]
badI = [j for j in exh if jmul(j, j) == j and j != jzero()]
badN = [j for j in exh if jmul(j, j) == jneg(j) and j != jzero()]
ok("C3_no_idempotents", len(badI) == 0, f"nonzero idempotents={len(badI)} (exhaustive {len(exh)} elems)")
ok("C4_no_neg_idempotents", len(badN) == 0, f"nonzero j^2=-j={len(badN)} (exhaustive)")

# ---------- C5: T-witness eps in J^k all k ----------
bad = 0
for k in range(2, 8):
    w = jmul(jelem_g(k-1), ZERO_E)      # g^{k-1} * eps = eps (sigma(g^{k-1}) = 1)
    if w != ZERO_E: bad += 1
ok("C5_eps_in_all_Jk", bad == 0, f"witness failures={bad} (eps = g^(k-1)*eps exact => T superset F_5 eps != 0)")

# ---------- C6: T = J*T ----------
JT = [jmul(j, ZERO_E) for j in samp]   # FIX bug #8: set of (list,int) unhashable -> list
lines = [([0], c) for c in range(Q)]   # FIX bug #4
ok("C6_TeqJT", all(any(x == l for l in lines) for x in JT) and any(x == ZERO_E for x in JT),
   f"J*eps = F_5*eps (sigma surjective), eps attained; distinct products={len(JT)}")

# ---------- C7: determinant-trick witness + 1-g nonunit ----------
u = jneg(G)
lhs = jadd(ZERO_E, jmul(u, ZERO_E))       # eps + (-g)*eps = eps - eps = 0 in J+
ok("C7a_1plusu_annihilates_T", lhs == jzero(), f"(1+u)*eps = {lhs}, u = -g in J")
found = None
for (p, b) in exh:
    v = (p, b)
    prod_j = jadd(jadd(v, jneg(G)), jmul(jneg(G), v))   # (1,-g)(1,v) J-part = v - g - g v
    if prod_j == jzero(): found = (p, b); break
ok("C7b_1-minus-g_nonunit", found is None,
   f"inverse in deg<=2 samples: {found} (structural: would need v = g+g^2+... infinite)")

# ---------- C8: tau ring hom + action on T factors through tau ----------
bad = 0
for _ in range(2000):
    a, b = [random.choice(samp) for _ in range(2)]
    if sigma(pmul(a[0], b[0])) != (sigma(a[0])*sigma(b[0])) % Q: bad += 1
ok("C8a_tau_mult", bad == 0, f"sigma multiplicativity violations={bad}/2000")
bad = 0
for j in samp[:300]:
    if jmul(j, ZERO_E) != ([0], sigma(j[0]) % Q): bad += 1   # FIX bug #5
ok("C8b_action_factors_tau", bad == 0,
   f"j*eps = tau(j)*eps failures={bad}/300 => L5 applies; T = F_5 eps 1-dim finite (consistent)")

# ---------- C9: L5 kill mechanism on scalar-action shadow K = P (+) F_5^2 ----------
def kmul(k1, k2):
    return (pmul(k1[0], k2[0]),
            [(sigma(k1[0])*k2[1][i] + sigma(k2[0])*k1[1][i]) % Q for i in range(2)])
ksamp = [(p, (random.randrange(Q), random.randrange(Q))) for (p, b) in samp[:150]]
vecs = [(a, b) for a in range(Q) for b in range(Q)]
subspaces = set()
for r in range(0, 3):
    for combo in itertools.combinations(vecs, r):
        S = set()
        for masks in itertools.product(range(Q), repeat=r):
            v = [0, 0]
            for m, vec in zip(masks, combo): v = [(v[i]+m*vec[i]) % Q for i in range(2)]
            S.add(tuple(v))
        subspaces.add(frozenset(S))
subspaces = sorted(subspaces, key=len)
bad = 0
for V in subspaces:
    for k1 in ksamp:
        for v in V:
            prod = kmul(k1, ([0], list(v)))   # FIX bug #9: v must be pure T-element (0-poly, v), not (k1[0], v)
            if tuple(prod[1]) not in V: bad += 1
ok("C9_L5_scalar_subspaces_are_ideals", bad == 0,
   f"all {len(subspaces)} F_5-subspaces of T=F_5^2 are K-ideals (violations={bad}) => huge T breaks ACC => not Noetherian: KILL")

# ---------- C10: Dorroh J+ = F_5 (+) J connected ----------
def dorprod(z1, z2):
    c = (z1[0]*z2[0]) % Q
    jp = jadd(jpscalar(z1[0], z2[1]), jpscalar(z2[0], z1[1]))
    return (c, jadd(jp, jmul(z1[1], z2[1])))
bad = 0; ids = []
for c in range(Q):
    for j in exh:
        z = (c, j)
        if dorprod(z, z) == z:
            ids.append((c, j))
            if not (c in (0, 1) and j == jzero()): bad += 1
ok("C10_dorroh_connected", bad == 0,
   f"idempotents of F5(+J): only (0,0),(1,0) among samples; found {len(ids)}")
# proper ideals of F_5(+J) sit inside J: (c,j) c!=0 generates (1, c^-1 j)
bad = 0
for c in range(1, Q):
    for j in exh[:60]:
        w = dorprod((c, j), (pow(c, -1, Q), jzero()))
        if w[0] != 1: bad += 1
ok("C10b_dorroh_ideals_in_J", bad == 0, f"(c,j)*(c^-1,0) = (1,*) failures={bad} => Noetherianity of F_5(+J) <=> rng-ACC of J")

# ---------- C11: L1 mechanism ----------
bad = 0
for k in range(1, 5):
    gk = jelem_g(k)
    for j in samp[:200]:
        w = jmul(j, gk)          # (p,b)*g^k = (p g^k, b): P-part in g^{k+1}F_5[g]; eps-part in J^{k+1} (C5)
        q = w[0]
        if any(q[:k+1]): bad += 1
ok("C11a_JGk_subset_Jk1", bad == 0, f"P-part of J*G^k in g^(k+1)F_5[g] failures={bad} => JG^k subset J^(k+1)")
bad = 0
for n in range(1, 5):
    for (p, b) in samp[:200]:
        low = [0]*n
        for i in range(1, min(n, len(p))): low[i] = p[i]           # p_{<n} in W_n = span{g..g^n}
        high = [0]*len(p)
        for i in range(n, len(p)): high[i] = p[i]                  # p_{>=n}
        hh = pn(high[n:]) if len(high) > n else [0]                # p_{>=n} = g^n * hh
        part2 = jadd(jmul((hh, 0), jelem_g(n)), jmul(([0], b), jelem_g(n)))   # FIX bug #6
        if jadd((pn(low), 0), part2) != (pn(p), b): bad += 1
ok("C11b_JeqWn_plus_JGn", bad == 0,
   f"decomposition failures={bad} (W_n finite-dim => J/JG^n finite-dim over F_q: L1)")

# ---------- C12: P = gF_5[g] Noetherian mechanism (truncated shadow) ----------
basisV = [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]]   # g..g^4, g^0-first coeffs, mod g^5  FIX bug #10 (old basis had constant 1 + wrong length)
def gstable(W):
    return all([0]+v[:-1] in W for v in W)   # g*v shifts coeffs up; g^5 = 0 drops top
def Fgstable(W):
    for v in W:
        for k in range(1, 5):
            w = pmul(pg(k), v)
            w = (w + [0]*5)[:5]          # FIX bug #11: pad to length 5 (pn strips trailing zeros)
            if w not in W: return False   # g^k*v mod g^5
    return True
bad = 0; trials = 0
vecs4 = [tuple(v) for v in basisV]
for _ in range(400):
    r = random.randint(1, 3)
    combo = random.sample(vecs4, r)
    S = set()
    for masks in itertools.product(range(Q), repeat=r):
        v = [0, 0, 0, 0, 0]
        for m, vec in zip(masks, combo): v = [(v[i]+m*vec[i]) % Q for i in range(5)]
        S.add(tuple(v))
    W = [list(x) for x in S]
    trials += 1
    if gstable(W) and not Fgstable(W): bad += 1
ok("C12_P_noeth_mechanism", bad == 0,
   f"g-stable but NOT F_5[g]-stable subspaces: {bad}/{trials} => rng ideals of gF_5[g] = F_5[g]-submodules = (g^k)-type: ACC")

passed = sum(1 for v in results.values() if v["pass"]); total = len(results)
print(f"{passed}/{total} PASS")
for k, v in results.items():
    print(("PASS" if v["pass"] else "FAIL"), k, "|", v["detail"][:150])
import pathlib
pathlib.Path(__file__).with_name("route2_t166_results.json").write_text(
    json.dumps({"turn": 166, "passed": passed, "total": total, "checks": results}, indent=1))
print("saved route2_t166_results.json")
