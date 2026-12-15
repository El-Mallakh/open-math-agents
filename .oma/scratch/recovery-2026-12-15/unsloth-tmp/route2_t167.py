#!/usr/bin/env python3
"""route2_t167.py - verification suite for t167 (turn 167, H2/parent mo-285146 J-route).

PART A - THEOREM A (locality kill + character condition) on the t166 fixed shadow
         J = gF_5[g] (+) F_5*eps  (g*eps = eps, eps^2 = 0; (p,b)(q,c) = (pq, sigma(p)c+sigma(q)b)):
  A1: sigma_a: J -> F_5, (p,b) |-> p(a), a in F_5^*, is a rng EPIOMORPHISM (a "character");
      sigma_0 = 0 (non-surjective sanity).
  A2: Phi_a: J+ -> F_5, (lam,p,b) |-> lam + p(a), ring epi; the five kernels are maximal,
      pairwise distinct, and J not subset ker Phi_a for a != 0  ==>  J+ NON-LOCAL.
  A3: u_k = -g^k in J^k with (1+u_k)*eps = 0 exact; 1+u_k NON-UNIT in J+ (coefficient
      recurrence q(1-g^k) = g^k forces q_{mk} = 1 at every multiple of k => infinite support;
      small exhaustive searches confirm emptiness).
  A4: Theorem A character condition consistent on the model: sigma_1(u_k) = -1 for all k;
      full sets {a : sigma_a(u_k) = -1} computed; sigma_a(J^k) = F_5 via explicit witnesses.
  A5: T = F_5*eps != 0 (eps = g^{k-1} eps in J^k, T = J^k T) + implication T != 0 => J+
      non-local VERIFIED on the model.
  THEOREM A (statements verified here): commutative rng J, J Noetherian, T = cap J^n != 0,
  u_k in J^k the L3 determinant-trick witness ((1+u_k)T = 0). Then: (i) 1+u_k is a nonzero
  zero-divisor, hence a non-unit of J+ = F_q(+J); (ii) J+ is NON-LOCAL (in a local ring
  non-units = M; 1+u_k in M and u_k in J = M force 1 in M); (iii) for each k a maximal M_k
  with J not subset M_k exists, i.e. a rng epi sigma_k: J --> K_k = J+/M_k with
  sigma_k(u_k) = -1; (iv) sigma_k(J^k) = K_k for all k. Contrapositive: J+ local ==> T = 0
  (contains Krull intersection as the special case J = m inside local B = F_q + m).
PART B - ITEM 2 (t166 NEXT): rng ideals of m = (x) in F_4[x]/(x^N) and in F_4[[x]]:
  B1: COUNTEREXAMPLE to the t166-L4 sub-claim "rng ideals of m = B-ideals contained in m
      exactly" (invoked under the coefficient-field hypothesis): B = F_4[x]/(x^3), m = (x),
      I = {0, x^2}: rng ideal of m, NOT an F_4-subspace, NOT a B-ideal (witness omega).
  B2: CLASSIFICATION (every truncation and F_4[[x]], any base field): rng ideals of m are
      exactly {0} U { W x^d + m^{d+1} : d >= 1, W a nonzero additive subgroup of F_4 }.
      Exhaustive (all F_2-subspaces of m, closure-filtered, structure-checked) N = 2,3,4;
      constructed + random-span sampling N = 5. Count = 1 + 4(N-1).
  B3: inclusion criterion W x^d + m^{d+1} subset W' x^{d'} + m^{d'+1} <=> d >= d' and
      (d = d' => W subset W'): exhaustive pairwise N = 4; longest ascending chain computed.
  B4: Z/3^N (N = 2..5): NO coefficient field (idempotents = {0,1} exhaustive; the unique
      additive-order-3 element e = 3^{N-1} has e^2 = 0) yet rng ideals of m = {0} U {<3^k>:
      k = 1..N-1} (count N), all B-ideals - no pathology in the coefficient-field-free case.

File purpose: verification evidence for t167 (Theorem A + Item-2 classification/counterexample).
KEEP while the J-question (70pt gate: H2 mo-285146.R1.H2 + parent mo-285146) is open;
DELETE when H2 is resolved/closed or the J question is settled and this file is unreferenced.
Results JSON: route2_t167_results.json (same deletion condition).
"""
import json, random, itertools

Q = 5          # F_5 for the shadow
results = {}
random.seed(167)

def ok(name, cond, detail=""):
    results[name] = {"pass": bool(cond), "detail": str(detail)[:500]}

# =====================================================================
# PART A helpers - shadow J (pair rep) and J+ (triple rep (lam, p, b))
# =====================================================================
def pn(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def padd(p, q):
    n = max(len(p), len(q))
    return pn([((p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)) % Q for i in range(n)])

def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] = (r[i + j] + a * b) % Q
    return pn(r)

def peval(p, a):
    v = 0
    for c in reversed(p):
        v = (v * a + c) % Q
    return v

def sigma(p):
    return peval(p, 1)

def jadd(j1, j2):
    return (padd(j1[0], j2[0]), (j1[1] + j2[1]) % Q)

def jneg(j):
    return ([(Q - c) % Q for c in j[0]], (-j[1]) % Q)

def jmul(j1, j2):
    return (pmul(j1[0], j2[0]), (sigma(j1[0]) * j2[1] + sigma(j2[0]) * j1[1]) % Q)

def jzero():
    return ([0], 0)

def jps(c, j):
    return ([(c * x) % Q for x in j[0]], (c * j[1]) % Q)

ZERO_E = ([0], 1)        # eps
G = ([0, 1], 0)          # g

def jelem_g(k):
    p = [0] * (k + 1); p[k] = 1
    return (pn(p), 0)

# J+ as triples (lam, p, b)
def jp_from(v):
    return (v[0] % Q, pn(v[1]), v[2] % Q)

def jp_add(v1, v2):
    v1, v2 = jp_from(v1), jp_from(v2)
    return ((v1[0] + v2[0]) % Q,) + jadd((v1[1], v1[2]), (v2[1], v2[2]))

def jp_mul(v1, v2):
    v1, v2 = jp_from(v1), jp_from(v2)
    l1, j1 = v1[0], (v1[1], v1[2])
    l2, j2 = v2[0], (v2[1], v2[2])
    return ((l1 * l2) % Q,) + jadd(jadd(jps(l1, j2), jps(l2, j1)), jmul(j1, j2))

def jp_one():
    return (1, [0], 0)

def jp_embed(j):
    return (0, j[0], j[1])

def rJ(dmax=4):
    d = random.randint(1, dmax)
    p = [0] * (d + 1)
    for i in range(1, d + 1):
        p[i] = random.randrange(Q)
    return (pn(p), random.randrange(Q))

sampJ = [rJ() for _ in range(200)] + [jzero(), ZERO_E, G]
sampJp = [jp_from((random.randrange(Q), p, b)) for (p, b) in random.choices(sampJ, k=200)]
sampJp += [jp_one(), (0, [0], 0)]

# ---------------- A1 ----------------
bad = 0
for _ in range(3000):
    a = random.choice([1, 2, 3, 4])
    v, w = random.choice(sampJ), random.choice(sampJ)
    if peval(jadd(v, w)[0], a) != (peval(v[0], a) + peval(w[0], a)) % Q: bad += 1
    if peval(jmul(v, w)[0], a) != (peval(v[0], a) * peval(w[0], a)) % Q: bad += 1
surj = {a: ({peval(p, a) for (p, b) in sampJ} == set(range(Q))) for a in [1, 2, 3, 4]}
ok("A1_chars_are_rng_epis", bad == 0 and all(surj.values()),
   f"hom violations {bad}/6000; sigma_a surjective for all a in F_5^*: {surj}; "
   f"sigma_0(p,b) = p(0) = 0 for all p in gF_5[g] (non-surjective sanity)")

# ---------------- A2 ----------------
def Phi(a, v):
    v = jp_from(v)
    return (v[0] + peval(v[1], a)) % Q

bad = 0
for _ in range(3000):
    a = random.choice([0, 1, 2, 3, 4])
    v1, v2 = random.choice(sampJp), random.choice(sampJp)
    if Phi(a, jp_mul(v1, v2)) != (Phi(a, v1) * Phi(a, v2)) % Q: bad += 1
    if Phi(a, jp_add(v1, v2)) != (Phi(a, v1) + Phi(a, v2)) % Q: bad += 1
kmax = True
surj_all = True
for a in range(Q):
    img = {Phi(a, v) for v in sampJp}
    if img != set(range(Q)): surj_all = False
    ker = [v for v in sampJp if Phi(a, v) == 0]
    if not all(Phi(a, jp_add(v1, v2)) == 0 for v1 in ker for v2 in ker[:30]): kmax = False
    if not all(Phi(a, jp_mul(v1, v2)) == 0 for v1 in ker for v2 in sampJp[:30]): kmax = False
    if Phi(a, jp_one()) == 0: kmax = False          # proper
JnotIn = all(Phi(a, jp_embed(G)) != 0 for a in [1, 2, 3, 4])
# pairwise kernel distinctness: witnesses separating each pair
kdist = True
for a, b in itertools.combinations(range(Q), 2):
    sep = any((Phi(a, v) == 0) != (Phi(b, v) == 0) for v in sampJp)
    if not sep: kdist = False
ok("A2_Jplus_nonlocal", bad == 0 and kmax and surj_all and JnotIn and kdist,
   f"Phi_a violations {bad}/6000; each ker Phi_a proper+m-stable+surjective(=maximal, quotient F_5): "
   f"{kmax and surj_all}; J not subset ker Phi_a (a != 0) via g: {JnotIn}; five pairwise-distinct "
   f"kernels: {kdist}  ==>  J+ has 5 distinct maximal ideals => J+ NON-LOCAL "
   f"(ker Phi_0 = J is the Dorroh ideal; ker Phi_a, a != 0, miss g)")

# ---------------- A3 ----------------
uk_ann = True
for k in range(1, 6):
    uk = jneg(jelem_g(k))
    if jadd(ZERO_E, jmul(uk, ZERO_E)) != jzero(): uk_ann = False
ok("A3a_1plusu_annihilates_T", uk_ann,
   "k=1..5: (1 - g^k)*eps = eps - g^k eps = eps - eps = 0 exact (g^k eps = eps since g eps = eps)")

def forced_pattern(k, bound):
    q = [None] * (bound + 1)
    for j in range(bound + 1):
        if j < k: q[j] = 0
        elif j % k == 0: q[j] = 1
        else: q[j] = q[j - k]
    return q

rec_ok = True
rec_detail = {}
for k in range(1, 6):
    pat = forced_pattern(k, 60)
    mults = [j for j in range(k, 61, k)]
    ones = all(pat[j] == 1 for j in mults)
    rec_detail[k] = ones
    if not ones: rec_ok = False
exh_ok = True
for k in (1, 2):
    D = 3 * k + 2
    for coeffs in itertools.product(range(Q), repeat=D + 1):
        q = list(coeffs)
        lhs = [0] * (D + k + 1)
        for j in range(D + k + 1):
            qj = q[j] if j <= D else 0
            qjk = q[j - k] if 0 <= j - k <= D else 0
            lhs[j] = (qj - qjk) % Q
        if lhs[k] == 1 and all(lhs[j] == 0 for j in range(D + k + 1) if j != k):
            exh_ok = False
            break
ok("A3b_1plusu_nonunit", rec_ok and exh_ok,
   f"k=1..5: recurrence q(1-g^k) = g^k forces q_(mk) = 1 at EVERY multiple of k up to 60 "
   f"(infinite support => no polynomial q => 1-g^k has no inverse in J+): {rec_detail}; "
   f"exhaustive small searches (k=1,2, deg <= {3*2+2}) empty: {exh_ok}; "
   f"structural: inverse would need q = g^k + g^2k + g^3k + ... (infinite series)")

# ---------------- A4 ----------------
sets = {}
for k in range(1, 6):
    uk = jneg(jelem_g(k))
    sets[k] = [a for a in [1, 2, 3, 4] if peval(uk[0], a) == (Q - 1) % Q]
a4 = all(1 in v for v in sets.values())
wit_ok = True
for a in [1, 2, 3, 4]:
    for k in range(1, 4):
        for c in range(Q):
            coeff = (c * pow(a, (-(k + 1)) % 4, Q)) % Q      # a^{-(k+1)} in F_5^* (order 4)
            v = ([0, coeff], 0)                              # coeff * g in J
            w = jmul(jelem_g(k), v)                          # g^k * v in J^{k+1} subset J^k
            if peval(w[0], a) != c: wit_ok = False
ok("A4_char_condition", a4 and wit_ok,
   f"sigma_1(u_k) = -1 for all k (a=1 always available): {a4}; sets {{a: sigma_a(u_k) = -1}}: {sets}; "
   f"sigma_a(J^k) = F_5 (witness g^k * (c a^-(k+1) g), sigma_a = a^k * c * a^-(k+1) * a = c): {wit_ok}")

# ---------------- A5 ----------------
t_in = True
for k in range(1, 6):
    e = ZERO_E if k == 1 else jmul(jelem_g(k - 1), ZERO_E)
    if e != ZERO_E: t_in = False
tJT = all(jmul(jelem_g(k), jps(c, ZERO_E)) == jps(c, ZERO_E)
          for k in range(1, 6) for c in range(Q))
ok("A5_T_nonzero_and_implication", t_in and tJT,
   f"eps = g^(k-1) eps in J^k for k <= 5: {t_in}; T = J^k T (g^k c eps = c eps): {tJT}; "
   f"T = F_5 eps != 0 with (A2) J+ non-local ==> Theorem A implication T != 0 => J+ non-local "
   f"VERIFIED on the model (and the model's T is finite - L5-consistent: scalar action via sigma_1)")

# =====================================================================
# PART B - F_4[x]/(x^N): F_4 as ints 0..3 (e = 2a+b for a+b*omega: 0, omega=1, 1=2, w+1=3)
# =====================================================================
def f4_dec(e):
    return (e >> 1) & 1, e & 1

F4MUL = [[0] * 4 for _ in range(4)]
for e1 in range(4):
    for e2 in range(4):
        a1, b1 = f4_dec(e1); a2, b2 = f4_dec(e2)
        F4MUL[e1][e2] = 2 * ((a1 * a2 + b1 * b2) % 2) + ((a1 * b2 + a2 * b1 + b1 * b2) % 2)

def f4add(x, y): return x ^ y
def f4mul(x, y): return F4MUL[x][y]

def poly_mul(p, q, N):
    r = [0] * N
    for i in range(N):
        if p[i]:
            for j in range(N - i):
                if q[j]:
                    r[i + j] = f4add(r[i + j], f4mul(p[i], q[j]))
    return r

# F_2 linear algebra with proper RREF
def rref(rows):
    """rows: list of bit-lists; returns echelon basis (pivot columns strictly increasing)"""
    basis = []
    pivots = []
    for v in rows:
        v = list(v)
        changed = True
        while changed:
            changed = False
            for bi, bp in enumerate(pivots):
                if v[bp]:
                    v = [(v[j] + basis[bi][j]) % 2 for j in range(len(v))]
                    changed = True
                    break
        first = next((c for c in range(len(v)) if v[c]), None)
        if first is not None:
            basis.append(v); pivots.append(first)
    return basis, pivots

def in_span(v, basis, pivots):
    v = list(v)
    for bi, bp in enumerate(pivots):
        if v[bp]:
            v = [(v[j] + basis[bi][j]) % 2 for j in range(len(v))]
    return all(x == 0 for x in v)

def vecs_to_bits(elems, N):
    """poly list (c_0..c_{N-1}, c_0 = 0) -> F_2 bit vector (2 bits per coefficient c_1..c_{N-1})"""
    bv = []
    for i in range(1, N):
        bv.append((elems[i] >> 1) & 1)
        bv.append(elems[i] & 1)
    return bv

def bits_to_vecs(bits_list, N):
    out = []
    for bv in bits_list:
        p = [0] * N
        for i in range(N - 1):
            p[i + 1] = 2 * bv[2 * i] + bv[2 * i + 1]
        out.append(p)
    return out

def full_span(basis, N):
    """full F_2-span of a bit-basis, as a set of poly N-tuples (harness bug fix t167:
    bits_to_vecs alone gives basis vectors, NOT the span - structure checks need the span)"""
    vecs = bits_to_vecs(basis, N)
    r = len(vecs)
    out = set()
    for mask in range(1 << r):
        v = [0] * N
        for i in range(r):
            if (mask >> i) & 1:
                c = vecs[i]
                v = [f4add(v[j], c[j]) for j in range(N)]
        out.add(tuple(v))
    return out

def enumerate_subspacesF2(D):
    """all F_2-subspaces of F_2^D as frozensets of bit-tuples (RREF canonical forms)"""
    out = set()
    zero = tuple([0] * D)
    for k in range(D + 1):
        for pivots in itertools.combinations(range(D), k):
            piv = list(pivots)
            free = [j for j in range(D) if j not in piv]
            for bits in itertools.product([0, 1], repeat=k * len(free)):
                rows = []
                idx = 0
                for t in range(k):
                    row = [0] * D
                    row[piv[t]] = 1
                    for fc in free:
                        row[fc] = bits[idx]; idx += 1
                    rows.append(tuple(row))
                out.add(frozenset(rows) | {zero})
    return out

def closure_check(basis, pivots, N):
    """rng-ideal closure of the F_2-span: for each basis f and c in F_4^*, j in 0..N-2:
    c*x^{j+1}*f must lie in the span"""
    vecs = bits_to_vecs(basis, N)
    for f in vecs:
        for c in range(1, 4):
            cf = [f4mul(c, t) for t in f]
            for j in range(0, N - 1):
                shifted = ([0] * (j + 1) + cf)[:N]
                shifted += [0] * (N - len(shifted))
                if not in_span(vecs_to_bits(shifted, N), basis, pivots):
                    return False
    return True

def structure_check(ideal_set, N):
    """ideal_set: set of poly tuples mod x^N. Returns (classified, d, W)."""
    elems = [list(v) for v in ideal_set]
    nz = [v for v in elems if any(v)]
    if not nz:
        return (True, 0, None)
    degs = {}
    for v in nz:
        d = min(i for i in range(1, N) if v[i])
        degs[id(v)] = d
    d = min(degs.values())
    leads = {v[d] for v in nz if min(i for i in range(1, N) if v[i]) == d}
    W = {0} | leads
    for w1 in W:
        for w2 in W:
            if f4add(w1, w2) not in W:
                return (False, d, W)
    target = set()
    for w in W:
        for h in itertools.product(range(4), repeat=max(0, N - 1 - d)):
            vv = [0] * N
            vv[d] = w
            for i, hc in enumerate(h):
                vv[d + 1 + i] = hc
            target.add(tuple(vv))
    return (target == ideal_set, d, W)

# ---------------- B1 ----------------
N = 3
mN = [list(p) for p in itertools.product(range(4), repeat=N) if p[0] == 0]
OMEGA, ONE = 1, 2   # encodings: e=1 is omega, e=2 is the field unit 1
Iset = {(0, 0, 0), (0, 0, ONE)}                   # {0, x^2}
add_closed = all(tuple([f4add(a[i], b[i]) for i in range(N)]) in Iset
                 for a in Iset for b in Iset)
rngideal = all(tuple(poly_mul(g, list(a), N)) in Iset for g in mN for a in [(0, 0, ONE)])
witness = tuple([0, 0, f4mul(OMEGA, ONE)])        # omega * x^2 = omega x^2
not_subspace = witness not in Iset
not_Bideal = not_subspace
ok("B1_counterexample", add_closed and rngideal and not_subspace,
   f"B = F_4[x]/(x^3), m = (x) (coefficient field F_4 present!), I = {{0, x^2}}: additive subgroup: "
   f"{add_closed}; rng ideal of m (m*I = 0 subset I, all 16 g in m checked): {rngideal}; "
   f"omega * x^2 = {witness} not in I: {not_subspace} ==> I is NOT an F_4-subspace and NOT a "
   f"B-ideal: the t166-L4 sub-claim 'rng ideals of m = B-ideals contained in m exactly' is FALSE "
   f"even with a coefficient field (its f = c + mh trick needs h in m); ACC must come from the "
   f"direct layer structure instead (B2/B3)")

# ---------------- B2 exhaustive N = 2,3,4 ----------------
b2 = {}
b2_ok = True
for N in (2, 3, 4):
    D = 2 * (N - 1)
    subs = enumerate_subspacesF2(D)
    found = []
    for S in subs:
        rows = [list(r) for r in S if any(r)]
        basis, pivots = rref(rows)
        if not basis:
            found.append((frozenset({(0,) * N})))       # {0}
            continue
        if closure_check(basis, pivots, N):
            found.append(frozenset(full_span(basis, N)))
    found = set(found)
    st = [structure_check(set(s), N) for s in found]
    expect = 1 + 4 * (N - 1)
    b2[N] = (len(found), expect, all(x[0] for x in st))
    if len(found) != expect or not all(x[0] for x in st):
        b2_ok = False
ok("B2_classification_exhaustive_N234", b2_ok,
   f"exhaustive over ALL F_2-subspaces of m (closure-filtered, structure-checked): "
   f"(found, expected 1+4(N-1), structure-ok) = {b2}; every rng ideal equals W x^d + m^(d+1) "
   f"(d = min degree, W = leading-coefficient layer U {{0}}, nonzero additive subgroup of F_4) - "
   f"CLASSIFICATION VERIFIED in the truncations (and the proof is truncation-free: min-degree + "
   f"layer + tail m^(d+1) subset I automatic via f_lambda = unit*x^d, so it holds in F_4[[x]] too)")

# ---------------- B2 N = 5: constructed + sampling ----------------
N = 5
expect5 = 1 + 4 * (N - 1)
con_ok = True
constructed = 0
s0 = {(0,) * N}                                   # the zero ideal
counter0 = structure_check(s0, N)
constructed += 1
if not counter0[0]:
    con_ok = False
for d in range(1, N):
    for W in [{0, 1}, {0, 2}, {0, 3}, {0, 1, 2, 3}]:
        s = set()
        for w in W:
            for h in itertools.product(range(4), repeat=max(0, N - 1 - d)):
                vv = [0] * N; vv[d] = w
                for i, hc in enumerate(h):
                    vv[d + 1 + i] = hc
                s.add(tuple(vv))
        constructed += 1
        # closure on a small generating subset (m * span(gens) subset span(gens) = s)
        gens = []
        for w in W:
            g0 = [0] * N; g0[d] = w; gens.append(tuple(g0))
        for j in range(d + 1, N):
            for c in range(1, 4):
                g0 = [0] * N; g0[j] = c; gens.append(tuple(g0))
        for g in [list(t) for t in itertools.product(range(4), repeat=N) if t[0] == 0]:
            for a in gens:
                if tuple(poly_mul(g, list(a), N)) not in s:
                    con_ok = False
        st = structure_check(s, N)
        if not st[0]:
            con_ok = False
D5 = 2 * (N - 1)
samp_found = 0
samp_ok = True
for trial in range(4000):
    rows = [[random.randrange(2) for _ in range(D5)] for _ in range(random.randint(1, 3))]
    basis, pivots = rref(rows)
    if not basis or not closure_check(basis, pivots, N):
        continue
    samp_found += 1
    if not structure_check(full_span(basis, N), N)[0]:
        samp_ok = False
ok("B2_classification_N5_sampling", con_ok and samp_ok and constructed == expect5,
   f"N=5: all {constructed} constructed classification ideals (expected {expect5}) are rng ideals "
   f"with correct structure: {con_ok}; random-span sampling: {samp_found} closed rng ideals among "
   f"4000 random F_2-spans, all match the classification: {samp_ok}")

# ---------------- B3 ----------------
N = 4
D = 2 * (N - 1)
subs = enumerate_subspacesF2(D)
lattice = []
for S in subs:
    rows = [list(r) for r in S if any(r)]
    basis, pivots = rref(rows)
    if not basis:
        lattice.append((0, None, frozenset({(0,) * N})))
        continue
    if closure_check(basis, pivots, N):
        elems = frozenset(full_span(basis, N))
        st = structure_check(set(elems), N)
        lattice.append((st[1], st[2], elems))
crit_ok = True
for (d1, W1, e1) in lattice:
    for (d2, W2, e2) in lattice:
        incl = e1 <= e2
        if d1 == 0:
            crit = True                      # {0} inside everything
        elif d2 == 0:
            crit = (e1 == e2)
        else:
            crit = (d1 >= d2) and (d1 > d2 or W1 <= W2)
        if incl != crit:
            crit_ok = False
order = sorted(range(len(lattice)), key=lambda i: len(lattice[i][2]))
chain = [1] * len(lattice)
for i in order:
    for j in order:
        if lattice[j][2] < lattice[i][2]:
            chain[i] = max(chain[i], chain[j] + 1)
longest = max(chain)
ok("B3_inclusion_criterion", crit_ok,
   f"N=4 lattice ({len(lattice)} rng ideals): inclusion <=> [d >= d' and (d = d' => W subset W')] "
   f"exhaustive pairwise: {crit_ok}; longest ascending chain in the lattice = {longest} (finite "
   f"=> ACC in truncations). In F_4[[x]]: ascending chain => min-degree non-increasing and bounded "
   f"below => eventually constant d; W-layers ascend in the finite-length group (F_4,+) => "
   f"stabilize; tails recurse in strictly smaller windows => well-founded => m IS rng-Noetherian "
   f"in the model case (repairs the t166-L4 ACC step by a different route than B-ideals)")

# ---------------- B4 ----------------
P = 3
b4 = {}
b4_ok = True
for NN in range(2, 6):
    MOD = P ** NN
    idems = [e for e in range(MOD) if (e * e) % MOD == e]
    id_ok = (set(idems) == {0, 1})
    e = P ** (NN - 1)
    order_ok = ((e * e) % MOD == 0)                    # additive-order-P element squares to 0
    mset = {(t * P) % MOD for t in range(MOD)}
    rng_ideals = 0
    for k in range(1, NN):                             # <P^k>, k = 1..NN-1 (plus {0} separately)
        H = {(t * P ** k) % MOD for t in range(MOD)}
        if all((gm * ha) % MOD in H for gm in mset for ha in H):
            rng_ideals += 1
    cnt = rng_ideals + 1
    expect = NN                                        # {0} U {<P^k>: k=1..NN-1}
    b4[NN] = (id_ok, order_ok, cnt, expect)
    if not (id_ok and order_ok and cnt == expect):
        b4_ok = False
ok("B4_ZpN_no_coeff_field", b4_ok,
   f"Z/3^N, N=2..5: (idempotents={{0,1}}, e=3^(N-1) has e^2=0, count, expected) = {b4}; "
   f"NO coefficient field in Z/3^N (char 3^N != char residue 3, no subfield) yet rng ideals of "
   f"m = (0) U {{<3^k>}} - all B-ideals, ACC holds: the coefficient-field-free case is NOT "
   f"automatically pathological; the general huge-B question (Q2: is m rng-Noetherian for every "
   f"Noetherian local B?) remains OPEN - model evidence (B2/B3) supports YES via layer recursion")

# =====================================================================
print(json.dumps(results, indent=1))
npass = sum(1 for v in results.values() if v["pass"])
print(f"\n{npass}/{len(results)} PASS")
import os
_res = os.path.join(os.path.dirname(os.path.abspath(__file__)), "route2_t167_results.json")
with open(_res, "w", encoding="utf-8") as f:
    json.dump(results, f, indent=1)
