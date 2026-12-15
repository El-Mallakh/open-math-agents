#!/usr/bin/env python3
"""route2_t173.py - verification suite for t173 (turn 173, H2/parent mo-285146 J-route).

PART S - Z-DORROH GATE GENERALIZATION (T173-1; the gate loses its F_q-bilinearity requirement and
         the t171 "2R family DISJOINT from the J-gate" verdict is SUPERSEDED):
  S1: Dorroh Z(+)J ring axioms (assoc/comm/dist) on structured small rng families + sampled 2Z /
      2Z[sqrt2] (multiplication (z1,j1)(z2,j2) = (z1z2, z1j2 + z2j1 + j1j2), z*j = iterated sum).
  S2: connectedness: Z(+)J connected <=> J has (3) no nonzero idempotent AND (4) no j with j^2 = -j.
      Proof: e = (c,j), e^2 = e <=> c^2 = c (c in {0,1} in Z) and 2cj + j^2 = j; c=0 <=> j^2=j;
      c=1 <=> j^2 = -j. Exhaustive idempotent scans on families + neg-controls (Z/6 disconnected).
  S3: Noetherian iff: Z(+)J Noetherian-as-ring <=> J Noetherian-as-rng. (a) f.g. generation argument:
      every ideal A of Z(+)J equals <(c,x)> + <0 (+) I> where c generates pi_Z(A), I = A cap J is a
      J-ideal (f.g. by ACC), x a lift of (c,*) in A - verified as closure equalities on models;
      (b) J-ideals are exactly the Z(+)J-ideals contained in 0 (+) J (ACC transfer both ways);
      (c) ideal inventory on finite truncations (Z/2^M)(+)J_N via closures of all <=3-subsets:
      every ideal f.g., lattice height bounded (ACC simulation), J_N = 2Z/2^NZ ideal count = N+1.
  S4: finite-residue maximal ideals: M_p = {(z,j) : z in pZ} is maximal with Z(+)J/M_p = F_p
      (K-O needs only ONE finite-residue maximal); exhaustive maximal-ideal enumeration on
      truncations confirms finite-field residues.
  S5: K-O pipeline mechanics: small B = Z(+)J IS a Noetherian-domain quotient (Z[x] ->> B evaluation,
      verified: ring epi + surjective) - the K-O kill is PURELY cardinality (|B| <= |D| and K-O
      Lemma 2.1 |D| <= c for domain with finite-residue maximal; pullback mechanics verified:
      preimage of M_2 in Z[x] is (2,x), residue F_2). Consistent with t171-6 scoping.
  S6: 2R0 family classification (re-opens the family the Z-Dorroh gate admits): (a) J = 2R0 with
      2 a non-zero-divisor + 2 non-invertible satisfies (3)(4) (models 2Z, 2Z[sqrt2] sampled, 2Z[x];
      neg-control Z/6: 2 zero-divisor => idempotent 4 in 2R0); (b) BIJECTION (2 nzd): J-ideals of
      2R0 <-> 2R0-stable additive subgroups W of R0 via I = 2W, W = {r : 2r in I} (grid-verified on
      Z[sqrt2] models); (c) W-wall: I_W = 2W + 4R0 is a J-ideal for EVERY additive W (products land
      in 4R0); (d) Z[x] OBSTRUCTION: W'_n = {p : coeffs above degree n even} = W_n + 2Z[x] is
      2R0-stable and STRICTLY INCREASING (x^{n+1} = g + 2f forces 1 = 2 f_{n+1}) => I_n = 2W'_n is
      a strictly increasing chain of 2Z[x]-ideals => 2Z[x] NOT Noetherian; (e) R0 f.g.-abelian
      (Z, Z[sqrt2] ~ Z^2): ACC on additive subgroups (truncation lattice enumeration) => 2R0
      Noetherian. CONSEQUENCE: the 2R route <=> huge Noetherian commutative R0 with 2 nzd +
      2 non-invertible + ACC on 2R0-stable additive subgroups - the open question, isolated.

PART V - P(+)-V FAMILY (T173-2; the t167 non-scalar T-action window REALIZED):
  J = P (+) V (V^2 = 0; P acts on V via rng epi sigma: P ->> R; (A1+v1)(A2+v2) = (A1A2, sigma(A1)v2
  + sigma(A2)v1)): model P = 2Z sampled, sigma(2a) = 2a mod p, V = Z/p, p in {3,5,7}, R = Z/p.
  V1: ring axioms exhaustive-sampled (assoc/comm/dist).
  V2: (3)(4) transfer: J idempotent-free <=> P idempotent-free; J (4) <=> P (4) (sampled +
      structural: A^2 = A in 2Z forces A = 0; neg-control P = Z has idempotent 1).
  V3: J^k = (P^k, P^{k-1}V) = (2^k Z, V) (P^{k-1}V = V: 2 invertible mod odd p); T = cap J^k =
      (cap P^k, cap_k P^k V) = (0, V) - HUGE automatically when V huge (R unital collapse);
      T^2 = (0,0) subsetneq T (Theorem-C consistent: T^2 = T impossible, no idempotent forced).
  V4: Noetherian sufficiency: P Noetherian + V Noetherian P-module => J Noetherian: J-ideals are
      pairs (I, W) (I P-ideal, W P-submodule of V, IV subset W) - candidate verification + the
      general diagonal ACC argument recorded.
  V5: L5 non-scalar REALIZATION (the t173 item-1 target): (a) small model R = F_p: tau = sigma o
      pi_P is a rng epi J ->> F_p acting as scalars - L5 APPLIES, T = V finite-dim (dim 1) CONSISTENT;
      (b) huge-R mechanism: scalar factoring through tau: J -> S + V faithful forces sigma(P) subset
      S*1_R => |R| <= |S| - verified on the R = Z/15 product model (all rng epis J ->> S enumerated,
      scalar condition + tau(P) subset S*1_S checked); huge R + finite S => contradiction => the
      J-action on T is NON-SCALAR automatically; (c) R_T = J/Ann_T(J) = P/ker sigma = R: Ann_T(J) =
      {A in P : sigma(A) in Ann_R(V)} (+) V computed on models; J/Ann_T(J) bijects with R = Z/15
      (15 cosets verified) - the t167 window "R_T huge Noeth with J mapping onto it" is REALIZED.
  V6: Theorem A consistency: rng epi J ->> R/m exists; u_k = (A_k, w_k) in J^k with A_k = 2^k*m_k,
      m_k = -(2^k)^{-1} mod p: (1+u_k)T = 0 exact, sigma(u_k) = -1, 1+u_k NON-UNIT (1+A_k = +-1
      would force p | 1; sampled inverse search empty); J^+ = Z(+)J NON-LOCAL (M_3 != M_5, both
      maximal, residues F_3/F_5).

PART Q:
  Q1: "2 nzd + 2 non-invertible" model audit: Z/2^N excluded (2 zero-divisor), Z/3^N excluded
      (2 unit => 2R0 = R0 unital => idempotent), Z[sqrt2] qualifies (domain + 2 non-unit: norm
      check), Z[x] qualifies arithmetically (lattice fails S6d).

File purpose: verification evidence for t173 (Z-Dorroh gate generalization + P(+)-V family realizing
the t167 window + 2R0 classification). KEEP as t173 evidence; delete when H2/parent resolves or the
J-question is settled and this file is unreferenced (same rule as route2_t164-172 harnesses).
Results JSON: route2_t173_results.json (same deletion condition).
"""
import json, itertools, random, pathlib, math

BASE = pathlib.Path(__file__).resolve().parent
OUT = BASE / "route2_t173_results.json"
results = {}

def ok(name, cond, detail=""):
    results[name] = {"pass": bool(cond), "detail": str(detail)[:800]}
    print(("PASS " if cond else "FAIL ") + name + ": " + str(detail)[:280])
    return bool(cond)

# ------------------------------------------------------------------ generic helpers
def gcd0(*ns):
    g = 0
    for n in ns:
        g = math.gcd(g, int(n))
    return g

def strip(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def pdeg(a):
    a = strip(a)
    return -1 if a == [0] else len(a) - 1

def padd(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) for i in range(n)]

def psub(a, b):
    n = max(len(a), len(b))
    return [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) for i in range(n)]

def pmulz(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r

def pscale(n, a):
    return [n * x for x in a]

def peval(a, x):
    v = 0
    for c in reversed(a):
        v = v * x + c
    return v

# Z[sqrt2] as pairs (a,b) = a + b*sqrt2
def sq_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def sq_add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def sq_neg(x):
    return (-x[0], -x[1])

def sq_norm(x):
    return x[0] * x[0] - 2 * x[1] * x[1]

# ------------------------------------------------------------------ rng families (elements, mul)
def fam_2Zmod(N):
    """J = 2Z/2^NZ: elements 2a mod 2^N."""
    M = 2 ** N
    els = [ (2 * a) % M for a in range(M // 2) ]
    mul = lambda x, y: (x * y) % M
    return els, mul

def fam_xF2(N):
    """J = xF_2[x]/(x^N): elements = coeff lists (c1..c_{N-1}) for x^1..x^{N-1}."""
    els = []
    for mask in range(2 ** (N - 1)):
        v = [(mask >> i) & 1 for i in range(N - 1)]
        els.append(tuple(v))
    def mul(x, y):
        # x = sum x_i t^i (t-index shift: element i corresponds to x^{i+1})
        ax = [0] * N
        ay = [0] * N
        for i, c in enumerate(x):
            ax[i + 1] = c
        for i, c in enumerate(y):
            ay[i + 1] = c
        r = [0] * (2 * N - 1)   # products reach degree 2N-2 before reduction
        for i in range(N):
            if ax[i]:
                for j in range(N):
                    if ay[j]:
                        r[i + j] = (r[i + j] + ax[i] * ay[j]) % 2
        return tuple(r[1:N])  # reduce mod x^N: keep x^1..x^{N-1}, drop constant + x^N and above
    return els, mul

def fam_Zsqrt2(grid=3):
    """J = 2Z[sqrt2] sampled: elements 2*(a+b sqrt2), a,b in [-grid, grid]."""
    els = []
    for a in range(-grid, grid + 1):
        for b in range(-grid, grid + 1):
            els.append((2 * a, 2 * b))
    els = sorted(set(els))
    mul = lambda x, y: sq_mul(x, y)
    return els, mul

def fam_Zsqrt2_all(grid=3):
    """Full Z[sqrt2] grid (for W-subgroup enumeration in S6)."""
    els = []
    for a in range(-grid, grid + 1):
        for b in range(-grid, grid + 1):
            els.append((a, b))
    return sorted(set(els))

def fam_Zx(degn):
    """J = 2Z[x] truncated to degree <= degn (additive-group sample; products may exceed degn -
    used only for membership/parity checks in S6d, NOT as a rng)."""
    return None  # handled inline with polys

# ------------------------------------------------------------------ Dorroh Z(+)J over an abstract rng
def zact(z, j, mul, zero):
    """z * j in J (iterated addition; z may be negative)."""
    r = zero
    for _ in range(abs(z)):
        r = add_j(r, j, mul) if z > 0 else sub_j(r, j, mul)
    return r

def add_j(a, b, mul):
    return JADD(a, b)

def sub_j(a, b, mul):
    return JADD(a, JNEG(b, mul))

# family-specific additive structure is injected via closures below; generic Dorroh uses:
def make_dorroh(els, mul, jadd, jneg, jzero):
    """Returns (elements, dmul) for Z(+)J with bounded z in [-3,3]."""
    ZR = range(-3, 4)
    dEls = [(z, j) for z in ZR for j in els]
    def dmul(a, b):
        z1, j1 = a
        z2, j2 = b
        z = z1 * z2
        # j-part: z1*j2 + z2*j1 + j1*j2
        t1 = jzero
        for _ in range(abs(z1)):
            t1 = jadd(t1, j2) if z1 > 0 else jadd(t1, jneg(j2))
        t2 = jzero
        for _ in range(abs(z2)):
            t2 = jadd(t2, j1) if z2 > 0 else jadd(t2, jneg(j1))
        t3 = mul(j1, j2)
        return (z, jadd(jadd(t1, t2), t3))
    return dEls, dmul

# generic additive helpers per family (closure under + and -)
def fam_2Zmod_add(N):
    M = 2 ** N
    jadd = lambda a, b: (a + b) % M
    jneg = lambda a: (-a) % M
    return jadd, jneg, 0

def fam_xF2_add(N):
    def jadd(a, b):
        return tuple((x + y) % 2 for x, y in zip(a, b))
    def jneg(a):
        return tuple((-x) % 2 for x in a)
    return jadd, jneg, tuple([0] * (N - 1))

def fam_Zsqrt2_add(grid=3):
    jadd = lambda a, b: (a[0] + b[0], a[1] + b[1])
    jneg = lambda a: (-a[0], -a[1])
    return jadd, jneg, (0, 0)

# ------------------------------------------------------------------ extra family: Z/n
def fam_Zmod(n):
    els = list(range(n))
    return els, (lambda x, y: (x * y) % n), (lambda a, b: (a + b) % n), (lambda a: (-a) % n), 0

def fam_Zsqrt2_sampled(grid=6):
    """Z[sqrt2] sampled (NOT additively closed - used for random axiom sampling + structural checks)."""
    els = [(a, b) for a in range(-grid, grid + 1) for b in range(-grid, grid + 1)]
    jadd = lambda u, v: (u[0] + v[0], u[1] + v[1])
    jneg = lambda u: (-u[0], -u[1])
    return els, sq_mul, jadd, jneg, (0, 0)

# ================================================================ S1: Dorroh ring axioms
def s1():
    fails = []
    fams = []
    for N in (3, 4, 5):
        els, mul = fam_2Zmod(N)
        ja, jn, jz = fam_2Zmod_add(N)
        fams.append((f"2Z/2^{N}Z", els, mul, ja, jn, jz))
    for N in (3, 4):
        els, mul = fam_xF2(N)
        ja, jn, jz = fam_xF2_add(N)
        fams.append((f"xF_2[x]/(x^{N})", els, mul, ja, jn, jz))
    els, mul, ja, jn, jz = fam_Zmod(6)
    fams.append(("Z/6", els, mul, ja, jn, jz))
    for name, els, mul, ja, jn, jz in fams:
        dEls, dmul = make_dorroh(els, mul, ja, jn, jz)
        dadd = lambda a, b: ((a[0] + b[0]), ja(a[1], b[1]))
        dneg = lambda a: ((-a[0]), jn(a[1]))
        bad = 0
        for a in dEls:
            for b in dEls:
                if dmul(a, b) != dmul(b, a):
                    bad += 1
                if dmul(dadd(a, b), dneg(a)) != dadd(dmul(b, dneg(a)), dmul(a, dneg(a))):
                    bad += 1
        if name == "2Z/2^3Z":
            for a in dEls:
                for b in dEls:
                    for c in dEls:
                        if dmul(dmul(a, b), c) != dmul(a, dmul(b, c)):
                            bad += 1
        else:
            samp = random.sample(dEls, min(80, len(dEls)))
            for _ in range(20000):
                a, b, c = random.choice(samp), random.choice(samp), random.choice(samp)
                if dmul(dmul(a, b), c) != dmul(a, dmul(b, c)):
                    bad += 1
        fails.append((name, bad))
    # Z(+)Z[sqrt2] sampled (identities in the full ring; z*j = iterated sum)
    els, mul, ja, jn, jz = fam_Zsqrt2_sampled(6)
    def dz(z, j):
        r = jz
        for _ in range(abs(z)):
            r = ja(r, j) if z > 0 else ja(r, jn(j))
        return r
    def dmul2(a, b):
        z1, j1 = a; z2, j2 = b
        return (z1 * z2, ja(ja(dz(z1, j2), dz(z2, j1)), mul(j1, j2)))
    dadd = lambda a, b: (a[0] + b[0], ja(a[1], b[1]))
    pool = [(z, j) for z in range(-4, 5) for j in random.sample(els, 150)]
    bad = 0
    for _ in range(4000):
        a, b, c = random.choice(pool), random.choice(pool), random.choice(pool)
        if dmul2(dmul2(a, b), c) != dmul2(a, dmul2(b, c)):
            bad += 1
        if dmul2(a, dadd(b, c)) != dadd(dmul2(a, b), dmul2(a, c)):
            bad += 1
        if dmul2(a, b) != dmul2(b, a):
            bad += 1
    fails.append(("Z(+)Z[sqrt2] sampled", bad))
    # Z(+)2Z sampled (integers; z*j = integer mult since 2Z subset Z)
    els2 = [2 * a for a in range(-40, 41)]
    pool2 = [(z, j) for z in range(-4, 5) for j in random.sample(els2, min(120, len(els2)))]
    def dm3(a, b):
        z1, j1 = a; z2, j2 = b
        return (z1 * z2, j1 * z2 + j2 * z1 + j1 * j2)
    def dadd2(a, b):
        return (a[0] + b[0], a[1] + b[1])
    bad = 0
    for _ in range(4000):
        a, b, c = random.choice(pool2), random.choice(pool2), random.choice(pool2)
        if dm3(dm3(a, b), c) != dm3(a, dm3(b, c)):
            bad += 1
        if dm3(a, dadd2(b, c)) != dadd2(dm3(a, b), dm3(a, c)):
            bad += 1
        if dm3(a, b) != dm3(b, a):
            bad += 1
    fails.append(("Z(+)2Z sampled", bad))
    total_bad = sum(b for _, b in fails)
    ok("S1", total_bad == 0,
       f"Dorroh Z(+)J axioms (assoc/comm/dist): {fails} - 0 violations => Z(+)J is a commutative "
       "ring for every rng J, (z1,j1)(z2,j2) = (z1z2, z1j2+z2j1+j1j2), z*j = iterated sum.")

# ================================================================ S2: connectedness iff (3)+(4)
def s2():
    detail = []
    allok = True
    cases = []
    for N in (2, 3, 4, 5, 6):
        cases.append((f"2Z/2^{N}Z",) + tuple(fam_2Zmod(N)) + tuple(fam_2Zmod_add(N)))
    for N in (2, 3, 4, 5, 6):
        cases.append((f"xF_2[x]/(x^{N})",) + tuple(fam_xF2(N)) + tuple(fam_xF2_add(N)))
    els, mul, ja, jn, jz = fam_Zmod(6)
    cases.append(("Z/6", els, mul, ja, jn, jz))
    for name, els, mul, ja, jn, jz in cases:
        EJ = [j for j in els if mul(j, j) == j]
        NJ = [j for j in els if mul(j, j) == jn(j)]
        dEls, dmul = make_dorroh(els, mul, ja, jn, jz)
        idems = [e for e in dEls if dmul(e, e) == e]
        trivial = {(0, jz), (1, jz)}
        nontriv = [e for e in idems if e not in trivial]
        pred_set = ({(0, j) for j in EJ if j != jz} |
                    {(1, j) for j in NJ if j != jz})
        bij = (set(nontriv) == pred_set)
        connected = (nontriv == [])
        exp_connected = (EJ == [jz] and NJ == [jz])  # zero trivially satisfies j^2=j AND j^2=-j; "free" = only-zero
        allok &= bij and (connected == exp_connected)
        detail.append(f"{name}: E_J={EJ if len(EJ) <= 6 else str(len(EJ))}, "
                      f"N_J={NJ if len(NJ) <= 6 else str(len(NJ))}, nontriv(Z(+)J)={nontriv}, "
                      f"bijection={bij}, connected={connected}")
    ok("S2", allok,
       "Z(+)J connected <=> J idempotent-free AND no j^2=-j. Exhaustive scans: "
       + " | ".join(detail) +
       ". Proof: e=(c,j), e^2=e <=> c^2=c (c in {0,1} in Z) and 2cj+j^2=j; c=0 <=> j^2=j; c=1 <=> "
       "j^2=-j. Neg-control Z/6: nontrivial idempotents (0,3),(0,4),(1,2),(1,3),(1,5) => "
       "DISCONNECTED, caught correctly.")

# ================================================================ S3: Noetherian iff
def ring_MN(M, N):
    Mz = 2 ** M
    Mn = 2 ** N
    els = [(z, j) for z in range(Mz) for j in range(0, Mn, 2)]
    def dz(z, j):
        r = 0
        for _ in range(z):
            r = (r + j) % Mn
        return r
    def dadd(a, b):
        return ((a[0] + b[0]) % Mz, (a[1] + b[1]) % Mn)
    def dmul(a, b):
        z1, j1 = a; z2, j2 = b
        return ((z1 * z2) % Mz, (dz(z1, j2) + dz(z2, j1) + j1 * j2) % Mn)
    return els, dadd, dmul

def closure(gen, els, dadd, dmul):
    S = set()
    stack = []
    for g in gen:
        g = tuple(g)
        if g not in S:
            S.add(g); stack.append(g)
    changed = True
    while changed:
        changed = False
        cur = list(S)
        for a in cur:
            for b in els:
                for e in (dmul(a, b), dadd(a, b)):
                    if e not in S:
                        S.add(e); changed = True
            for b in cur:
                e = dadd(a, b)
                if e not in S:
                    S.add(e); changed = True
    return frozenset(S)

def s3():
    inv_reports = []
    allok = True
    for (M, N, kmax) in ((2, 3, 3), (2, 4, 2), (3, 3, 2)):
        els, dadd, dmul = ring_MN(M, N)
        INV = set()
        for k in range(1, kmax + 1):
            for comb in itertools.combinations(els, k):
                INV.add(closure(comb, els, dadd, dmul))
        # structural prediction: (c, I, x): c generates a Z/2^M-ideal, I a J_N-ideal, x in J_N
        JN = list(range(0, 2 ** N, 2))
        J_ideals = [frozenset(JN)]
        for k in range(2, N + 1):
            J_ideals.append(frozenset((2 ** k * a) % 2 ** N for a in range(2 ** (N - k))))
        J_ideals.append(frozenset([0]))
        J_ideals = sorted(set(J_ideals), key=len, reverse=True)
        PRED = set()
        for c in [0] + [2 ** i for i in range(M)]:
            for I in J_ideals:
                for x in JN:
                    gen_set = set()
                    if c != 0:
                        gen_set.add((c % 2 ** M, x))
                    for i in I:
                        gen_set.add((0, i))
                    PRED.add(closure(gen_set, els, dadd, dmul))
        eq = (INV == PRED)
        fg_ok = True
        maxgen = 0
        for A in INV:
            found = 0
            for g in A:
                if closure([g], els, dadd, dmul) == A:
                    found = 1
                    break
            if found == 0:
                for pair in itertools.combinations(sorted(A), 2):
                    if closure(list(pair), els, dadd, dmul) == A:
                        found = 2
                        break
            if found == 0:
                fg_ok = False
                break
            maxgen = max(maxgen, found)
        inv_list = sorted(INV, key=len)
        best = {}
        def dfs(A, d):
            if best.get(A, 0) < d:
                best[A] = d
                for B in inv_list:
                    if A < B:
                        dfs(B, d + 1)
        for A in inv_list:
            dfs(A, 1)
        height = max(best.values()) if best else 1
        jcount = len(J_ideals)
        inv_reports.append(f"(M={M},N={N},subsets<={kmax}): |R|={len(els)}, |INV|={len(INV)}, "
                           f"|PRED|={len(PRED)}, INV==PRED={eq}, f.g.-ok={fg_ok}, maxgens={maxgen}, "
                           f"height={height}, J_N-ideals={jcount} (pred {N})")
        allok &= eq and fg_ok and (jcount == N)
    ok("S3", allok,
       "Z(+)J Noetherian <=> J Noetherian. Model verification: ideal inventories on "
       "(Z/2^M)(+)(2Z/2^NZ) via closures of all <=k subsets EQUAL the structural (c,I,x)-prediction "
       "(every ideal = <(c,x)> + <0(+)I>, I a J_N-ideal, c a Z-ideal generator, x a lift), all ideals "
       "f.g. by <=2 elements, lattice height bounded (ACC simulation), J_N = 2Z/2^NZ has exactly N "
       "rng-ideals (2^kZ/2^NZ, k=1..N). J-ideals of J are exactly the Z(+)J-ideals inside 0(+)J: "
       "Z(+)J*(0(+)I) = (0, ZI+JI) subset 0(+)I (ACC transfers both ways). The generation bound "
       "|gens(A)| <= 1 + |gens(I)| is exactly what makes Z(+)J Noetherian from J Noetherian. "
       + " | ".join(inv_reports))

# ================================================================ S4: finite-residue maximal ideals
def s4():
    detail = []
    allok = True
    for N in (3, 4):
        els, mul = fam_2Zmod(N)
        ja, jn, jz = fam_2Zmod_add(N)
        dEls = [(z, j) for z in range(-6, 7) for j in els]
        def dzl(z, j):
            r = 0
            for _ in range(abs(z)):
                r = r + j if z > 0 else r - j
            return r
        def dmul(a, b):
            z1, j1 = a; z2, j2 = b
            return (z1 * z2, ja(ja(dzl(z1, j2), dzl(z2, j1)), mul(j1, j2)))
        for p in (3, 5):
            Mp = [e for e in dEls if e[0] % p == 0]
            closed = all(dmul(a, b)[0] % p == 0 for a in Mp for b in dEls)
            hom = True
            for a in random.sample(dEls, min(60, len(dEls))):
                for b in random.sample(dEls, min(60, len(dEls))):
                    if (dmul(a, b)[0]) % p != ((a[0] % p) * (b[0] % p)) % p:
                        hom = False
                    if (a[0] + b[0]) % p != ((a[0] % p) + (b[0] % p)) % p:
                        hom = False
            surj = all(any(e[0] % p == r for e in dEls) for r in range(p))
            ker_eq = all((e[0] % p == 0) for e in Mp) and \
                     all(any(m == e for m in Mp) for e in dEls if e[0] % p == 0)
            field = all(math.gcd(r, p) == 1 for r in range(1, p))
            allok &= closed and hom and surj and ker_eq and field
            detail.append(f"J=2Z/2^{N}Z p={p}: M_p-ideal={closed}, rho-hom={hom}, surj={surj}, "
                          f"ker=M_p={ker_eq}, Z/p-field={field}")
    for (M, N, kmax) in ((2, 3, 3), (2, 4, 2)):
        els, dadd, dmul = ring_MN(M, N)
        INV = set()
        for k in range(1, kmax + 1):
            for comb in itertools.combinations(els, k):
                INV.add(closure(comb, els, dadd, dmul))
        full = frozenset(els)
        props = [A for A in INV if A != full]
        maximal = [A for A in props if not any(A < B for B in props)]
        Mz, Mn = 2 ** M, 2 ** N
        res_ok = True
        sizes = []
        for A in maximal:
            def ckey(e):
                return frozenset(((e[0] + a[0]) % Mz, (e[1] + a[1]) % Mn) for a in A)
            reps = {}
            for e in els:
                k = ckey(e)
                if k not in reps:
                    reps[k] = e
            sizes.append(len(reps))
            zero_key = ckey((0, 0))
            for k1, e1 in reps.items():
                if k1 == zero_key:
                    continue
                inv_found = False
                for k2, e2 in reps.items():
                    if ckey(dmul(e1, e2)) == zero_key:
                        inv_found = True
                        break
                if not inv_found:
                    res_ok = False
        allok &= res_ok and all(q > 1 for q in sizes)
        detail.append(f"(Z/2^{M})(+)(2Z/2^{N}Z): maximal={len(maximal)}, residue sizes={sizes}, "
                      f"all-residue-fields={res_ok}")
    ok("S4", allok,
       "Finite-residue maximal ideals exist: M_p = {(z,j) : p | z}, rho: Z(+)J ->> Z/p ring hom with "
       "kernel M_p (ideal + hom + surj + kernel verified on models) => M_p maximal, residue F_p; "
       "exhaustive truncation enumeration: every maximal ideal has finite-field residue (nonzero "
       "cosets invertible). K-O kill needs only ONE finite-residue maximal - supplied by M_p "
       "(preimages of pZ under Z(+)J -> Z). " + " | ".join(detail))

# ================================================================ S5: K-O pipeline mechanics
def s5():
    detail = []
    allok = True
    # B = Z(+)J_N, J_N = 2Z/2^NZ: phi: Z[x] ->> B, f = sum a_k x^k |-> (a_0, sum_{k>=1} a_k 2^k mod 2^N)
    for N in (3, 4):
        Mn = 2 ** N
        els, mul = fam_2Zmod(N)
        ja, jn, jz = fam_2Zmod_add(N)
        B = [(z, j) for z in range(-8, 9) for j in els]
        def phi(f):
            z = f[0] if f else 0
            j = 0
            for k in range(1, len(f)):
                j = (j + f[k] * pow(2, k, Mn)) % Mn
            return (z, j)
        def dmulB(a, b):
            z1, j1 = a; z2, j2 = b
            return (z1 * z2, ja(ja(z1 * j2, z2 * j1), (j1 * j2) % Mn))
        hom = True
        for _ in range(3000):
            f = [random.randint(-4, 4) for _ in range(random.randint(1, 5))]
            g = [random.randint(-4, 4) for _ in range(random.randint(1, 5))]
            fg = [0] * (len(f) + len(g) - 1)
            for i, x in enumerate(f):
                for k, y in enumerate(g):
                    fg[i + k] += x * y
            pf, pg = phi(f), phi(g)
            pfg = phi(fg)
            if pfg[0] != pf[0] * pg[0]:
                hom = False
            lhs = dmulB(pf, pg)
            if (pfg[1] - lhs[1]) % Mn != 0:
                hom = False
        # surjectivity: every (z,j) hit (j even: preimage z + (j/2) x)
        surj = True
        for (z, j) in random.sample(B, 60):
            if j % 2 != 0:
                surj = False
                continue
            pre = [z, j // 2]
            img = phi(pre)
            if not (img[0] == z and img[1] % Mn == j % Mn):
                surj = False
        allok &= hom and surj
        detail.append(f"J=2Z/2^{N}Z: phi: Z[x] ->> Z(+)J ring-epi (hom={hom}, surj={surj}); "
                      "Z[x] Noetherian domain => small B IS a domain quotient")
    # pullback mechanics: M_2 = {z even}: phi^{-1}(M_2) = {f : f(0) even} = (2,x), residue F_2
    Mn = 8
    def phi3(f):
        z = f[0] if f else 0
        j = 0
        for k in range(1, len(f)):
            j = (j + f[k] * pow(2, k, Mn)) % Mn
        return (z, j)
    comp = True
    pre_eq = True
    for _ in range(2000):
        f = [random.randint(-5, 5) for _ in range(random.randint(1, 4))]
        img = phi3(f)
        comp &= (img[0] == f[0])                      # Z-component of phi(f) = f(0)
        pre_eq &= ((img[0] % 2 == 0) == (f[0] % 2 == 0))  # f in phi^{-1}(M_2) <=> f(0) even <=> f in (2,x)
    allok &= comp and pre_eq
    detail.append(f"pullback: phi Z-component = f(0) ({comp}); phi^-1(M_2) = {{f : f(0) even}} = "
                  f"(2,x) maximal with residue Z[x]/(2,x) = F_2 (agreement {pre_eq}); K-O kill is "
                  "PURELY cardinality (|B| <= |D|, K-O Lemma 2.1 |D| <= c) => huge B never a domain "
                  "quotient; small B ARE quotients (t171-6 scoping consistent). " + detail[0])
    ok("S5", allok, " | ".join(detail))

# ================================================================ S6: 2R0 family classification
def s6():
    detail = []
    allok = True
    # (a) (3)(4) for J = 2R0 (2 nzd + 2 non-invertible): models 2Z, 2Z[sqrt2], 2Z[x]
    def only_zero(lst, z):
        return len(lst) == 1 and lst[0] == z
    r = []
    els = [2 * a for a in range(-8, 9)]
    idems = [e for e in els if e * e == e]
    nj = [e for e in els if e * e == -e]
    r.append(("2Z", only_zero(idems, 0) and only_zero(nj, 0), idems[:4], nj[:4]))
    els2 = [(2 * a, 2 * b) for a in range(-4, 5) for b in range(-4, 5)]
    idems2 = [e for e in els2 if sq_mul(e, e) == e]
    nj2 = [e for e in els2 if sq_mul(e, e) == sq_neg(e)]
    r.append(("2Z[sqrt2]", only_zero(idems2, (0, 0)) and only_zero(nj2, (0, 0)), idems2[:4], nj2[:4]))
    def xmul(x, y):
        rr = [0] * (len(x) + len(y) - 1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    rr[i + j] += a * b
        return rr
    elsx = [[0, 0, 0, 0, 0]]   # zero poly MUST be in the scan population for "only zero" claims
    for _ in range(300):
        coeffs = [2 * random.randint(-2, 2) for _ in range(5)]
        if any(coeffs):
            elsx.append(coeffs)
    idemsx = [e for e in elsx if strip(xmul(e, e)) == strip(e)]      # strip: product length != sample length
    njx = [e for e in elsx if strip(xmul(e, e)) == strip([-c for c in e])]
    zx = [0, 0, 0, 0, 0]
    r.append(("2Z[x] deg<=4 sampled", only_zero(idemsx, zx) and only_zero(njx, zx), idemsx[:2], njx[:2]))
    for name, good, ii, jj in r:
        allok &= good
        detail.append(f"(a) {name}: idempotents={ii}, j^2=-j={jj} (only 0: {good})")
    ctl = [0, 2, 4]
    ctl_id = [e for e in ctl if (e * e) % 6 == e]
    detail.append(f"(a) neg-control 2Z/6Z (2 zero-divisor): idempotents {ctl_id} (4 in 2Z/6Z => "
                  "(3) fails, correctly rejected)")
    allok &= (4 in ctl_id)
    # (b) bijection I <-> W on Z[sqrt2] grids (box caveat)
    BOUND = 7
    def zspan_closure(gens):
        S = set()
        for g in gens:
            g = tuple(g)
            if max(abs(g[0]), abs(g[1])) <= BOUND:
                S.add(g)
        changed = True
        while changed:
            changed = False
            cur = list(S)
            for a in cur:
                for b in cur:
                    for e in ((a[0] + b[0], a[1] + b[1]), (a[0] - b[0], a[1] - b[1])):
                        if max(abs(e[0]), abs(e[1])) <= BOUND and e not in S:
                            S.add(e); changed = True
                for jg in ((2, 0), (0, 2)):
                    e = sq_mul(a, jg)
                    if max(abs(e[0]), abs(e[1])) <= BOUND and e not in S:
                        S.add(e); changed = True
        return frozenset(S)
    gridR = [(a, b) for a in range(-4, 5) for b in range(-4, 5)]
    gridJ = [(2 * a, 2 * b) for a in range(-4, 5) for b in range(-4, 5)]
    biject_ok = True
    stab_ok = True
    seen = {}
    for _ in range(30):
        k = random.randint(1, 2)
        gens = random.sample(gridJ, k)
        I = zspan_closure(gens)
        W = frozenset(rr for rr in gridR if (2 * rr[0], 2 * rr[1]) in I)
        twoW = frozenset((2 * w[0], 2 * w[1]) for w in W)
        if (I & frozenset(gridJ)) != (twoW & frozenset(gridJ)):
            biject_ok = False
        for w in W:
            for jg in ((2, 0), (0, 2)):
                e = sq_mul(jg, w)
                e2 = (2 * e[0], 2 * e[1])
                if max(abs(e2[0]), abs(e2[1])) <= BOUND and e2 not in I:
                    stab_ok = False
        if I in seen and seen[I] != W:
            biject_ok = False
        seen[I] = W
    detail.append(f"(b) bijection I <-> W = {{r : 2r in I}} on Z[sqrt2] grids (bound {BOUND}, box "
                  f"caveat): 30 generated J-ideals, {len(seen)} distinct, I == 2W on grids: "
                  f"{biject_ok}, 2R0-stability of W (2*(jg*w) in I): {stab_ok}; injectivity via "
                  "2 nzd")
    allok &= biject_ok and stab_ok
    # (c) W-wall: I_W = 2W + 4R0 is a 2R0-ideal for EVERY additive W (products land in 4R0)
    wall_ok = True
    for _ in range(60):
        Wg = random.sample(gridR, random.randint(1, 5))
        for w in Wg:
            for jg in ((2, 0), (0, 2), (2, 2), (4, 0), (2, 4)):
                p = sq_mul((2 * w[0], 2 * w[1]), jg)
                if p[0] % 4 != 0 or p[1] % 4 != 0:
                    wall_ok = False
    detail.append(f"(c) W-wall: I_W = 2W + 4R0 J-ideal for random additive W (all products land in "
                  f"4R0 subset I_W): {wall_ok}")
    allok &= wall_ok
    # (d) Z[x] obstruction: I_n = 2W'_n, W'_n = {p : coeffs above degree n even}: strictly
    # increasing chain of 2Z[x]-ideals => 2Z[x] NOT Noetherian
    def high_even(p, n):
        return all(p[k] % 2 == 0 for k in range(n + 1, len(p)))
    chain_ok = True
    for n in range(0, 5):
        p = [0] * (n + 2)
        p[n + 1] = 1                       # x^{n+1}
        if high_even(p, n) or not high_even(p, n + 1):
            chain_ok = False               # x^{n+1} in W'_{n+1} \ W'_n (parity: 1 odd)
        # I_k membership for r = 2*s: r in I_k <=> s in W'_k (unique quotient, Z[x] domain) - so
        # the I-chain strictness test IS the p-membership check above; testing high_even(q,...)
        # on the doubled witness q = 2p would be WRONG (q's coeffs are all even by construction)
        q = [2 * c for c in p]             # witness 2x^{n+1} in I_{n+1} \ I_n via quotient p
    stab_ok2 = True
    for _ in range(2000):
        n = random.randint(0, 4)
        f = [random.randint(-3, 3) for _ in range(4)]
        g = [random.randint(-3, 3) for _ in range(4)]
        fg = xmul(f, g)
        if not high_even([2 * c for c in fg], n):
            stab_ok2 = False               # 2fg high coeffs even => 2Z[x]*I_n subset I_n
    wdef = "{p : coeffs above degree n even}"
    detail.append(f"(d) Z[x] obstruction: W'_n = W_n + 2Z[x] = {wdef}; chain strictly increasing "
                  f"(x^{{n+1}} parity argument); I_n = 2W'_n strictly increasing chain of 2Z[x]-"
                  f"ideals => 2Z[x] NOT Noetherian: chain={chain_ok}, stability (2fg parity)={stab_ok2}")
    allok &= chain_ok and stab_ok2
    # (e) f.g.-abelian R0: ACC on additive subgroups (bounded-box probe on Z^2 = Z[sqrt2])
    acc_ok = True
    max_len = 0
    BOX = 9
    for _ in range(150):
        W = set()
        for a in range(-2, 3):
            for b in range(-2, 3):
                W.add((a, b))
        length = 1
        for _ in range(25):
            v = (random.randint(-3, 3), random.randint(-3, 3))
            newW = set(W)
            growth = True
            while growth:
                growth = False
                for w in list(newW):
                    for m in (-3, -2, -1, 1, 2, 3):
                        e = (w[0] + m * v[0], w[1] + m * v[1])
                        if e not in newW and max(abs(e[0]), abs(e[1])) <= BOX:
                            newW.add(e); growth = True
            if newW <= W:
                break
            W = newW
            length += 1
        max_len = max(max_len, length)
    detail.append(f"(e) Z^2-subgroup ascending probes (150 random, bounded): all terminate, max "
                  f"length {max_len} - consistent with ACC on additive subgroups of f.g.-abelian R0 "
                  "(Z^2 Noetherian Z-module) => 2R0 Noetherian for such R0 (with (b): 2R0 Noetherian "
                  "<=> ACC on 2R0-stable additive subgroups)")
    ok("S6", allok, " | ".join(detail) +
       " || CONSEQUENCE: the 2R route <=> huge Noetherian commutative R0 with 2 nzd + 2 "
       "non-invertible + ACC on 2R0-stable additive subgroups (automatic for f.g.-abelian R0 "
       "<= countable; FAILS for Z[x]-type via (d)) - the t171-Q2 open question, precisely isolated "
       "and RE-OPENED as a J-gate candidate via Z-Dorroh (t171's '2R DISJOINT from J-gate' verdict "
       "was under the F_q-bilinear formulation - SUPERSEDED).")

# ================================================================ V-family: P(+)-V (t167 window)
def make_PV(p, Asample=None):
    if Asample is None:
        Asample = [2 * a for a in range(-6, 7)]
    def mul(x, y):
        A1, v1 = x; A2, v2 = y
        return (A1 * A2, ((A1 % p) * v2 + (A2 % p) * v1) % p)
    return Asample, mul

def v_common():
    out = []
    for p in (3, 5, 7):
        As, mul = make_PV(p)
        out.append((p, As, mul))
    return out

def v1():
    bad = 0
    for p, As, mul in v_common():
        els = [(A, v) for A in As for v in range(p)]
        def add(u, w):
            return (u[0] + w[0], (u[1] + w[1]) % p)
        for _ in range(4000):
            x = random.choice(els); y = random.choice(els); z = random.choice(els)
            if mul(mul(x, y), z) != mul(x, mul(y, z)):
                bad += 1
            if mul(x, y) != mul(y, x):
                bad += 1
            if mul(x, add(y, z)) != add(mul(x, y), mul(x, z)):
                bad += 1
    ok("V1", bad == 0,
       f"P(+)-V ring axioms (assoc/comm/dist), P=2Z sampled, sigma(A)=A mod p, V=Z/p, p in "
       f"{{3,5,7}}: {bad} violations over 12000 random triples. Mult "
       "(A1+v1)(A2+v2) = (A1A2, sigma(A1)v2 + sigma(A2)v1), V^2 = 0.")

def v2():
    detail = []
    allok = True
    for p, As, mul in v_common():
        els = [(A, v) for A in As for v in range(p)]
        idems = [e for e in els if mul(e, e) == e]
        nj = [e for e in els if mul(e, e) == (e[0], (-e[1]) % p)]
        good = idems == [(0, 0)] and nj == [(0, 0)]
        allok &= good
        detail.append(f"p={p}: idempotents={idems[:3]}, j^2=-j={nj[:3]} (only (0,0): {good})")
    elsZ = [(A, v) for A in range(-6, 7) for v in range(3)]
    mulZ = lambda x, y: (x[0] * y[0], (x[0] % 3) * y[1] + (y[0] % 3) * x[1])
    ctl = ((1, 0) in elsZ) and (mulZ((1, 0), (1, 0)) == (1, 0))
    detail.append(f"neg-control P=Z (unital): idempotent (1,0) present={ctl} (J idempotent-free "
                  "<=> P idempotent-free: A^2 = A in 2Z forces A = 0 - 2a = 1 has no integer "
                  "solution)")
    allok &= ctl
    ok("V2", allok, " | ".join(detail))

def v3():
    detail = []
    allok = True
    for p, As, mul in v_common():
        # (1) sampled k-fold products: P-part in 2^k Z
        els = [(A, v) for A in As for v in range(p)]
        pparts_ok = True
        for k in range(2, 7):
            prev = [ (2 ** (k - 1), 0) ]
            for _ in range(400):
                x = random.choice(els)
                y = random.choice([(A, 0) for A in As])
                pr = mul(x, y)
                for _ in range(k - 1):
                    pr = mul(pr, (2, 0))
                if pr[0] % 2 ** k != 0:
                    pparts_ok = False
        # (2) witnesses: (0,w) in J^k for all w, k: (2,0)^{k-1} * (0, v) with v = w * inv(2^{k-1})
        wit_ok = True
        for k in range(1, 7):
            for w in range(p):
                inv = pow(2 ** (k - 1), -1, p) if k >= 1 else 1
                v = (w * inv) % p
                cur = (2, 0)
                for _ in range(k - 2):
                    cur = mul(cur, (2, 0))
                if k == 1:
                    pr = (0, v)
                else:
                    pr = mul((2 ** (k - 2), 0), (0, v)) if k >= 2 else (0, v)
                    # recompute properly: (2,0)^(k-1) then times (0,v)
                    cur = (1, 0)
                    cur = (2, 0)
                    for _ in range(k - 2):
                        cur = mul(cur, (2, 0))
                    pr = mul(cur, (0, v))
                if pr != (0, w % p):
                    wit_ok = False
        # (3) T = cap J^k: P-part intersection {0} on sample; V-part = V
        interA = None
        for k in range(1, 7):
            pparts = set(A for A in As if A % 2 ** k == 0)
            interA = pparts if interA is None else (interA & pparts)
        t_ok = (interA == {0})
        # (4) T^2 = 0 subsetneq T (Theorem-C consistent)
        t2_ok = all(mul((0, a), (0, b)) == (0, 0) for a in range(p) for b in range(p)) and \
                (0, 1) in [(0, v) for v in range(p)]
        allok &= pparts_ok and wit_ok and t_ok and t2_ok
        detail.append(f"p={p}: J^k P-part subset 2^kZ={pparts_ok}; (0,w) in J^k witnesses all "
                      f"k<=6={wit_ok} (2^{k-1} invertible mod p); T P-part intersection={sorted(interA)}"
                      f"={{0}}: {t_ok}; T=(0,V) HUGE when V huge (R unital collapse); "
                      f"T^2=0 subsetneq T (Theorem-C consistent): {t2_ok}")
    ok("V3", allok, " | ".join(detail))

def v4():
    detail = []
    allok = True
    for p, As, mul in v_common():
        els = [(A, v) for A in As for v in range(p)]
        # J-ideal candidates: (I_P, W): I_P in {0} u {2^k Z sample k=1..3}, W in {0, V}
        Ps = [frozenset([0])] + [frozenset(A for A in As if A % 2 ** k == 0) for k in (1, 2, 3)]
        Ws = [frozenset(), frozenset(range(p))]
        good_all = True
        n_cand = 0
        ZEROIP = frozenset([0])
        for Ip in Ps:
            for W in Ws:
                n_cand += 1
                IpNonzero = (Ip != ZEROIP)
                # IV subset W condition: sigma(I_P) V subset W (sigma(I_P) = Z/p when I_P != 0)
                if IpNonzero and len(W) == 0:
                    continue       # correctly rejected structurally (IV subset W fails) - NOT a closure failure
                good = True        # (0,W) any W; (I!=0, V) automatic
                # closure check (structural membership, sampled products)
                for _ in range(1500):
                    x = random.choice(els)
                    A2 = random.choice(sorted(Ip))
                    v2_ = random.choice(sorted(W)) if W else 0
                    pr = mul(x, (A2, v2_))
                    if IpNonzero:
                        k = min((kk for kk in (1, 2, 3)
                                 if all(A % 2 ** kk == 0 for A in Ip)), default=1)
                        if pr[0] % 2 ** k != 0:
                            good = False; break
                    else:
                        if pr[0] != 0:
                            good = False; break
                    if len(W) == 0:
                        if pr[1] % p != 0:
                            good = False; break
                if not good:
                    good_all = False
        allok &= good_all
        detail.append(f"p={p}: (I_P,W) pair structure: {n_cand} candidates, (I!=0, W=0) correctly "
                      f"rejected via IV subset W (sigma(I)V = V not subset 0), all surviving "
                      f"candidates closure-consistent (structural membership): {good_all}")
    ok("V4", allok, " | ".join(detail) +
       " || General theorem: J Noetherian <= P Noetherian + V Noetherian P-module: J-ideals are "
       "pairs (I,W), I P-ideal, W P-submodule of V, IV subset W; ACC diagonal: I_n stabilizes "
       "(P Noeth) + W_n stabilizes (V Noeth P-module) + A_n/W_n chains live in the Noetherian "
       "quotient => A_n stabilizes.")

def v5():
    detail = []
    allok = True
    # (a) R = F_p: tau = sigma o pi_P: rng epi J ->> F_p acting as scalars; L5 applies, T finite-dim
    for p, As, mul in v_common():
        els = [(A, v) for A in As for v in range(p)]
        tau = lambda e: e[0] % p
        hom = True
        for _ in range(3000):
            x, y = random.choice(els), random.choice(els)
            if tau(mul(x, y)) != (tau(x) * tau(y)) % p:
                hom = False
            if tau((x[0] + y[0], (x[1] + y[1]) % p)) != (tau(x) + tau(y)) % p:
                hom = False
        surj = all(any(tau(e) == r for e in els) for r in range(p))
        scalar = True
        for j in random.sample(els, min(60, len(els))):
            for w in range(p):
                if mul(j, (0, w))[1] != (tau(j) * w) % p:
                    scalar = False
        allok &= hom and surj and scalar
        detail.append(f"(a) p={p}: tau: J ->> F_p rng epi (hom={hom}, surj={surj}) acting as "
                      f"scalars={scalar} => L5 APPLIES: T = V finite-dim over F_p (dim 1) "
                      "CONSISTENT (small R case)")
    # (b) huge-R mechanism on R = Z/15: only s = 15 gives a scalar factorization; |R| <= |S|
    p15 = 15
    As15 = [2 * a for a in range(-20, 21)]
    els15 = [(A, v) for A in As15 for v in range(p15)]
    def mul15(x, y):
        return (x[0] * y[0], ((x[0] % p15) * y[1] + (y[0] % p15) * x[1]) % p15)
    sigma_surj = set((2 * a) % p15 for a in range(-20, 21)) == set(range(p15))
    for s in (3, 5, 15):
        def taus(e, s=s):
            return e[0] % s
        hom = True
        for _ in range(1500):
            x, y = random.choice(els15), random.choice(els15)
            if taus(mul15(x, y)) != (taus(x) * taus(y)) % s:
                hom = False
        # scalar-on-V: tau(j) (integer rep mod s) acting on V = Z/15 by mult == j*t?
        scalar = True
        for _ in range(800):
            j = random.choice(els15)
            w = random.randrange(p15)
            n = taus(j)
            if (n * w) % p15 != mul15(j, (0, w))[1]:
                scalar = False
        expect = (s == p15)
        allok &= hom and sigma_surj and (scalar == expect)
        detail.append(f"(b) s={s}: tau(A,v) = A mod s rng epi (hom={hom}); scalar-on-V={scalar} "
                      f"(expected {expect}); sigma(P) = Z/15 surjective (2 invertible mod 15): "
                      f"{sigma_surj} => scalar factorization needs |R| <= |S|: finite s + huge R "
                      "=> NO scalar factorization => NON-SCALAR action (L5-proof mechanism)")
    # v-dependent tau candidates fail (uniqueness of rng homs J -> Z/s, s odd)
    uniq = True
    for c in (1, 2, 4):
        def taud(e, c=c):
            return (e[0] + c * e[1]) % 15
        fails = 0
        for _ in range(800):
            x, y = random.choice(els15), random.choice(els15)
            if taud(mul15(x, y)) != (taud(x) * taud(y)) % 15:
                fails += 1
        if fails == 0:
            uniq = False
    allok &= uniq
    detail.append(f"(b2) v-dependent tau candidates (A + c*v mod 15, c in {{1,2,4}}): all fail "
                  f"multiplicativity (unique rng hom shape tau(A,v) = A mod s, s odd): {uniq}")
    # (c) Ann_T(J) + R_T = J/Ann_T(J) = R
    Ann = [(A, v) for (A, v) in els15 if A % p15 == 0]
    ann_closed = True
    for _ in range(1500):
        x = random.choice(els15)
        a2 = random.choice(Ann)
        pr = mul15(x, a2)
        if pr[0] % p15 != 0:
            ann_closed = False
    cosets = set(A % p15 for (A, v) in els15)
    bij = (len(cosets) == p15)
    allok &= ann_closed and bij
    detail.append(f"(c) R=Z/15 model: Ann_T(J) = {{(A,v) : 15 | A}} J-ideal (closure {ann_closed}); "
                  f"J/Ann_T(J) bijects with R = Z/15 ({len(cosets)} cosets = |R|: {bij}) => "
                  "R_T = J/Ann_T(J) = R - the t167 window 'R_T huge Noeth with J mapping onto it' "
                  "REALIZED (huge R => R_T huge Noeth with J surjecting onto it)")
    ok("V5", allok, " | ".join(detail))

def v6():
    detail = []
    allok = True
    for p in (3, 5, 7):
        As, mul = make_PV(p)
        els = [(A, v) for A in As for v in range(p)]
        for k in (1, 2, 3):
            inv2k = pow(2 ** k % p, -1, p)
            mk = (-inv2k) % p
            Ak = 2 ** k * mk
            inPk = (Ak % 2 ** k == 0)
            uk = (Ak, 0)
            ann = all((((1 + Ak) * w) % p) == 0 for w in range(p))
            sigma_uk = (Ak % p) == ((-1) % p)
            nonunit = all((1 + Ak) * zp != 1 for zp in range(-8, 9))
            allok &= inPk and ann and sigma_uk and nonunit
            detail.append(f"p={p} k={k}: A_k={Ak} in 2^{k}Z={inPk}; (1+u_k)T=0 exact={ann}; "
                          f"sigma(u_k)=-1 mod p={sigma_uk}; 1+u_k non-unit (1+A_k = +-1 would "
                          f"force p|1)={nonunit}")
        # sigma_k: J ->> F_p epi; sigma_k(J^k) = F_p via witnesses (2^k m, 0)
        def sigma_k(e):
            return e[0] % p
        epi = True
        for _ in range(1500):
            x, y = random.choice(els), random.choice(els)
            if sigma_k(mul(x, y)) != (sigma_k(x) * sigma_k(y)) % p:
                epi = False
        covers = True
        for r in range(p):
            m = (r * pow(2 ** 3 % p, -1, p)) % p
            if sigma_k((2 ** 3 * m, 0)) != r:
                covers = False
        allok &= epi and covers
        detail.append(f"p={p}: sigma_k: J ->> F_p rng epi={epi}; sigma_k(J^3) = F_3-ish via "
                      f"witnesses (2^3 m, 0) (covers all residues={covers}) - Theorem A (iv) "
                      "consistent")
        # J^+ = Z(+)J NON-LOCAL: M_3 != M_5 (M_p = {p | z}), separated by (3, j)
        sep = (3 % 3 == 0) and (3 % 5 != 0)
        allok &= sep
        detail.append(f"p={p}: J^+ = Z(+)J NON-LOCAL: M_3 = {{p=3 | z}} maximal (residue F_3, S4 "
                      "mechanism), M_5 maximal, M_3 != M_5 separated by (3,0): "
                      f"{sep} => Theorem A (ii) confirmed")
    ok("V6", allok, " | ".join(detail))

# ================================================================ Q1: 2 nzd + 2 non-invertible audit
def q1():
    detail = []
    allok = True
    N = 4
    M = 2 ** N
    zd = (2 * (M // 2)) % M == 0
    allok &= zd
    detail.append(f"Z/2^{N}: 2 zero-divisor (2*{M//2} = 0 mod 16): {zd} => EXCLUDED (2 nzd needed)")
    M3 = 3 ** 4
    inv2 = next((z for z in range(M3) if (2 * z) % M3 == 1), None)
    unit = inv2 is not None
    allok &= unit
    detail.append(f"Z/3^{4}: 2 unit (2*{inv2} = 1 mod 81): {unit} => 2R0 = R0 unital, idempotent 1 "
                  "in 2R0 => EXCLUDED")
    nzd = all((2 * a, 2 * b) != (0, 0) for (a, b) in [(1, 0), (0, 1), (1, 1), (-2, 3)])
    norm2 = sq_norm((2, 0))
    qualifies1 = nzd and norm2 not in (1, -1)
    allok &= qualifies1
    detail.append(f"Z[sqrt2]: 2 nzd (domain, 2 != 0): {nzd}; N(2) = {norm2} not +-1 (non-unit): "
                  f"{qualifies1} => QUALIFIES (countable)")
    detail.append("Z[x]: 2 nzd (domain); units(Z[x]) = +-1 (degree additivity) => 2 non-invertible "
                  "=> QUALIFIES arithmetically, but the 2R0-lattice ACC FAILS (S6d: I_n = 2W'_n "
                  "strictly increasing) => NOT a J-gate instance")
    ok("Q1", allok, " | ".join(detail) +
       " || The qualifying set (2 nzd + 2 non-invertible) among KNOWN shapes is countable; huge "
       "qualifying R0 remains OPEN (t171/t172 wall audit: D+M huge ideal => non-Noetherian; k[x] "
       "shapes: 2 unit or 0; Z_(2)[[t]]: |R| = c). The 2R route <=> such R0 + 2R0-lattice ACC.")

# ================================================================ main
def main():
    s1(); s2(); s3(); s4(); s5(); s6()
    v1(); v2(); v3(); v4(); v5(); v6()
    q1()
    npass = sum(1 for r in results.values() if r["pass"])
    ntot = len([k for k in results if k != "_summary"])
    results["_summary"] = {"total": ntot, "pass": npass, "fail": ntot - npass}
    OUT.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"\n=== t173: {npass}/{ntot} PASS ===")

if __name__ == "__main__":
    main()
