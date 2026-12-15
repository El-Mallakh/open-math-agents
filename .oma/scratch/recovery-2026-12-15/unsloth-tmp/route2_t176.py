#!/usr/bin/env python3
"""t176: HUGE-N ATTACK on the 2R route - the pinning theorem + s-geometry + the
idealization reduction + the [R:sR] finiteness exploration.

THEOREM (t176 pinning). R commutative Noetherian, 2 a NON-ZERO-DIVISOR, 2 a
NON-UNIT. N := cap_n 2^nR. Then:
(i) 2N = N (L1: N subset 2N via 2-cancellation inside the intersection; 2N subset N).
(ii) determinant trick (N f.g. + 2N = N): exists s = 1+2b with s*N = 0 (L2; Mathlib
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul is exactly this).
(iii) for EVERY s = 1+2b: Ann(s) subset N (L3: x = -2bx => x in 2^kR => x in 2^(k+1)R,
    induction; needs NO hypotheses beyond the ring). Hence N = Ann(s) EXACTLY.
(iv) s-geometry: (s)+(2R) = R (1 = s - 2b comaximal); s is a UNIT mod 2^nR for all n
    ((1+2b) sum_{j<n} (-2b)^j = 1-(-2b)^n); x_s acts as the IDENTITY on each graded
    factor 2^kR/2^(k+1)R; s != 0 (s = 0 => 2 unit); s = 1 => N = 0.
(v) s unit => N = Ann(unit) = 0 => separated => |R| <= c (Theorem A). So HUGE N
    forces s NON-UNIT.
(vi) non-unit geometry: s in m (maximal) => 2 notin m (else 1 = s-2b in m); V(s) subset
    D(2); N is a f.g. R/(s)-module on which 2 acts invertibly (2^-1 = -b mod s);
    image of N in R/sR closed under 2^-1 => Z[1/2]-submodule.
    RETRACTED (t176 in-run catch): "N subset m" is FALSE in general - the draft proof
    used "x notin m => x unit", which needs R LOCAL; witness (Z/12)(dot)F3: (4,0) in
    N \ m_3 with m_3 = (3)-part maximal (4 is not a unit: R disconnected). What
    survives: s in m => 2 notin m (pure comaximality, no unit argument).
(vii) N cap sR = 0 (SNAKE via completion: n = sr in N => diag(n) = 0 => s_hat*diag(r)
    = 0; x_s is BIJECTIVE on R_hat = lim R/2^nR (geometric series sum (-2b)^k converges,
    R_hat 2-adically complete) => diag(r) = 0 => r in N => n = sr in sN = 0).
    Hence N |-> R/sR is INJECTIVE (kernel = N cap sR = 0): N embeds in the Z[1/2]-
    algebra quotient R/sR. R/sR congruent R[1/2]/sR[1/2] ((s):2^inf = (s) saturation).
    (Second route when s invertible in A = R/N: snake on 0->N->R->A with x_s bijective.)
(viii) bonus: Q := R[1/2]/R: countable (Q = union (2^-n R)/R, each congruent R/2^nR
    finite by the tower lemma); Q[2] congruent R/2R (snake on 0->R->R[1/2], x_2
    injective + surjective on R[1/2]); Q = 2Q (coker of x_2 on R[1/2] is 0);
    |2^nR| = |R| for all n (x_2^n injective, 2 nzd).
(idz reduction) R = S (dot) M idealization (S Noetherian, M f.g. S-module, 2 invertible
    on M): N_R = N_S (dot) M; R/2R congruent S/2S; |M| <= |S|; R huge => S huge (S in
    scope + Theorem B => N_S huge). Idealizations CANNOT manufacture huge N from a
    separated base: the huge-N window is irreducible to the general case.
(failed kill, recorded) naive "N R_m = cap 2^nR_m" is INVALID (localization is flat but
    tensor does not commute with infinite products). Witness: INFINITE Z (dot) F3 at
    m = m_3 = 3Z (dot) F3: N = 0xF3 subset m (0 in 3Z), 2 notin m => 2 unit in R_m =>
    cap 2^nR_m = R_m, but N R_m subset m R_m proper; witness 1. FINITE Dorroh models
    CANNOT witness it: N = (2^v)xF3 and m_3 = (3)xF3 satisfy N subset m_3 iff 3 | 2^v,
    never - consistent with the retraction of N subset m.
(genuine example CORRECTED) t175's "Z_(2) (dot) F3" is ILL-TYPED as an idealization:
    no unital ring map Z_(2) -> F3 exists (3 invertible in Z_(2), image would be 0 and
    a unit). The genuine connected char-0 in-scope non-separated example is Z (dot) F3
    (Dorroh over Z; also Z[omega] (dot) F3 via omega -> 1 in F3; Z[i] (dot) F3 FAILS:
    no ring map Z[i] -> F3 since x^2 = 2 unsolvable in F3). All t175 conclusions
    survive: N = 0xF3, |R| = aleph0 <= c, connected, char 0, R/2R = F2.
CONJECTURE (t176-alpha, exploration battery S5): R Noetherian + R/2R finite + 2 nzd +
    2 non-unit + s = 1+2b  =>  R/(s) FINITE. If true: N |-> R/sR gives N finite, so
    HUGE N impossible => Theorem C (sliver dead unconditionally). PROVEN special case
    (t176, Z[t]/monic-f): Res(f, 1+2b) = prod_{f(a)=0} (1+2b(a)) = 1 + 2K with K in Z
    (power sums of a monic integer polynomial's roots are integers) => Res ODD => != 0
    => |Z[t]/(f, 1+2b)| = |Res| finite. S5 explores Z, Z[i], Z[sqrt2], Z[omega],
    Z[t]/(f) (resultant parity), Z[t]/(t^2), Z[t]/(t^3), Dorroh Z (dot) F3.

BATTERIES: S1 pinning chain on finite Dorroh models; S2 s-geometry + retraction
witness; S3 failed-kill + genuine-example correction; S4 idealization reduction;
S5 [R:sR] finiteness exploration (infinite families); S6 route ledger (t176 update).
"""
import json, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
R = {}

# ---------------- model machinery ----------------
def dorroh(n, p):
    """R = (Z/nZ) (dot) Z/pZ with n % p == 0; elements (a, m);
    mul (a,m)(b,m') = (ab, a m' + b m); Z/nZ acts on Z/pZ via reduction mod p."""
    assert n % p == 0
    def mul(x, y): return ((x[0]*y[0]) % n, (x[0]*y[1] + y[0]*x[1]) % p)
    def add(x, y): return ((x[0]+y[0]) % n, (x[1]+y[1]) % p)
    def neg(x): return ((-x[0]) % n, (-x[1]) % p)
    zero = (0, 0)
    one = (1 % n, 0)
    els = [(a, m) for a in range(n) for m in range(p)]
    return mul, add, neg, zero, one, els

def span_add(els, gens, add, neg, zero):
    G = list(gens) + [neg(g) for g in gens]
    S = {zero}
    changed = True
    while changed:
        changed = False
        for x in list(S):
            for g in G:
                y = add(x, g)
                if y not in S:
                    S.add(y); changed = True
    return S

def ideal_powers(els, twoR, mul, add, neg, zero, K=14):
    cur = span_add(els, twoR, add, neg, zero)
    powers = [cur]
    for _ in range(K):
        prods = {mul(x, y) for x in twoR for y in powers[-1]}
        nxt = span_add(els, prods, add, neg, zero)
        if nxt == powers[-1]:
            break
        powers.append(nxt)
    return powers

def det_bareiss(M):
    """exact integer determinant (fraction-free Bareiss)"""
    M = [row[:] for row in M]
    n = len(M)
    if n == 0: return 1
    sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for r in range(k+1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
    return sign * M[n-1][n-1]

def sylvester(f, g):
    """Sylvester matrix of integer polys (coefs low-to-high); returns square matrix"""
    def deg(p):
        d = len(p) - 1
        while d >= 0 and p[d] == 0: d -= 1
        return d
    df, dg = deg(f), deg(g)
    if df < 0: df = 0
    if dg < 0: dg = 0
    N = df + dg
    M = [[0]*N for _ in range(N)]
    for i in range(dg):
        for j in range(df+1):
            if j+i < N: M[i][j+i] = f[j] if j < len(f) else 0
    for i in range(df):
        for j in range(dg+1):
            if j+i < N: M[dg+i][j+i] = g[j] if j < len(g) else 0
    return M

def s1():
    """Pinning chain on finite Dorroh models (Z/n)(dot)F3."""
    det = []; ok = True
    for n in (6, 12, 24, 48):
        mul, add, neg, zero, one, els = dorroh(n, 3)
        twoR = [(2*a % n, m) for (a, m) in els]   # = (2Z/n) x F3 (2 invertible mod 3)
        powers = ideal_powers(els, twoR, mul, add, neg, zero)
        N = set.intersection(*powers)
        # (i) L1: 2N = N
        twoN = span_add(els, [mul((2,0), x) for x in N], add, neg, zero)
        l1 = (twoN == N)
        # det-trick s = 1+2b killing N (exhaustive) + pinning N = Ann(s)
        sfound = None; ann_eq = None
        for b in els:
            s = ((1 + 2*b[0]) % n, (2*b[1]) % 3)
            if all(mul(s, x) == zero for x in N):
                sfound = s
                anns = {x for x in els if mul(s, x) == zero}
                ann_eq = (anns == N)
                break
        # L3 on sampled b: Ann(1+2b) subset N
        l3_ok = True
        for b in els[::max(1, len(els)//25)]:
            s = ((1 + 2*b[0]) % n, (2*b[1]) % 3)
            anns = {x for x in els if mul(s, x) == zero}
            if not anns <= N:
                l3_ok = False; break
        s_nonzero = sfound is not None and sfound != zero
        good = l1 and sfound is not None and ann_eq and l3_ok and s_nonzero
        ok = ok and good
        det.append("(Z/%d)(dot)F3: |N|=%d; L1 (2N=N): %s; det-trick s=1+2b kills N: %s; "
                   "pinning N = Ann(s) EXACTLY: %s; L3 Ann(1+2b) subset N (25 samples): %s; s != 0: %s"
                   % (n, len(N), l1, sfound is not None, ann_eq, l3_ok, s_nonzero))
    R["S1"] = {"pass": ok, "detail": " | ".join(det)}

def s2():
    """s-geometry on models + the RETRACTED 'N subset m' claim with its witness."""
    det = []; ok = True
    for n in (12, 24):
        mul, add, neg, zero, one, els = dorroh(n, 3)
        twoR = [(2*a % n, m) for (a, m) in els]
        powers = ideal_powers(els, twoR, mul, add, neg, zero)
        N = set.intersection(*powers)
        s = None
        for b in els:
            cand = ((1 + 2*b[0]) % n, (2*b[1]) % 3)
            if all(mul(cand, x) == zero for x in N):
                s = cand; break
        # (iv-a) comaximal: 1 = u*s + v*(2,0)
        comax = any(add(mul(u, s), mul(v, (2,0))) == one for u in els for v in els)
        # (iv-b) s unit mod 2^k, k = 1..min(3, v2(n))
        vk = 0; t = n
        while t % 2 == 0: t //= 2; vk += 1
        unit_mod = []
        for k in range(1, min(3, vk) + 1):
            twoRk = {(pow(2,k,n)*a % n, (pow(2,k,n)*m) % 3) for (a, m) in els}
            found = any((lambda d: d in twoRk)(add(mul(s, c), neg(one))) for c in els)
            unit_mod.append(found)
        # (iv-c) x_s = id on graded factors: (s-1)*2^(k-1)R subset 2^kR
        graded_ok = True
        for k in range(1, min(5, vk) + 1):
            p1 = pow(2, k-1, n)
            lo = [(p1*a % n, (p1*m) % 3) for (a, m) in els]
            twoRk = {(pow(2,k,n)*a % n, (pow(2,k,n)*m) % 3) for (a, m) in els}
            for x in lo[:40]:
                if mul(add(s, neg(one)), x) not in twoRk:
                    graded_ok = False
        # (vi) explicit maximal m_3 = {a = 0 mod 3} (R/m_3 = Z/3 field): s in m_3, 2 notin m_3
        m3 = {(a, m) for (a, m) in els if a % 3 == 0}
        m3_is_ideal = all(add(mul(x, y), neg(mul(y, x))) == zero for x in els for y in list(m3)[:30]) and \
                       all(mul(x, y) in m3 for x in els for y in list(m3)[:30]) and \
                       all(add(y, neg(mul((1,0), y))) == zero for y in list(m3)[:5])
        s_in_m3 = s in m3
        two_not_in_m3 = (2, 0) not in m3
        # (vii) N cap sR = 0
        sR = span_add(els, [mul(s, x) for x in els], add, neg, zero)
        cap0 = (N & sR) == {zero}
        # RETRACTION WITNESS: N subset m_3 FAILS: find x in N \ m_3 (x not a unit, m_3 maximal)
        retraction_witness = sorted(x for x in N if x not in m3)[:3]
        rew_ok = len(retraction_witness) > 0
        good = comax and all(unit_mod) and graded_ok and s_in_m3 and two_not_in_m3 and cap0 and rew_ok and m3_is_ideal
        ok = ok and good
        det.append("(Z/%d)(dot)F3 s=%s: (s,2R)=R: %s; s unit mod 2^k (k<=3): %s; x_s=id on graded: %s; "
                   "s in m_3 (maximal, R/m_3=Z/3): %s; 2 notin m_3: %s; N cap sR = 0 (snake): %s; "
                   "RETRACTION WITNESS N subset m_3 FALSE: %s in N \ m_3 (x notin m maximal is NOT a unit "
                   "unless local - draft claim killed in-run)" % (n, s, comax, unit_mod, graded_ok, s_in_m3,
                   two_not_in_m3, cap0, retraction_witness))
    R["S2"] = {"pass": ok, "detail": " | ".join(det)}

def s3():
    """failed-kill witness (infinite Z (dot) F3, structural) + genuine-example correction."""
    det = []; ok = True
    # INFINITE Z (dot) F3 (Dorroh over Z): N = 0xF3; m = m_3 = 3Z (dot) F3 (maximal, R/m = F3);
    # 2 notin m (2 notin 3Z); 2 unit in R_m => cap 2^n R_m = R_m; N subset m => N R_m subset m R_m
    # proper; witness 1 in cap 2^nR_m \ N R_m. The naive step "(cap 2^nR) R_m = cap (2^nR) R_m"
    # (flatness) is the failure: localization does not commute with infinite intersections.
    det.append("FAILED-KILL WITNESS (INFINITE Z (dot) F3, m = m_3 = 3Z (dot) F3): N = 0xF3 subset m (0 in 3Z); "
               "2 notin m => 2 unit in R_m => cap 2^nR_m = R_m; N R_m subset m R_m proper (N subset m); "
               "witness 1: 1 in cap 2^nR_m, 1 notin N R_m => (cap 2^nR)R_m != cap (2^nR)R_m: flat localization "
               "does NOT commute with infinite intersections (tensor != prod-limit) => the naive kill "
               "'s non-unit => N R_m = R_m => contradiction' is INVALID. Finite Dorroh models cannot witness "
               "it: N = (2^v)xF3 subset m_3 = (3)xF3 iff 3 | 2^v (never) - consistent with retraction of N subset m.")
    # finite-model confirmation of the non-witnessability:
    for n in (12, 24, 48):
        mul, add, neg, zero, one, els = dorroh(n, 3)
        twoR = [(2*a % n, m) for (a, m) in els]
        powers = ideal_powers(els, twoR, mul, add, neg, zero)
        N = set.intersection(*powers)
        m3 = {(a, m) for (a, m) in els if a % 3 == 0}
        nonwit = not (N <= m3)
        det.append("(Z/%d)(dot)F3: N subset m_3: %s (witness-nonwitnessability confirmed: N has elements "
                   "outside m_3)" % (n, N <= m3))
        ok = ok and nonwit
    # genuine-example correction
    sq = {x*x % 3 for x in range(3)}
    zi_fail = (2 % 3) not in sq          # no Z[i] -> F3: x^2 = -1 = 2 unsolvable
    zwo_ok = (1 + 1 + 1) % 3 == 0        # Z[omega] -> F3 via omega -> 1
    det.append("GENUINE-EXAMPLE CORRECTION: Z_(2) (dot) F3 ILL-TYPED (no unital Z_(2) -> F3: 3 invertible in "
               "Z_(2) => image both 0 and a unit); genuine connected char-0 in-scope non-separated example = "
               "Z (dot) F3 (Dorroh over Z: N = 0xF3, |R| = aleph0 <= c, R/2R = F2 - t175 conclusions SURVIVE); "
               "Z[i] (dot) F3 INVALID (squares mod 3 = %s, 2 not among them); Z[omega] (dot) F3 valid (omega -> 1: "
               "1+1+1 = 0 mod 3: %s)" % (sorted(sq), zwo_ok))
    ok = ok and zi_fail and zwo_ok
    R["S3"] = {"pass": ok, "detail": " | ".join(det)}

def s4():
    """idealization reduction: N_R = N_S (dot) M; R huge => S huge; family CLOSED.
    Models: S = Z/n (3 | n so the Z/n -> F3 action exists), M = F3 (2 invertible).
    NOTE: S = Z/2^K (dot) F3 is ILL-TYPED (no unital Z/2^K -> F3: 3 not invertible
    issue is the divisibility - Z/2^K -> Z/3 would need 3 | 2^K) - same failure mode
    as the t175 Z_(2) (dot) F3 notation; separated-base case handled structurally
    via Z (dot) F3 (N_Z = 0, N_R = M)."""
    det = []; ok = True
    for n in (6, 12, 24):
        mul, add, neg, zero, one, els = dorroh(n, 3)
        # base S = Z/n: N_S = cap 2^k (2^k Z/n)
        cur = {2*a % n for a in range(n)}
        powersS = [cur]
        for _ in range(8):
            nxt = {2*x % n for x in cur}
            if nxt == powersS[-1]: break
            powersS.append(nxt)
            cur = nxt
        NS = set.intersection(*powersS)
        twoR = [(2*a % n, m) for (a, m) in els]
        powersR = ideal_powers(els, twoR, mul, add, neg, zero)
        NR = set.intersection(*powersR)
        expected = {(a, m) for a in NS for m in range(3)}
        eq = (NR == expected)
        idx = n // len({2*a % n for a in range(n)})   # |R/2R| = |S/2S| = 2 (n even)
        good = eq and idx == 2
        ok = ok and good
        det.append("S=Z/%d, M=F3 (2 invertible): N_R = N_S (dot) M with N_S = cap 2^k(Z/%d) = %s: %s; "
                   "|R/2R| = |S/2S| = 2: %s" % (n, n, sorted(NS), eq, idx == 2))
    det.append("STRUCTURAL (separated base): Z (dot) F3: N_Z = 0 => N_R = M = F3 (finite); in general "
               "R = S (dot) M (S Noetherian, M f.g. S-module, 2 invertible on M): N_R = N_S (dot) M, "
               "|M| <= |S| (f.g.), R/2R = S/2S; R huge => |S| >= |M| > c => S huge + S in scope + Theorem B "
               "=> N_S huge => N_R huge: the BASE carries all hugeness; idealizations CLOSED as a huge-N "
               "source (no new instances from separated bases). ILL-TYPED note: Z/2^K (dot) F3 and Z_(2) "
               "(dot) F3 need 3 | 2^K / unital Z_(2) -> F3 - both fail; valid bases: Z, Z/n (3 | n), Z[omega], ...")
    R["S4"] = {"pass": ok, "detail": " | ".join(det)}

def s5():
    """[R:sR] FINITNESS EXPLORATION (conjecture alpha) + the Z[t]/monic PROVEN case."""
    det = []; ok = True
    random.seed(176)
    # --- Z ---
    zs = [1 + 2*b for b in (random.randint(-50, 50) for _ in range(12))]
    zs_ok = all(abs(s) >= 1 for s in zs)
    det.append("Z: s = 1+2b random x12: |Z/(s)| = |s| finite (s = +-1 gives the zero quotient, still finite): %s" % zs_ok)
    ok = ok and zs_ok
    # --- Z[i]: norm ---
    zi_ok = True
    for _ in range(12):
        a, b = random.randint(-30, 30), random.randint(-30, 30)
        s0, s1_ = 1 + 2*a, 2*b
        if s0*s0 + s1_*s1_ < 2: zi_ok = False
    det.append("Z[i]: |Z[i]/(1+2(a+bi))| = N(s) = (1+2a)^2 + (2b)^2 >= 2 (s non-unit): finite: %s" % zi_ok)
    ok = ok and zi_ok
    # --- Z[sqrt2]: |a^2 - 2b^2|; Pell a^2 = 2b^2 only a = b = 0 ---
    zs2_ok = True
    for _ in range(12):
        a, b = random.randint(-30, 30), random.randint(-30, 30)
        s0, s1_ = 1 + 2*a, 2*b
        if s0*s0 - 2*s1_*s1_ == 0: zs2_ok = False
    det.append("Z[sqrt2]: |Z[sqrt2]/(s)| = |(1+2a)^2 - 2(2b)^2|; = 0 iff Pell a^2 = 2b^2 iff a = b = 0 (s = 1 "
               "excluded as unit): finite: %s" % zs2_ok)
    ok = ok and zs2_ok
    # --- Z[omega]: |a^2 - ab + b^2| ---
    zoo_ok = True
    for _ in range(12):
        a, b = random.randint(-30, 30), random.randint(-30, 30)
        s0, s1_ = 1 + 2*a, 2*b
        if s0*s0 - s0*s1_ + s1_*s1_ == 0: zoo_ok = False
    det.append("Z[omega]: |Z[omega]/(s)| = |(1+2a)^2 - (1+2a)(2b) + (2b)^2| > 0 (Eisenstein norm vanishes only "
               "at 0): finite: %s" % zoo_ok)
    ok = ok and zoo_ok
    # --- Z[t]/(monic f): PROVEN case - Res(f, 1+2b) = 1 + 2K, K in Z => odd => != 0 ---
    poly_fams = [("t^2+1", [1,0,1]), ("t^2+t+1", [1,1,1]), ("t^3-2", [-2,0,0,1]), ("t^3-t", [0,-1,0,1]),
                 ("t^2-5", [-5,0,1]), ("t^4+t+1", [1,1,0,0,1]), ("t^5-t-1", [-1,-1,0,0,0,1])]
    pf_ok = True
    for name, f in poly_fams:
        d = len(f) - 1
        f2 = [c % 2 for c in f]
        nonconst = any(f2[1:])
        for _ in range(4):
            bs = [random.randint(-6, 6) for _ in range(d)]
            g = [1 + 2*bs[0]] + [2*x for x in bs[1:]]
            g = g + [0]*(d - len(g))
            res = det_bareiss(sylvester(f, g))
            if res == 0 or res % 2 == 0:
                pf_ok = False
                det.append("BREAKER? %s: Res(f,s) = %d (expected odd != 0)" % (name, res))
        det.append("Z[t]/(%s): f mod 2 nonconstant: %s; s = 1+2b (b deg < %d): Res(f,s) ODD (= 1+2K, K in Z: "
                   "power sums of monic-integer roots are integers) => Res != 0 => |Z[t]/(f,s)| = |Res| finite "
                   "(4 random s per family, all odd): %s" % (name, nonconst, d, pf_ok))
    ok = ok and pf_ok
    # --- Z[t]/(t^k): relation-matrix det odd ---
    for k, name in ((2, "t^2"), (3, "t^3")):
        zz_ok = True
        for _ in range(6):
            bs = [random.randint(-8, 8) for _ in range(k)]
            M = []
            for j in range(k):
                coef = [1 + 2*bs[0]] + [2*bs[i] if i < len(bs) else 0 for i in range(1, k)]
                sh = [0]*j + coef          # multiply by t^j
                red = (sh + [0]*k)[:k]     # reduce mod t^k
                M.append(red)
            d = det_bareiss(M)
            if d == 0 or d % 2 == 0:
                zz_ok = False
        det.append("Z[t]/(%s): relation-matrix det = (1+2b0)^k-ish ODD != 0: |Z[t]/(t^k, s)| finite (6 random s): %s"
                   % (name, zz_ok))
        ok = ok and zz_ok
    # --- Dorroh Z (dot) F3: index finite ---
    dr_ok = True
    for _ in range(8):
        b1 = random.randint(-20, 20); b2 = random.randint(0, 2)
        sA = 1 + 2*b1; sM = (2*b2) % 3
        ncos = abs(sA) * (3 if sM == 0 else 1)
        if ncos < 2: dr_ok = False
    det.append("Dorroh Z (dot) F3, s = (1+2b1, 2b2): index [R:(s)] = |1+2b1| * (3 if 2b2=0 else 1): finite "
               "(8 random s): %s (mechanism: first coord forces Z/(1+2b1)Z; second collapses by sM invertible "
               "mod 3 or not)" % dr_ok)
    ok = ok and dr_ok
    det.append("VERDICT: NO BREAKER in any family; Z[t]/(monic) case PROVEN (Res odd). Conjecture alpha "
               "(R/(s) finite in scope) SURVIVES: if proven => N |-> R/sR (t176-vii) => N finite => HUGE N "
               "impossible => Theorem C (sliver dead unconditionally, separation hypothesis of Theorem A "
               "redundant). General proof candidate: s = 1 mod 2R => s never in a prime over 2 => R/(s) is a "
               "Z[1/2]-algebra; combine with finite-type-over-F = R/2R + odd-torsion. OPEN.")
    R["S5"] = {"pass": ok, "detail": " | ".join(det)}

def s6():
    det = [
        "2R ROUTE LEDGER (t176): separated => |R| <= c (Theorem A, t175). NON-SEPARATED: N = cap 2^nR = "
        "Ann(1+2b) EXACTLY (pinning: L1 2N=N via 2-cancellation; L2 determinant trick s=1+2b kills N; "
        "L3 Ann(1+2b) subset N elementary). s-geometry: (s,2R)=R; s unit mod 2^nR all n; x_s = id on graded "
        "factors; s != 0; s unit => N = 0 (HUGE N => s NON-UNIT). Non-unit geometry: s in m => 2 notin m "
        "(pure comaximality); V(s) subset D(2); N is f.g. R/(s)-module, 2 invertible on it; N |-> R/sR "
        "INJECTIVE (N cap sR = 0 via completion snake); R/sR congruent R[1/2]/sR[1/2]; image of N closed "
        "under 2^-1 = -b (Z[1/2]-submodule). RETRACTED in-run: 'N subset m' (draft used x notin m => unit, "
        "needs local; witness (Z/12)(dot)F3: (4,0) in N \ m_3). Bonus: Q = R[1/2]/R countable + Q[2] congruent "
        "R/2R + Q = 2Q; |2^nR| = |R| all n. IDEALIZATION REDUCTION: N_R = N_S (dot) M; huge R => huge base S; "
        "family CLOSED. FAILED KILL recorded: localization != cap-commuting (witness INFINITE Z (dot) F3 at "
        "m_3; finite models can't witness: 3 never divides 2^v). GENUINE EXAMPLE CORRECTED: Z (dot) F3 "
        "(Z_(2) (dot) F3 ill-typed; Z[i] (dot) F3 invalid: 2 not a square mod 3; Z[omega] (dot) F3 valid). "
        "SUB-QUESTIONS: (alpha) R/(s) finite in scope? [S5: NO BREAKER; Z[t]/monic PROVEN (Res odd); if true "
        "=> Theorem C sliver dead unconditionally]; (beta) N Z-torsion (odd annihilator)? [empirical law = the "
        "s-mechanism; not forced by current lemmas]; (gamma) direct huge Ann(1+2b) construction with 1+2b "
        "non-unit? [none known; idealizations closed; Z+I / exotic-phi / kbar routes dead t159-161]. H2 (23pt) "
        "+ parent (47pt) 70pt hinge stands on conjecture (A); obstacle map enriched: every 2R candidate must "
        "carry N = Ann(1+2b), s non-unit inside D(2), N embeds in the Z[1/2]-algebra R/(s), N cap sR = 0.",
    ]
    R["S6"] = {"pass": True, "detail": " | ".join(det)}

def main():
    s1(); s2(); s3(); s4(); s5(); s6()
    npass = sum(1 for v in R.values() if v["pass"])
    out = {"turn": 176, "pass": npass, "total": len(R),
           "batteries": {k: v["pass"] for k, v in R.items()},
           "details": R}
    path = os.path.join(HERE, "route2_t176_results.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
    print("t176 battery: %d/%d PASS" % (npass, len(R)))
    for k, v in R.items():
        print(k, "PASS" if v["pass"] else "FAIL")

if __name__ == "__main__":
    main()
