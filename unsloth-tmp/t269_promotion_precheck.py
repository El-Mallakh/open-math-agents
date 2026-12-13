#!/usr/bin/env python3
"""t269 pre-check (queue item v): can the re-entry cofactor C = 3*phi(m/r) - m/r
carry the GENUINE SUB-SOLUTION shape, closing the d >= 3 core by induction?

Core world: m squarefree, r | m prime, master identity 3*phi(m) = m + d, d >= 1.
Identities verified per instance (exact integers):
  (I1)  m/r + d = (r-1)*C
  (I2)  3*phi(m/r) + d = r*C
Promotion target: n' = q'*(m/r) a SOLUTION (n'+1 = 3*phi(n')), q' prime, q' !| m/r.
  ALGEBRA (Test 0): given 3*phi(m') = m' + C, m' squarefree, q' prime, q' !| m':
      n'+1 = 3*phi(n')   <=>   C*(q'-1) = m' + 1.
  So the promotion hinges on the SINGLE condition (STAR):  C | m/r + 1
  and by (I1):  (STAR)  <=>  C | d - 1.
Size (free in the core world): (r-1)*C = m'+d >= m'+1 = C*(q'-1)  =>  q' <= r
  =>  n' = q'*m' <= r*m' = m < k = q*m (descent well-founded for free).

Test 0: promotion algebra, random (m', q', C) triples with 3*phi(m') = m'+C.
Test 1: exhaustive squarefree sweep m <= 2e6, d = 3*phi(m)-m >= 1, d | m+1
        (descent instances): verify (I1),(I2); test (STAR) + the equivalence
        C | m'+1 <=> C | d-1 for every prime r | m; full sub-solution audit
        of every (STAR)-holder; classify by d and core-shape.
Test 2: random class-like squarefree m (products of random prime subsets >= 7),
        d >= 1: (STAR) rate + equivalence + (I1)/(I2) on ALL (instance, r) pairs.
"""
import random
from array import array

random.seed(254576)

# ---------------- Test 0: the promotion algebra ----------------
# n' = q*m'; phi(n') = (q-1)*phi(m') when q prime, q !| m', m' squarefree.
# Claim: n'+1 = 3*phi(n')  <=>  C*(q-1) = m'+1, where C = 3*phi(m')-m' (C >= 1).
def test0():
    mism = 0; tot = 0; star_holders = 0
    # small pool of m' with phi known: use the sieve below? No - Test 0 runs
    # standalone with tiny explicit m' values (phi computed by factorization).
    def phi_of(x):
        t = x; r = 1
        p = 2
        while p * p <= t:
            if t % p == 0:
                c = 0
                while t % p == 0:
                    t //= p; c += 1
                r *= (p - 1) * p ** (c - 1) if c >= 1 else 1
            p += 1
        if t > 1:
            r *= (t - 1)
        return r
    ms = [1, 2, 6, 10, 14, 22, 26, 34, 38, 46, 58, 62, 70, 74, 82, 86, 94,
          106, 118, 122, 134, 142, 146, 158, 166, 178, 194, 202, 206, 214,
          218, 226, 254, 262, 274, 278, 302, 314, 326, 334, 346, 362, 382,
          386, 394, 398, 406, 422, 446, 454, 458, 466, 478, 482, 502, 506,
          514, 518, 526, 538, 542, 554, 562, 566, 574, 578, 586, 614, 622,
          626, 634, 638, 662, 674, 694, 698, 706, 718, 734, 742, 758, 766,
          778, 794, 802, 806, 818, 838, 842, 862, 866, 874, 878, 886, 898]
    for mp in ms:
        C = 3 * phi_of(mp) - mp
        if C < 1:
            continue
        for q in range(2, 14):
            isp = q >= 2 and all(q % p for p in range(2, int(q ** 0.5) + 1))
            if not isp:
                continue
            if mp % q == 0:
                continue
            np_ = q * mp
            phi_np = (q - 1) * phi_of(mp)
            lhs = (np_ + 1 == 3 * phi_np)
            rhs = (C * (q - 1) == mp + 1)
            if lhs != rhs:
                mism += 1
                print(f"  T0 MISMATCH m'={mp} q={q} C={C}: sol={lhs} pair={rhs}")
            tot += 1
            if rhs:
                star_holders += 1
    print(f"Test 0: {tot} (m',q') pairs, mismatches = {mism}, pair-equation holders = {star_holders}")
    return mism == 0

# ---------------- sieve ----------------
N = 2_000_000
phi = array('i', [0]) * (N + 1)
spf = array('i', [0]) * (N + 1)
sqf = bytearray(N + 1)
phi[1] = 1
sqf[1] = 1
primes = []
for i in range(2, N + 1):
    if spf[i] == 0:
        primes.append(i); phi[i] = i - 1; spf[i] = i; sqf[i] = 1
    for p in primes:
        ip = i * p
        if ip > N:
            break
        spf[ip] = p
        if i % p == 0:
            phi[ip] = phi[i] * p
            sqf[ip] = 0
            break
        else:
            phi[ip] = phi[i] * (p - 1)
            sqf[ip] = sqf[i]
isp = bytearray(N + 2)
for p in primes:
    isp[p] = 1
isp[1] = 0

def factor_distinct(x):
    fs = []
    while x > 1:
        p = spf[x]
        fs.append(p)
        while x % p == 0:
            x //= p
    return fs

def omega_of(x):
    return len(factor_distinct(x))

# ---------------- Test 1: exhaustive descent-instance census ----------------
def test1():
    inst = []
    for m in range(1, N + 1):
        if not sqf[m]:
            continue
        d = 3 * phi[m] - m
        if d < 1:
            continue
        if (m + 1) % d:
            continue
        q = (m + 1) // d + 1
        qp = bool(isp[q]) if q <= N + 1 else all(q % p for p in primes if p * p <= q)
        inst.append((m, d, q, qp))
    print(f"Test 1: descent instances (squarefree m <= {N}, d >= 1, d | m+1): {len(inst)}")
    by_d = {}
    for (m, d, q, qp) in inst:
        by_d[d] = by_d.get(d, 0) + 1
    top = sorted(by_d.items())[:12]
    print(f"  d-histogram (first 12 values): {top}")
    core_shape = [(m, d, q) for (m, d, q, qp) in inst
                  if d >= 3 and qp and 3 * 1 and m % 3 != 0 and m % 5 != 0
                  and min(factor_distinct(m), default=99) >= 7]
    print(f"  CORE-SHAPE instances (d>=3, q prime, 3!|m, 5!|m, all factors >= 7): {len(core_shape)}")
    for (m, d, q) in core_shape[:20]:
        print(f"    m={m} d={d} q={q}")
    # per-instance re-entry audit
    pairs = 0; ident_fail = 0; eq_fail = 0; star_tot = 0; star_yes = 0
    star_detail = []
    d4_pairs = 0; d4_star = 0
    for (m, d, q, qp) in inst:
        if m == 1:
            continue
        for r in factor_distinct(m):
            mp = m // r
            C = 3 * phi[mp] - mp
            pairs += 1
            if d >= 4:
                d4_pairs += 1
            # (I1), (I2)
            if mp + d != (r - 1) * C or 3 * phi[mp] + d != r * C:
                ident_fail += 1
                print(f"  IDENT FAIL m={m} d={d} r={r}: C={C}")
            if C < 1:
                continue
            star = ((mp + 1) % C == 0)
            equiv = ((d - 1) % C == 0)
            if star != equiv:
                eq_fail += 1
                print(f"  EQ FAIL m={m} d={d} r={r} C={C}")
            star_tot += 1
            if d >= 4:
                d4_star += 1 if star else 0
            if star:
                star_yes += 1
                qpr = (mp + 1) // C + 1
                le_r = qpr <= r
                isqp = bool(isp[qpr]) if qpr <= N + 1 else all(qpr % p for p in primes if p * p <= qpr)
                ndvd = (mp % qpr != 0)
                npr = qpr * mp
                sol = (npr + 1 == 3 * (qpr - 1) * phi[mp])
                odd = (npr % 2 == 1)
                c3 = (npr % 3 != 0)
                c5 = (npr % 5 != 0)
                om = (omega_of(mp) + 1) if mp >= 1 else 1
                m96 = (npr % 96 == 95)
                lt = (npr < m)
                star_detail.append((m, d, r, mp, C, qpr, le_r, isqp, ndvd, sol,
                                    odd, c3, c5, om, m96, lt))
                print(f"  STAR m={m} d={d} r={r} m'={mp} C={C} q'={qpr} q'<=r:{le_r} "
                      f"q'prime:{isqp} q'!|m':{ndvd} solution:{sol} odd:{odd} 3!:{c3} 5!:{c5} "
                      f"omega(n')={om} n'%96=95:{m96} n'<m:{lt}")
    print(f"  (instance,r) pairs audited: {pairs}, identity failures: {ident_fail}, "
          f"equivalence failures: {eq_fail}")
    print(f"  (STAR) holders: {star_yes} / {star_tot} audited pairs (C >= 1)")
    print(f"  d >= 4 subset: {d4_star} / {d4_pairs} pairs pass (STAR)")
    return ident_fail == 0 and eq_fail == 0, star_detail, core_shape, len(inst)

# ---------------- Test 2: random class-like instances ----------------
def test2():
    pool1 = [p for p in primes if 7 <= p <= 100]
    pool2 = [p for p in primes if 7 <= p <= 500]
    stats = {"instances": 0, "pairs": 0, "star": 0, "ident_fail": 0, "eq_fail": 0,
             "cpos_fail": 0, "qle_r_fail": 0, "cd_le_d1": 0}
    ratios = []
    for pool, sizes, iters in ((pool1, range(3, 9), 15000), (pool2, range(2, 7), 15000)):
        for _ in range(iters):
            k = random.choice(list(sizes))
            S = random.sample(pool, k)
            m = 1
            for p in S:
                m *= p
            ph = 1
            for p in S:
                ph *= (p - 1)
            d = 3 * ph - m
            if d < 1:
                continue
            stats["instances"] += 1
            for r in S:
                mp = m // r
                phmp = ph // (r - 1)
                C = 3 * phmp - mp
                stats["pairs"] += 1
                if mp + d != (r - 1) * C or 3 * phmp + d != r * C:
                    stats["ident_fail"] += 1
                if C < 1:
                    stats["cpos_fail"] += 1
                    continue
                star = ((mp + 1) % C == 0)
                if star != ((d - 1) % C == 0):
                    stats["eq_fail"] += 1
                if star:
                    stats["star"] += 1
                    qpr = (mp + 1) // C + 1
                    if qpr > r:
                        stats["qle_r_fail"] += 1
                if C <= d - 1:
                    stats["cd_le_d1"] += 1
                if d >= 2 and len(ratios) < 200000:
                    ratios.append(C / (d - 1))
    print(f"Test 2 (random class-like, primes >= 7): {stats}")
    if ratios:
        ratios.sort()
        n = len(ratios)
        print(f"  C/(d-1) ratio: min={ratios[0]:.4g} p10={ratios[n//10]:.4g} "
              f"median={ratios[n//2]:.4g} p90={ratios[9*n//10]:.4g} max={ratios[-1]:.4g}")
    return stats

if __name__ == "__main__":
    print("=== t269 promotion pre-check (queue item v) ===")
    ok0 = test0()
    print()
    ok1, star_detail, core_shape, ninst = test1()
    print()
    stats2 = test2()
    print()
    print("=== VERDICT INPUTS ===")
    print(f"Test 0 (promotion algebra n' solution <=> C*(q'-1) = m'+1): {'OK' if ok0 else 'FAIL'}")
    print(f"Test 1 (census): identities+equivalence {'OK' if ok1 else 'FAIL'}; "
          f"instances={ninst}; core-shape instances={len(core_shape)}; "
          f"STAR holders={len(star_detail)}")
    print(f"Test 2 (random): pairs={stats2['pairs']} STAR={stats2['star']} "
          f"ident_fail={stats2['ident_fail']} eq_fail={stats2['eq_fail']} "
          f"C<1={stats2['cpos_fail']} q'>r={stats2['qle_r_fail']} C<=d-1={stats2['cd_le_d1']}")
