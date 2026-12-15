# t292 pre-check (exact integers, dependency-free): the DEFECT RECURSION for the pinned tree.
# Level structure: m1 = r2*m2 (r2 = top prime factor of m1, r2 not | m2),
#   D1 := 3*phi(m1) - m1, D2 := 3*phi(m2) - m2.
# Claims (the general-delta refactor of the t290 identities, delta := D1):
#   (R1) r2 * D2 = 3*phi(m2) + D1
#   (R2) D2 * (r2 - 1) = D1 + m2        [the defect recursion]
#   (R3) phi(m1) = (r2-1)*phi(m2)       [multiplicativity - the engine]
# Plus: (D) descent scan: D1 = 1 <=> 3*phi(m1) = m1+1 (m1 a solution);
#       (L) the |L| filter split and the cofactor card identity.
import random, time

def factor(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def phi_of(n):
    r, d = n, 2
    for p, e in factor(n).items():
        if r % p == 0:
            r -= r // p
    return r

def is_prime(n):
    if n < 2: return False
    d = 2
    while d * d <= n:
        if n % d == 0: return False
        d += 1 if d == 2 else 2
    return True

random.seed(292)
primes = [p for p in range(7, 2000) if is_prime(p)]

# --- (R1)(R2)(R3) on random level-2 nodes (exact Z identities; m1 factored independently) ---
t0 = time.time(); checked = 0
for _ in range(3000):
    r2 = random.choice(primes)
    m2 = random.randrange(2, 12000)
    fm2 = factor(m2)
    if r2 in fm2 or any(e > 1 for e in fm2.values()):   # r2 not | m2, m2 squarefree
        continue
    m1 = r2 * m2
    fm1 = factor(m1)                                    # independent factorization of m1
    if any(e > 1 for e in fm1.values()):                # m1 squarefree
        continue
    phi1, phi2 = phi_of(m1), phi_of(m2)
    assert phi1 == (r2 - 1) * phi2, ("R3", r2, m2)      # (R3) multiplicativity
    D1 = 3 * phi1 - m1                                  # Z value (off-tree may be negative; Z-exact)
    D2 = 3 * phi2 - m2
    assert r2 * D2 == 3 * phi2 + D1, ("R1", r2, m2)     # (R1)
    assert D2 * (r2 - 1) == D1 + m2, ("R2", r2, m2)     # (R2) the recursion
    checked += 1
print(f"R1/R2/R3 recursion: {checked} level-2 nodes, 0 failures ({time.time()-t0:.1f}s)")

# --- (D) descent scan: all m1 <= 3e6 with 3*phi(m1) - m1 = 1 (sieve phi) ---
N = 3 * 10**6
phi = list(range(N + 1))
for p in range(2, N + 1):
    if phi[p] == p:                       # p prime
        for m in range(p, N + 1, p):
            phi[m] -= phi[m] // p
sols = [m for m in range(1, N + 1) if 3 * phi[m] - m == 1]
print("D1=1 (solution) m1 <= 3e6:", sols,
      "| r1 = m1+2 prime:", [(m, m + 2, is_prime(m + 2)) for m in sols])

# --- (L)/(card) the |L| split + cofactor card on random (r, m) ---
t0 = time.time(); checkedL = 0
for _ in range(3000):
    r = random.choice(primes)
    m = random.randrange(2, 12000)
    fm = factor(m)
    if r in fm or any(e > 1 for e in fm.values()):
        continue
    fm1 = dict(fm); fm1[r] = fm1.get(r, 0) + 1
    if any(e > 1 for e in fm1.values()):
        continue
    Lm = sum(1 for q in fm if q > 541)
    Lm1 = sum(1 for q in fm1 if q > 541)
    assert Lm1 == Lm + (1 if r > 541 else 0), ("Lsplit", r, m)
    assert len(fm1) == len(fm) + 1, ("card", r, m)
    checkedL += 1
print(f"L-split + cofactor card: {checkedL} nodes, 0 failures ({time.time()-t0:.1f}s)")
print("ALL PRE-CHECKS PASS")
