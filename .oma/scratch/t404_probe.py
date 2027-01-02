# t404 probe: B-absorption gate-chase for the SHARP residuals.
# After the parity shrink (S6/S7 close every not-4|x world), the open
# worlds all have 4|x. For each world, D = product of FULL-POWER blocks
# (fixed-exponent primes exactly as the world states; absorbed gate
# powers concretely), and we hunt twins T != D with phi(T) = phi(D) and
# support(T) subset primes(D) U never-primes(W)  (never primes are safe:
# they divide neither D nor C; primes of D are safe by full absorption).
# 2029^m (m>=2) is NOT in the base - it lifts symbolically via
# swap2029_world. Re-runnable.
from sympy import factorint


def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r


def controlled_twins(target, allowed, exclude):
    """All n != exclude with phi(n) = target, prime(n) subset allowed."""
    sols = []

    def dfs(i, t, n):
        if t == 1:
            if n != exclude:
                sols.append(n)
            return
        if i == len(allowed):
            return
        p = allowed[i]
        dfs(i + 1, t, n)                     # skip p
        if t % (p - 1) == 0:                 # p^1
            dfs(i + 1, t // (p - 1), n * p)
        pk, cur = p - 1, p                   # p^k, k >= 2
        while t % (pk * p) == 0:
            pk *= p
            cur *= p
            dfs(i + 1, t // pk, n * cur)

    dfs(0, target, 1)
    return sorted(set(sols))


# sanity gates (banked lessons)
assert 27 in controlled_twins(18, [3, 19], exclude=19)
assert phi(3 * 7 * 13**4) == phi(13**3 * 157)          # banked S4 twin
assert phi(12) == phi(8) == 4                          # R3 hand-check
assert phi(36) == phi(13) == 12                        # R3 c=2 hand-check

hits = []


def hunt(tag, D, allowed, never):
    assert all(p in set(allowed) for p in factorint(D)), f"support leak {tag}"
    tw = controlled_twins(phi(D), allowed, exclude=D)
    for T in tw:
        extra = sorted(set(factorint(T)) - set(factorint(D)) - set(never))
        tagline = f"{tag:22s} D={D:>12d} phi={phi(D):>10d} -> T={T:<10d} extra={extra}"
        print(tagline)
        hits.append((tag, D, T))
    if not tw:
        print(f"{tag:22s} D={D:>12d} phi={phi(D):>10d} -> (none)")


# ---- W1 (R1'): 13||x, 157||x, 1873|x, 4|x, never={24337} ----
for a in (2, 3):
    for v in (1, 2):
        D = 2**a * 13 * 157 * 1873**v
        hunt(f"W1 1873absv={v}", D, [2, 13, 157, 1873, 24337], [24337])
    # variant: 1873 left in C, T must avoid 1873
    D = 2**a * 13 * 157
    hunt(f"W1 no1873 a={a}", D, [2, 13, 157, 24337], [24337])

# ---- W2a (R2', 3|x): 13^3||x, 157||x, 3|x, 4|x ----
for a in (2, 3):
    for c in (1, 2):
        D = 2**a * 13**3 * 157 * 3**c
        hunt(f"W2a 3abs c={c}", D, [2, 3, 13, 157, 24337], [24337])
    D = 2**a * 13**3 * 157
    hunt(f"W2a no3 a={a}", D, [2, 13, 157, 24337], [24337])

# ---- W2b (R2', 7|x): 13^3||x, 157||x, 7|x, 4|x ----
for a in (2, 3):
    for c in (1, 2):
        D = 2**a * 13**3 * 157 * 7**c
        hunt(f"W2b 7abs c={c}", D, [2, 7, 13, 157, 24337], [24337])
    D = 2**a * 13**3 * 157
    hunt(f"W2b no7 a={a}", D, [2, 13, 157, 24337], [24337])

# ---- W3 (R3): 13/157/24337 never, 3|x, 4|x ----
for a in (2, 3):
    for c in (1, 2, 3):
        D = 2**a * 3**c
        hunt(f"W3 a={a} c={c}", D, [2, 3, 13, 157, 24337], [13, 157, 24337])

# ---- W4 (R4'): 13^e (e=1..3), 3|x, 157/24337 never, 4|x ----
for e in (1, 2, 3):
    for a in (2, 3):
        for c in (1, 2):
            D = 2**a * 13**e * 3**c
            hunt(f"W4 e={e} c={c}", D, [2, 3, 13, 157, 24337], [157, 24337])

print()
print(f"total twin hits: {len(hits)}")
