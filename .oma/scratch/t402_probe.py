# t402 probe: the 1873 gate-chase for oeis-a014197.R1.H2.R1.H2 (R10).
# Exhaustive controlled-set DFS (FIXED accumulation bug) + full
# single-gate scan. All claims kernelized in R10.lean.
# Re-runnable: python t402_probe.py
from sympy import factorint, isprime


def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r


def controlled_twins(target, allowed, exclude):
    """All odd n != exclude with phi(n) = target, prime(n) subset allowed.
    FIXED (t402): the higher-power branch must accumulate n * cur, not cur.
    An earlier variant passed `cur` and produced BOGUS twins (the e=2/e=3
    'twins' were artifacts). Sanity-check below catches the class."""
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


# sanity: phi(27) = 18; 27 = 3^3 must be found; bogus-DFS would miss it
assert 27 in controlled_twins(18, [3, 19], exclude=19)
assert controlled_twins(phi(2029 * 13**3 * 157 * 342733),
                        [13, 2029, 157, 342733],
                        exclude=2029 * 13**3 * 157 * 342733) == []  # t401 re-check
print("sanity OK (fixed DFS + t401 zero-unitary re-check)")

# ================= THE KERNELIZED TWIN (R10) =================
B4 = 2029 * 13**3 * 157 * 342733          # = 239865439891753
T = 13**5 * 1873 * 342733                 # = 238347423339337
assert phi(T) == phi(B4) == 219894898998528
assert factorint(T) == {13: 5, 1873: 1, 342733: 1}
assert phi(13**5) == 342732
assert 342732 * 1872 == 641594304
assert 641594304 * 342732 == 219894898998528
print("R10 twin OK: phi(13^5*1873*342733) = phi(B4) = 219894898998528")
# design point: base EXCLUDES 24337 (24337-powers stay in C, harmless);
# twin avoids 157, 2029, 24337 -> needs only 1873-never as gate.

# ============ BLOCKED: the 1873 | x worlds (honest residual) ============
ctrl6 = [13, 2029, 157, 342733, 24337, 1873]
ctrl5 = [13, 2029, 157, 342733, 1873]   # B4-route: 24337 | C guaranteed
for e in (1, 2, 3, 4):
    be = B4 * 1873**e
    assert controlled_twins(phi(be), ctrl5, exclude=be) == [], e
for e in (1, 2, 3):
    be5 = B4 * 24337 * 1873**e
    assert controlled_twins(phi(be5), ctrl6, exclude=be5) == [], e
print("blocked OK: zero controlled twins for B4*1873^e (e=1..4, 24337-free "
      "twins) and B4*24337*1873^e (e=1..3, ctrl6)")

# full single-gate scan: every prime q with q-1 | phi(base), q a DFS member
def prime_gates(target, excluded):
    f = factorint(target)
    divs = [1]
    for p, e in f.items():
        divs = [d * p**k for d in divs for k in range(e + 1)]
    return sorted({d + 1 for d in divs if isprime(d + 1)} - set(excluded))


be1 = B4 * 24337 * 1873          # e=1 world (B5-based, ctrl6)
t1 = phi(be1)
gates = prime_gates(t1, ctrl6)
hits = []
for g in gates:
    tw = controlled_twins(t1, ctrl6 + [g], exclude=be1)
    if tw:
        hits.append((g, tw))
assert len(hits) == 4 and all(g > 10**9 for g, _ in hits), hits
print(f"single-gate scan OK: {len(gates)} candidates, "
      f"{len(hits)} hits, all gates > 10^9 (min {min(g for g, _ in hits)})")

# B4-based gate scan (e=0): the three gate-{1873} twins exist; the other
# two are redundant alternatives to the kernelized one.
t4 = phi(B4)
g4 = prime_gates(t4, [13, 2029, 157, 342733, 24337])
hits4 = [(g, controlled_twins(t4, [13, 2029, 157, 342733, g], exclude=B4))
         for g in g4]
hits4 = [(g, tw) for g, tw in hits4 if tw]
assert any(T in tw for _, tw in hits4)
assert sorted(g for g, _ in hits4) == [1873, 9035786449]
print("B4 gate scan OK: gate twins {1873, 9035786449}; kernelized twin found")
print("ALL T402 PROBES PASS")
