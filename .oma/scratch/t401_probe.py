# t401 probe: 2029-world case tree for oeis-a014197.R1.H2.R1.H2 (R9).
# Exhaustive inverse-totient enumeration (explicit stack DFS, t399-corrected).
# Anchors verified; all three twin claims re-checkable here.
from sympy import factorint, isprime

def inv_phi(t):
    """All n >= 1 with phi(n) = t."""
    if t == 0:
        return [0, 1]
    f = factorint(t)
    divisors = [1]
    for p, e in f.items():
        divisors = [d * p**k for d in divisors for k in range(e + 1)]
    cand = sorted({d + 1 for d in divisors if isprime(d + 1)})
    sols = []
    stack = [(0, t, 1)]
    while stack:
        ci, t_rem, n_cur = stack.pop()
        if t_rem == 1:
            sols.append(n_cur)
        if ci >= len(cand):
            continue
        p = cand[ci]
        stack.append((ci + 1, t_rem, n_cur))  # skip p
        pk = p - 1
        k = 1
        while t_rem % pk == 0:
            stack.append((ci + 1, t_rem // pk, n_cur * p**k))
            if t_rem % (pk * p) == 0:
                pk = pk * p
                k += 1
            else:
                break
    return sorted(set(sols))

def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r

# anchors (t399 DFS sanity)
assert 19 in inv_phi(18) and 27 in inv_phi(18)
assert 9237 in [n for n in inv_phi(6156) if n % 2 == 1]
print("anchors OK")

# THE THREE TWIN CLAIMS (kernelized in R9)
assert phi(157 * 13**4) == phi(2029 * 13**3) == 4112784          # TWIN 1
assert phi(13 * 342733) == phi(2029 * 13**3) == 4112784          # TWIN 2 (NEW)
assert phi(13**4 * 24337 * 342733) == \
       phi(2029 * 13**3 * 157 * 342733) == 219894898998528       # TWIN 3 (NEW)
assert phi(2029 * 13**3 * 157) == phi(13**4 * 24337) == 641594304  # core of TWIN 3
print("all three twin claims OK")

# TWIN 2 core identity: 12 * 342732 = 2028^2 (342732 = 2^2*3*13^4)
assert 12 * 342732 == 2028 * 2028
# TWIN 3 core identity: 2028*2028*156 = 26364*24336 (26364 = phi(13^4))
assert 2028 * 2028 * 156 == 26364 * 24336 == 641594304
print("core identities OK")

# 2029-world base preimages: only gate-1 twins are 157*13^4 and 13*342733
B = 2029 * 13**3
odd = [n for n in inv_phi(phi(B)) if n % 2 == 1 and n != B]
gated = sorted((len(set(factorint(n)) - {13, 2029}), n, factorint(n)) for n in odd)
print("2029-world odd twins (gate, n, factorization), first 4:")
for g in gated[:4]:
    print("  ", g)
assert gated[0][0] == 1 and gated[1][0] == 1
print("min gate = 1 confirmed (two gate-1 twins, both kernelized)")

# RESIDUAL: (2029 || x, 13^3 || x, 157 | x, 342733 | x) base
Bres = 2029 * 13**3 * 157 * 342733
tBres = phi(Bres)
print("residual base phi =", tBres)
# no unitary twin with primes in the controlled set {13, 2029, 157, 342733}
ctrl = {13, 2029, 157, 342733}
found = [n for n in inv_phi(tBres)
         if n % 2 == 1 and n != Bres
         and set(factorint(n)) <= ctrl]
assert found == [], found
print("residual: zero unitary twins in controlled set - BLOCKED confirmed")

# min-gate twin of the FULL residual (with 24337 | x): gate {1873}
Bfull = Bres * 24337
tBfull = phi(Bfull)
best = min(((len(set(factorint(n)) - {13, 2029, 157, 24337, 342733}), n,
             tuple(sorted(factorint(n))))
            for n in inv_phi(tBfull) if n % 2 == 1 and n != Bfull))
print("full-residual min-gate twin:", best)
assert best[0] == 1
# NOTE: with 342733 in the base the min-gate twin is 13^6*1201064537089
# (gate = the huge prime 1201064537089). The 1873 lead belongs to the
# 24337-world WITHOUT 342733:
assert phi(13**5 * 1873 * 24337) == phi(2029 * 13**3 * 157 * 24337)
print("t402 lead (24337-world, no 342733): 13^5*1873*24337 <-> 2029*13^3*157*24337")

# 2029^2 | x world: 2029-exact twins need 3-never/7-never (banked for t402)
B2 = 2029**2 * 13**3 * 157
t2 = phi(B2)
tw2 = [n for n in inv_phi(t2) if n % 2 == 1 and 2029 in factorint(n)]
print("2029^2-world twins containing 2029 (sample):")
for n in tw2[:3]:
    print("  ", n, factorint(n))
# the useful one: 3*7*13^4*2029^2 (needs 3-never, 7-never, 13^4-... )
assert phi(3 * 7 * 13**4 * 2029**2) == t2
print("banked: 3*7*13^4*2029^2 <-> 2029^2*13^3*157 (gates {3,7} + 13^4 issue)")
print("ALL T401 PROBES PASS")
