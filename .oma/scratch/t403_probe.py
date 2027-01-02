# t403 probe: 2029^2-world unitary-twin hunt + 157^2/342733^2 corners
# for oeis-a014197.R1.H2.R1.H2 (R11 candidate). Re-runnable.
# Unitary twin = T != B, prime(T) subset prime(B), phi(T) = phi(B).
# Unitary matters: primes(T) subset primes(B) + gcd(B,C)=1 forces
# gcd(T,C)=1 for ANY cofactor C - no gate hypotheses needed.
from sympy import factorint, isprime


def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r


def controlled_twins(target, allowed, exclude):
    """All n != exclude with phi(n) = target, prime(n) subset allowed.
    (t402 FIXED accumulation: higher-power branch multiplies n by cur.)"""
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


# sanity (t402 lesson: gate every DFS behind a known case)
assert 27 in controlled_twins(18, [3, 19], exclude=19)

# ---- re-check the banked t401 twin (non-unitary; gates {3,7}) ----
assert phi(3 * 7 * 13**4 * 2029**2) == phi(2029**2 * 13**3 * 157) == 1301794842816
print("banked twin re-checked: phi(3*7*13^4*2029^2) = phi(2029^2*13^3*157) = 1301794842816")

# ============ 2029^2-world: unitary twin hunt ============
SMALL = [2, 3, 7, 43, 13, 157, 1873, 2029, 24337, 342733]
results = {}
bases = {}
# multiplicity variants of the 2029^2 world core
for a in (1, 2, 3, 4):
    bases[f"2029^2*13^{a}"] = 2029**2 * 13**a
for b in (1, 2):
    bases[f"2029^2*13^3*157^{b}"] = 2029**2 * 13**3 * 157**b
for c in (1, 2):
    bases[f"2029^2*13^3*342733^{c}"] = 2029**2 * 13**3 * 342733**c
bases["2029^2"] = 2029**2
bases["2029^2*13^3*157*342733"] = 2029**2 * 13**3 * 157 * 342733
bases["2029^2*13^3*157*342733*24337"] = 2029**2 * 13**3 * 157 * 342733 * 24337
bases["2029^3*13^3*157"] = 2029**3 * 13**3 * 157
bases["2029^2*3^2*7^2*43^2"] = 2029**2 * 3**2 * 7**2 * 43**2   # 1806-absorbed
for name, B in bases.items():
    allowed = sorted(set(factorint(B)) | {p for p in SMALL if p in set(factorint(B))})
    allowed = sorted(set(factorint(B)))          # strictly unitary
    tw = controlled_twins(phi(B), allowed, exclude=B)
    results[name] = tw
    tag = "HIT" if tw else "none"
    print(f"  {name:38s} phi={phi(B):>24d}  unitary twins: {tag} {tw if tw else ''}")

# ============ corners (disjuncts 5,6 context: 2029||x, 13^3||x) ============
corner_bases = {
    "2029*13^3*157^2*342733": 2029 * 13**3 * 157**2 * 342733,
    "2029*13^3*157^2": 2029 * 13**3 * 157**2,
    "2029*13^3*342733^2": 2029 * 13**3 * 342733**2,
    "2029*13^3*157^2*342733*24337": 2029 * 13**3 * 157**2 * 342733 * 24337,
}
for name, B in corner_bases.items():
    allowed = sorted(set(factorint(B)))
    tw = controlled_twins(phi(B), allowed, exclude=B)
    results[name] = tw
    tag = "HIT" if tw else "none"
    print(f"  {name:38s} phi={phi(B):>24d}  unitary twins: {tag} {tw if tw else ''}")

hits = {k: v for k, v in results.items() if v}
print()
print("UNITARY HITS:", hits if hits else "NONE - all bases swap-blocked at the unitary level")


# ================= t403 R11 identity checks (back the kernel file) =====
print()
print("--- R11 identities ---")
# core phi identities (symbolic phi(2029^m) cancels on both sides)
assert phi(13**2) == 156 == phi(157)                                # S1/S10
assert phi(13 * 157) == 1872 == phi(1873)                           # S2
assert phi(13**2 * 157) == 24336 == phi(24337)                      # S3
assert phi(13**3 * 157) == 316368 == phi(3 * 7 * 13**4)             # S4 (t401 banked)
assert phi(13) == 12 == phi(21)                                     # S9
# S8 symbolic: phi(3*2^(a-1)) = phi(2^a) for a >= 2
for a in range(2, 40):
    assert phi(3 * 2**(a - 1)) == phi(2**a) == 2**(a - 1), a
print("S1/S2/S3/S4/S9/S10 core identities + S8 symbolic 2-adic identity OK")
# hne facts
assert 13**2 != 157 and 1873 != 13 * 157 and 24337 != 13**2 * 157
assert 3 * 7 * 13**4 != 13**3 * 157 and 21 != 13
print("hne facts OK")
# S8: 3*2^(m-1) != 2^m
assert all(3 * 2**(m - 1) != 2**m for m in range(2, 40))
print("S8 hne OK")

# ============ case-tree routing simulation (exhaustiveness) ============
# Simulate thirteen8_of_deep5's 2029^2-world subtree over the flag grid
# e (13-multiplicity, 0..3 given 13^4 routed away), f (157), gates.
# Returns which disjunct/closure the wire routes to.
def route(e, f, g3, g7, g1873, g24337, g342733, par):
    # par in {'odd','two','four'}  (v_2 = 0, 1, >=2)
    # pre-routed: 13^4 -> disj 13^4; 157^2 -> disj 157^2; 24337 -> disj 24337
    assert not g24337, "24337|x routed to old disjunct 3"
    assert e <= 3
    if g3:
        if f:  # 157 || x
            if e == 1:
                return "R1" if g1873 else "S2"
            if e == 2:
                return "S3"
            if e == 3:
                return "R2"
            assert e == 0
            return "S1"
        else:  # 157 never
            if e == 1 or e == 3:
                return "R4"
            if e == 2:
                return "S10"
            # e == 0
            if par == "four":
                return "R3"
            return "S7" if par == "two" else "S6"
    else:  # 3 never
        if par == "four":
            return "S8"
        if f:  # 157 || x
            if e == 1:
                return "R1" if g1873 else "S2"
            if e == 2:
                return "S3"
            if e == 3:
                return "R2" if g7 else "S4"
            return "S1"
        else:
            if e == 1:
                return "R6" if g7 else "S9"
            if e in (2, 3):
                return "S10" if e == 2 else "R5"
            return "S7" if par == "two" else "S6"

closures = {"S1","S2","S3","S4","S6","S7","S8","S9","S10"}
residuals = {"R1","R2","R3","R4","R5","R6"}
tally = {}
for e in range(4):
    for f in (0, 1):
        for g3 in (0, 1):
            for g7 in (0, 1):
                for g1873 in (0, 1):
                    for par in ("odd", "two", "four"):
                        r = route(e, f, g3, g7, g1873, 0, 0, par)
                        assert r in closures | residuals, (e, f, g3, g7, par, r)
                        tally[r] = tally.get(r, 0) + 1
print("routing simulation OK - every world routes to a closure or residual:")
for k in sorted(tally):
    print(f"  {k}: {tally[k]} worlds")
n_close = sum(v for k, v in tally.items() if k in closures)
n_res = sum(v for k, v in tally.items() if k in residuals)
print(f"closed worlds: {n_close}, residual worlds: {n_res}, "
      f"closure fraction {n_close/(n_close+n_res):.1%}")
print("ALL T403 PROBES PASS")
