
# t399 probe: exhaustive inverse-totient enumeration with EXPLICIT STACK (fixes
# t398's recursion-limit DFS blowup). Candidate primes for phi(n) = t: p with
# (p-1) | t; exponent k with p^(k-1)*(p-1) | t. DFS over candidates ascending.
from sympy import factorint, primerange, isprime

def inv_phi(t):
    """All n >= 1 with phi(n) = t (explicit stack DFS)."""
    if t == 0:
        return [0, 1]  # phi(0) convention aside; not used
    # candidate primes p: (p-1) | t
    divs = {1}
    n_ = t
    # get all divisors of t via factorization
    f = factorint(t)
    divisors = [1]
    for p, e in f.items():
        divisors = [d * p**k for d in divisors for k in range(e + 1)]
    cand = sorted({d + 1 for d in divisors if isprime(d + 1)})
    # state: (index into cand, remaining t', current product n, allowed k cap from p^(k-1)|t')
    sols = []
    # stack items: (ci, t_rem, n_cur)
    stack = [(0, t, 1)]
    while stack:
        ci, t_rem, n_cur = stack.pop()
        if t_rem == 1:
            sols.append(n_cur)
            # also allow finishing (no more primes)
        if ci >= len(cand):
            continue
        p = cand[ci]
        # skip p entirely - MUST be pushed outside the while loop, else a prime
        # whose (p-1) does not divide t_rem kills the whole branch (t399 bug)
        stack.append((ci + 1, t_rem, n_cur))  # skip p
        # choose exponent k >= 1 for p: p^(k-1)*(p-1) | t_rem
        pk = p - 1
        k = 1
        while t_rem % pk == 0:
            new_t = t_rem // pk
            new_n = n_cur * p**k
            stack.append((ci + 1, new_t, new_n))  # p^k used, move on
            # higher powers: p^(k+1)-1*(p-1) = p^k*(p-1)
            if t_rem % (pk * p) == 0:
                pk = pk * p
                k += 1
            else:
                break
    return sorted(set(sols))


# ---- t400 probes ----
from sympy import factorint, isprime

def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r

# sanity anchors first (lesson: sanity-check the DFS)
a1 = inv_phi(18); assert 19 in a1 and 27 in a1 and 38 in a1 and 54 in a1, a1
a2 = [n for n in inv_phi(6156) if n % 2 == 1]
assert 9237 in a2 and 9747 in a2, a2
print("anchors OK")

# 1) 163^2 corner: phi(27*19*163^2)
B163sq = 27*19*163**2
t163sq = phi(B163sq)
print("B163sq =", B163sq, " phi =", t163sq, " (expect 8555544)")
sols = inv_phi(t163sq)
odd = [n for n in sols if n % 2 == 1 and n != B163sq]
print("163^2 corner: all sols:", len(sols), " odd twins (excl self):", odd)
for n in odd[:20]:
    print("   ", n, "=", factorint(n), " phi =", phi(n))

# 2) 52489 corner: B = 83619*52489, phi = 52488^2
B52 = 83619 * 52489
t52 = phi(B52)
print()
print("B52 =", B52, " phi =", t52, " (52488^2 =", 52488**2, ")")
print("isprime(3889) =", isprime(3889), " isprime(39367) =", isprime(39367))
C_cand = 3**3 * 3889 * 39367
print("3^3*3889*39367 =", C_cand, " phi =", phi(C_cand), " == t52?", phi(C_cand) == t52)
sols52 = inv_phi(t52)
odd52 = sorted(n for n in sols52 if n % 2 == 1 and n != B52)
print("52489 corner: all sols:", len(sols52), " odd twins:", len(odd52))
# gate analysis: in the corner world, primes 3,19,163,52489 divide x automatically
# (via 27|x, 19|x, 163|x, 52489|x); a twin's NON-automatic factor primes are its gates
auto = {3, 19, 163, 52489}
best = []
for n in odd52:
    fp = set(factorint(n).keys())
    gates = fp - auto
    best.append((len(gates), sorted(gates), n, factorint(n)))
best.sort()
for g, gates, n, f in best[:15]:
    print(f"    gates={g} {gates}  n={n} = {f}")
print("   ... total odd twins:", len(odd52), " min gate count:", best[0][0] if best else None)

# 3) HthirteenDeep2 side: phi^-1(26406) -- 26406 = phi(163^2) = 162*163
t13 = 26406
sols13 = inv_phi(t13)
odd13 = [n for n in sols13 if n % 2 == 1]
print()
print("phi^-1(26406): all:", sols13)
print("  odd:", odd13, " (163^2 =", 163**2, " phi =", phi(163**2), ")")
print("  cross-use check: phi(13^4) =", phi(13**4), "(= 26364, NOT 26406)")
