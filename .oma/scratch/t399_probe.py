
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

targets = {
    116964: "phi(27*19^3) = 18*6498, v_19>=3 world (t398 NOTES said 123444 - recheck)",
    52488:  "phi(513*163) = 324*162, the 163-world after SWAP-489 residual",
    3078:   "phi(3079), the 3079-world (swap9237 residual prime)",
    123444: "t398's quoted target (provenance check)",
}
for t, why in targets.items():
    sols = inv_phi(t)
    odd = [n for n in sols if n % 2 == 1]
    print(f"=== t = {t}  ({why})")
    print(f"  all solutions ({len(sols)}): {sols}")
    print(f"  odd solutions ({len(odd)}): {odd}")
    print(f"  factorizations: " + ", ".join(f"{n}={dict(factorint(n)) if n>1 else 1}" for n in odd[:12]))
    print()
