# t293 pre-check: the descent-kill assembly arithmetic (exact integers, dependency-free)
# 1. CRT: m%32=31 & m%3=2 => m%96=95 (the omega goal)
# 2. nested-mod flattening: (m%96)%32 = m%32, (m%96)%3 = m%3 (the e2/e3 route)
# 3. two-adic: odd squarefree m, w(m)>=5 => 2^5 | phi(m)  (and the full 2^w | phi(m))
# 4. L-split / cofactor-card re-check on random nodes
import random
random.seed(293)

N = 1000000
phi = list(range(N + 1))
for p in range(2, N + 1):
    if phi[p] == p:
        for q in range(p, N + 1, p):
            phi[q] -= phi[q] // p

def factorize(x):
    fs = {}
    d = 2
    while d * d <= x:
        while x % d == 0:
            fs[d] = fs.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fs[x] = fs.get(x, 0) + 1
    return fs

def prime_factors(x):
    return sorted(factorize(x).keys())

# --- 1+2. CRT + nested mods over all residues
fail = 0; n_crt = 0
for m in range(0, 200000):
    if (m % 96) % 32 != m % 32 or (m % 96) % 3 != m % 3:
        fail += 1
    if m % 32 == 31 and m % 3 == 2:
        n_crt += 1
        if m % 96 != 95:
            fail += 1
print(f"[1+2] CRT + nested-mod: {n_crt} premise cases, {fail} failures")

# --- 3. two-adic: collect odd squarefree omega>=5 nodes by scan, then sample
pool = []
for m in range(3, N, 2):
    fs = factorize(m)
    if len(fs) >= 5 and all(v == 1 for v in fs.values()):
        pool.append(m)
        if len(pool) >= 20000:
            break
sample = random.sample(pool, min(1000, len(pool)))
fails = 0; tested = 0; maxw = 0; minw = 99
for m in sample:
    fs = factorize(m)
    w = len(fs)
    if w < 5 or any(v > 1 for v in fs.values()) or m % 2 == 0:
        fails += 1; continue
    tested += 1
    minw = min(minw, w); maxw = max(maxw, w)
    if phi[m] % (2 ** 5) != 0: fails += 1
    if phi[m] % (2 ** w) != 0: fails += 1
print(f"[3] two-adic: {tested} samples (omega in [{minw},{maxw}]), {fails} failures")

# --- 4. L-split + cofactor card (the t292 substrates, re-check)
fails4 = 0; tested4 = 0
small_primes = [p for p in range(2, 600) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
pool4 = [m for m in sample if factorize(m) and all(v == 1 for v in factorize(m).values())]
for m in pool4[:300]:
    r = random.choice(small_primes)
    fs = factorize(m)
    if r in fs: continue
    n = r * m
    tested4 += 1
    Ln = len([q for q in prime_factors(n) if q > 541])
    Lm = len([q for q in prime_factors(m) if q > 541])
    if Ln != Lm + (1 if r > 541 else 0): fails4 += 1
    if len(prime_factors(n)) != len(prime_factors(m)) + 1: fails4 += 1
print(f"[4] L-split/card: {tested4} nodes, {fails4} failures")

ok = (fail == 0 and fails == 0 and fails4 == 0 and tested > 500 and tested4 > 100)
print("PRE-CHECK:", "PASS - zero failures" if ok else "FAIL")
