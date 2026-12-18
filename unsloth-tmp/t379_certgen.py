# t379_bandC_k2_certgen.py -- MACHINE-CHECKABLE CERTIFICATE for Band-C k=2, m>=3 (omega 9..13).
# Emits .oma/scratch/bandC_k2_cert.json: per-skeleton classification + witness data.
#   death_pair : witness p in T with p | 2D  => p | LHS, RHS = 1 mod p  (complete 1-line proof)
#   cap_dead   : level i whose cap scan returns None (even x=41 fails the monotone inequality)
#   dfs        : per-level caps X_i; full search replayed by t379_certverify.py with caps+(C)
#                + exact leaf solve (NO (B), NO residue pre-filter) -> must find 0 solutions.
# Skeleton enumeration is IDENTICAL to t378 (same window filter); counts must match
# t378_result.log: w9:19d | w10:81d+1c+3f | w11:132d+1c+8f | w12:174d+1c+15f | w13:217d+2c+22f.
import json, time
from fractions import Fraction
from itertools import combinations
from bisect import bisect_left

small = [5,7,11,13,17,19,23,29,31,37]
greedy13 = [5,7,11,13,17,19,23,29,31,37,41,43,47]

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PRIMES = sieve(1000000)

def ratio(S):
    r = Fraction(1)
    for p in S: r *= Fraction(p, p-1)
    return r

def cap_X(i, m, nG, dG, hi=1000000):
    """Largest x >= 41 with x^i*(x+2)^(m-i)*dG > (x-1)^i*(x+1)^(m-i)*nG, else None."""
    last = None
    for x in range(41, hi+1):
        if x**i * (x+2)**(m-i) * dG > (x-1)**i * (x+1)**(m-i) * nG: last = x
        else: break
    return last

cert = {
  "meta": {
    "problem": "Band-C k=2 elimination, m>=3, omega=9..13 (oeis-a215486 H1 kit)",
    "generated": time.strftime("%Y-%m-%dT%H:%M:%S"),
    "generator": "t379_certgen.py",
    "verifier": "t379_certverify.py",
    "equation": "C*prod(x_i) = 2*D*prod(x_i-1) + 1, x_i >= 41 distinct primes, C=prod T, D=prod (p-1) over T",
    "positive_control": {"T": [587], "C": 587, "D": 308, "x1": 41, "w": 43,
      "note": "leaf solve must recover w=43; C*P2=24067, E=D2*Q2=24640, Dn=573, N=24639"}
  },
  "small": small, "greedy13": greedy13, "skeletons": []
}

per_w = {}
for w in range(9, 14):
    st = {"death_pair":0, "cap_dead":0, "dfs":0, "n":0}
    for t in range(0, 11):
        m = w - t
        if m < 3: continue
        gmax = ratio(greedy13[:t]) if t else Fraction(1)
        if gmax * Fraction(41,40)**m <= 2: continue
        Gp = 1
        for p in greedy13[:w]: Gp *= p-1
        hi = Fraction(2) + Fraction(1, Gp)
        for T in combinations(small, t):
            sr = ratio(T)
            if sr * Fraction(41,40)**m <= 2 or sr >= hi: continue
            C = 1; D = 1
            for p in T: C *= p; D *= p-1
            st["n"] += 1
            D2 = 2*D
            entry = {"omega": w, "t": t, "T": list(T), "m": m, "C": C, "D": D}
            wit = next((p for p in T if D2 % p == 0), None)
            if wit is not None:
                entry["cls"] = "death_pair"; entry["witness_p"] = wit
                st["death_pair"] += 1
            else:
                G = Fraction(D2, C); nG, dG = G.numerator, G.denominator
                caps = []; dead = None
                for i in range(1, m):
                    X = cap_X(i, m, nG, dG)
                    if X is None: dead = i; break
                    caps.append(X)
                if dead is not None:
                    entry["cls"] = "cap_dead"; entry["dead_level"] = dead
                    st["cap_dead"] += 1
                else:
                    entry["cls"] = "dfs"; entry["caps"] = caps
                    st["dfs"] += 1
            cert["skeletons"].append(entry)
    per_w[w] = st
    print("omega=%d: n=%d death=%d capdead=%d dfs=%d" % (w, st["n"], st["death_pair"], st["cap_dead"], st["dfs"]), flush=True)

tot = {k: sum(s[k] for s in per_w.values()) for k in ("n","death_pair","cap_dead","dfs")}
print("TOTAL:", tot, flush=True)
assert (tot["n"], tot["death_pair"], tot["cap_dead"], tot["dfs"]) == (676, 623, 5, 48), "count mismatch vs t378_result.log"

cert["per_omega"] = per_w
cert["totals"] = tot
with open("bandC_k2_cert.json", "w") as f:
    json.dump(cert, f)
print("WROTE bandC_k2_cert.json", flush=True)
