# t305: analytic-corr sharpening pre-check for H2core F3 (exact Fraction arithmetic).
# Goal: replace t304's algebraic corr (547/546) with certified analytic c = 25023/25000,
# recovering R_log = (-log Pu)/c = 0.0516075... (t303's 0.051608 was 6-dp rounding).
# Method: alternating-series sandwich for log(1+x) (0<x<=1): S_K / S_{K+1} bracket the
# true value rigorously - NO floating point anywhere. All asserts must pass.
import os, sys, json
sys.set_int_max_str_digits(1000000)   # Python 3.13 int->str limit; fractions are huge
os.chdir(os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

d = json.load(open("t304_literals.json"))
P0 = F(int(d["P0n"]), int(d["P0d"]))
Pu = F(int(d["Pun"]), int(d["Pud"]))
B  = F(int(d["Bn"]), int(d["Bd"]))          # 1/3 + 1/(3*10^6)
assert B == (F(1,3) + F(1,3*10**6)) and Pu == B/P0

def log1p_alt(x, K):
    s = F(0); pw = F(1); partials = []
    for k in range(1, K+2):
        pw *= x
        term = pw / k
        s += term if k % 2 == 1 else -term
        partials.append(s)
    return partials[-2], partials[-1]       # rigorous bracket

K = 250
x = F(1, 546)                               # h(547) = 547*log(547/546) = 547*log(1+1/546)
lo, hi = log1p_alt(x, K)
h_lo, h_hi = 547*lo, 547*hi
c = F(25023, 25000)                         # 1.00092
assert h_hi < c and (h_hi - h_lo) < F(1, 10**100)

# Lean-friendly cubic bound: log(1+t) <= t - t^2/2 + t^3/3 on (0,1]
# (f = RHS - log(1+t): f(0)=0, f' = t^3/(1+t) >= 0). Instantiate t = 1/546:
t = F(1, 546)
cubic = 547*(t - t*t/2 + t**3/3)
assert h_hi <= cubic < c                    # h(547) <= cubic < c => -log(1-1/q) <= c/q for primes q>=547

xPu = (int(d["Pud"]) - int(d["Pun"])) / F(int(d["Pun"]))
lo2, hi2 = log1p_alt(xPu, 400)              # -log Pu = log(Pud/Pun)
R_log_lo, R_log_hi = lo2/c, hi2/c
assert R_log_lo > F(5160, 10**5) and R_log_lo > F(51607, 10**6)
R_clean = (1 - Pu)/c
assert R_clean > F(1,20)                    # clean Nat-decide form survives
R_alg = F(int(d["Rn"]), int(d["Rd"]))       # t304 algebraic bound

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
valid = [p for p in sieve(2000) if p > 541 and p % 13 != 1]   # L1 with 13 in S(n): 547, 599 excluded
assert 547 not in valid and 557 in valid and 599 not in valid

run = F(0); found = {}
for i, p in enumerate(valid, 1):
    run += F(1, p)
    for tag, R in (("R_clean", R_clean), ("R_log_exact", R_log_lo),
                   ("R_alg", R_alg), ("clean_0516", F(516,10**4)),
                   ("t303_05181", F(5181,10**5))):
        if tag not in found and run >= R:
            found[tag] = (i, p, run)

b33 = d["bottom33"]
run33 = sum((F(1,p) for p in b33), F(0))
assert run33 == F(int(d["bottom33_sum_n"]), int(d["bottom33_sum_d"]))
assert b33 == valid[:33]                    # t304's bottom33 == first 33 valid primes

out = {
 "c_num": c.numerator, "c_den": c.denominator,
 "h547_float": f"{float(h_hi):.17e}", "cubic_float": f"{float(cubic):.17e}",
 "neglogPu_float": f"{float(lo2):.17e}", "R_log_float": f"{float(R_log_lo):.17e}",
 "R_clean_float": f"{float(R_clean):.17e}", "R_alg_float": f"{float(R_alg):.17e}",
 "R_log_gt": "51607/10^6 exact (asserted)", "R_clean_gt": "1/20 exact (asserted)",
 "census_R_clean": list(found["R_clean"][:2]), "census_R_log": list(found["R_log_exact"][:2]),
 "census_0516": list(found["clean_0516"][:2]), "census_t303_05181": list(found["t303_05181"][:2]),
 "valid_first40": valid[:40], "K_used": [K, 400],
}
json.dump(out, open("t305_corr_results.json","w"), indent=1)
print("ALL ASSERTS CLEAN; c=%d/%d; R_log~%.10f; R_clean~%.10f; census R_clean->%d primes(..%d), R_log->%d primes(..%d)" %
      (c.numerator, c.denominator, float(R_log_lo), float(R_clean),
       found["R_clean"][0], found["R_clean"][1], found["R_log_exact"][0], found["R_log_exact"][1]))
