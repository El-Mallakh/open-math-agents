# t307 pre-check: kernel-ized 34-prime census bridge. Independent recomputation
# (sieve + exact Fractions), cross-assert against t304/t305 banked literals,
# then emit t307_literals.json for the gen script. ALL asserts must pass.
import os, sys, json
sys.set_int_max_str_digits(1000000)
os.chdir(os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F

d304 = json.load(open("t304_literals.json"))
d305 = json.load(open("t305_corr_results.json"))

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

valid = [p for p in sieve(2000) if p > 541 and p % 13 != 1]
v34 = valid[:34]

# --- cross-asserts vs banked artifacts ---
assert v34[:33] == d304["bottom33"], "bottom33 mismatch vs t304"
assert valid[:40] == d305["valid_first40"], "valid list mismatch vs t305"
assert v34[33] == 773 and len([p for p in valid if p <= 773]) == 34
assert d305["census_0516"] == [34, 773] and d305["census_R_log"] == [34, 773]
# no valid prime in (541,557) other than none; 547/599 excluded by mod-13
assert 547 not in valid and 599 not in valid and valid[0] == 557
# strict increase + gaps: next valid after 773 is 787 (for comment accuracy)
assert all(v34[i] < v34[i+1] for i in range(33))
assert valid[34] == 787

# --- exact sums ---
TH = F(51607, 10**6)                      # the t306 analytic bridge threshold
S33 = sum((F(1,p) for p in v34[:33]), F(0))
S34 = sum((F(1,p) for p in v34), F(0))
assert S34 == S33 + F(1, 773)             # structural: bottom34 = bottom33 + {773}
# cross-check S33 against t304 banked exact fraction
assert (S33.numerator, S33.denominator) == (int(d304["bottom33_sum_n"]), int(d304["bottom33_sum_d"]))
m33 = TH - S33; m34 = S34 - TH
assert m33 > 0 and m34 > 0                # census: 33 insufficient, 34 sufficient
assert float(m33) > 1e-4 and float(m34) > 2e-4
# vs the TRUE analytic threshold R_log = -log(Pu)/c ~ 0.0516075020...
R_log_lo = F(516075020, 10**10)           # t305: R_log_float = 5.160750201632e-02; floor at 10 dp
assert S34 > R_log_lo > TH                # 34 primes clear even the true threshold
assert S33 < R_log_lo
# running-sum census reproduction: first k with run >= TH is 34
run = F(0); kfound = None
for i, p in enumerate(valid[:40], 1):
    run += F(1, p)
    if kfound is None and run >= TH: kfound = i
assert kfound == 34

out = {
  "valid34": v34, "next_valid": valid[34],
  "threshold": "51607/10^6",
  "S33_n": str(S33.numerator), "S33_d": str(S33.denominator), "S33_float": str(float(S33)),
  "S34_n": str(S34.numerator), "S34_d": str(S34.denominator), "S34_float": str(float(S34)),
  "margin33": str(m33), "margin33_float": f"{float(m33):.6e}",
  "margin34": str(m34), "margin34_float": f"{float(m34):.6e}",
  "S34_minus_Rloglo": str(S34 - R_log_lo), "S34_minus_Rloglo_float": f"{float(S34-R_log_lo):.6e}",
  "Rloglo_floor": "516075020/10^10",
  "census_k": 34, "pmax": 773,
}
json.dump(out, open("t307_precheck_results.json","w"), indent=1)
print("ALL ASSERTS CLEAN")
print("valid34 =", v34)
print("S33 =", out["S33_float"], " margin33 =", out["margin33_float"])
print("S34 =", out["S34_float"], " margin34 =", out["margin34_float"])
print("S33 n-digits:", len(out["S33_n"]), " d-digits:", len(out["S33_d"]))
print("S34 n-digits:", len(out["S34_n"]), " d-digits:", len(out["S34_d"]))
print("next valid after 773:", valid[34])
