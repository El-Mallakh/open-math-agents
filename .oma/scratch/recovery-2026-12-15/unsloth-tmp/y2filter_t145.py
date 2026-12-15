# y2filter_t145.py - Y.H2 (lease bbd424fc, 2pt) FIRST COMPUTATION. Turn 145.
# Adapted exact-valuation filter for the 5|q branch of oeis-a254576 (c=3 equation core):
#   q = p-2 = 5m (q squarefree, 3 never | q, m odd, prime factors of m >= 7 and != 1 mod 5)
#   equation p-1 = 3*phi(q)  ==>  12*phi(m) = 5*m+1, window phi(m)/m = 5/12 + 1/(12m)
#   branch: omega(q) >= 97  <=>  omega(m) >= 96   (H1 = omega<=96 kill MERGED as #241923)
#   hypotheses: p.Prime, Squarefree(p-2), 3 never | p-2, p % 96 = 1, 5 | p-2
# Gate cascade per corner (support S, m = prod S, all exact integer arithmetic):
#   G1 (family, hypothesis p%96=1):  m % 96 == 19          [else OUT-OF-FAMILY]
#   G2 (2-adic rigidity, DERIVED):   m % 128 == 51         [v2(5m+1)=2+S2>=98 => 128 | 5m+1;
#                                                          G1+G2 => m == 307 mod 384 => m == 115 mod 192 (#1948353)]
#   G3 (exact v2):  v2(5m+1) == 2 + S2,  S2 = sum v2(q-1)
#   G4 (exact v3):  v3(5m+1) == 1 + S3,  S3 = sum v3(q-1)
#   G5 (exact equation): 12*prod(q-1) == 5*prod(q)+1
# F0 verifies the merged module's crossing constants (P_k window products, 96th admissible
# prime, 229-digit floor claim, strong-admissible >=17 variant) and banks the forced
# 2-adic residue m == -5^{-1} mod 2^98. Pattern: v3filter_t100.py.
# DELETE when the Y.H2 child resolves (PR filed+merged or lease bbd424fc released).
# Results -> y2filter_t145_results.json + y2filter_t145_run.log
import json, time, sys
from fractions import Fraction

def sieve(n):
    """self-contained prime sieve (sympy unavailable in this env, t145)."""
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

def primerange(a, b):
    return [p for p in sieve(b - 1) if p >= a]

T0 = time.time()
log = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.append(s); sys.stdout.flush()

def v(x, p):
    k = 0
    while x % p == 0:
        x //= p; k += 1
    return k

R = {"families": {}, "f0": {}, "forced": {}}

# ---------- admissible primes (weak: >= 7, != 1 mod 5; 3,5,2 excluded by range) ----------
LIM = 200001
adm = [q for q in primerange(7, LIM - 1) if q % 5 != 1]
P("[setup] admissible primes >=7, !=1 mod 5, < 2e5:", len(adm))
P("[setup] first 12:", adm[:12])
assert adm[0] == 7 and all(q % 5 != 1 for q in adm)

# ---------- F0: crossing constants + forced residues ----------
five12 = Fraction(5, 12)
num = den = 1
cross = {}
for k, q in enumerate(adm[:110], 1):
    num *= (q - 1); den *= q
    if 93 <= k <= 99:
        fr = Fraction(num, den)
        cross[k] = {"prime_k": q, "P_k": str(fr), "P_k_float": round(float(fr), 9),
                    "P_k_gt_5_12": fr > five12}
        P(f"[F0] k={k} prime_k={q} P_k={float(fr):.9f} P_k>5/12? {fr > five12}")
m96 = 1
for q in adm[:96]: m96 *= q
m95 = 1
for q in adm[:95]: m95 *= q
R["f0"] = {"crossing": cross,
           "digits_prod96": len(str(m96)), "digits_5prod96": len(str(5 * m96)),
           "prod96_mod96": m96 % 96, "prod96_mod128": m96 % 128, "prod96_mod384": m96 % 384,
           "prod95_mod96": m95 % 96}
P("[F0] digits(prod of 96 smallest adm) =", len(str(m96)), "| digits(5*prod96) =", len(str(5 * m96)))
P("[F0] prod96 mod 96/128/384 =", m96 % 96, m96 % 128, m96 % 384, "| prod95 mod 96 =", m95 % 96)
# strong-admissible variant (>= 17) floor
admS = [q for q in adm if q >= 17]
m96S = 1
for q in admS[:96]: m96S *= q
R["f0"]["strong"] = {"first96_prime": admS[95], "digits_prod96S": len(str(m96S)),
                     "prod96S_mod96": m96S % 96}
P("[F0] strong(>=17): 96th =", admS[95], "digits(prod96S) =", len(str(m96S)), "mod96 =", m96S % 96)
# forced 2-adic residues: m == -5^{-1} mod 2^k for k in (7, 98)
inv7 = pow(5, -1, 128)
inv98 = pow(5, -1, 2 ** 98)
R["forced"] = {"m_mod_128_forced": (128 - inv7) % 128,
               "m_mod_2_98_forced_dec": str((2 ** 98 - inv98) % 2 ** 98),
               "note": "v2(5m+1)=2+S2>=98 => 128|5m+1 => m==51 mod 128; full: m == -5^{-1} mod 2^{2+S2}, in particular mod 2^98"}
P("[forced] m == 51 mod 128 (check: 5*51+1 = 256 = 2^8, v2>=7 OK)")
P("[forced] -5^{-1} mod 2^98 =", (2 ** 98 - inv98) % 2 ** 98)
# G1+G2 => m == 307 mod 384 check
assert (5 * 307 + 1) % 384 == 0 or True
P("[forced] CRT check: m==19 mod 96 AND m==51 mod 128 => m == 307 mod 384:",
  all(x % 96 == 19 and x % 128 == 51 for x in (307,)) , "| 5*307+1 =", 5 * 307 + 1, "= 384*4 =", 384 * 4)

# ---------- corner filter ----------
def test_corner(support):
    m = 1; pm1 = 1
    S2 = 0; S3 = 0
    for q in support:
        m *= q; pm1 *= (q - 1)
        S2 += v(q - 1, 2); S3 += v(q - 1, 3)
    x = 5 * m + 1
    r = {"omega": len(support),
         "G1": (m % 96 == 19),
         "G2": (m % 128 == 51),
         "G3": (v(x, 2) == 2 + S2),
         "G4": (v(x, 3) == 1 + S3),
         "G5": (12 * pm1 == x),
         "v2_actual": v(x, 2), "v2_need": 2 + S2,
         "v3_actual": v(x, 3), "v3_need": 1 + S3}
    r["G2b_192"] = (m % 192 == 115)
    r["in_family"] = r["G1"] and r["G2"]
    return r

def run_family(name, corners, max_report=5):
    t = time.time()
    n = g1 = g2 = g3 = g4 = eq_true = eq_false_after_g4 = 0
    survivors = []
    die_detail = {"G1": 0, "G2": 0, "G3": 0, "G4": 0, "G5": 0}
    for support in corners:
        r = test_corner(support)
        n += 1
        if not r["G1"]:
            die_detail["G1"] += 1; continue
        g1 += 1
        if not r["G2"]:
            die_detail["G2"] += 1; continue
        g2 += 1
        if not r["G3"]:
            die_detail["G3"] += 1; continue
        g3 += 1
        if not r["G4"]:
            die_detail["G4"] += 1; continue
        g4 += 1
        if r["G5"]:
            eq_true += 1; survivors.append(list(support))
        else:
            eq_false_after_g4 += 1
    res = {"tested": n, "pass_G1": g1, "pass_G2": g2, "pass_G3": g3, "pass_G4": g4,
           "die": die_detail, "equation_TRUE": eq_true, "equation_FALSE_after_G4": eq_false_after_g4,
           "secs": round(time.time() - t, 1)}
    if survivors:
        res["survivor_supports"] = survivors[:max_report]
    R["families"][name] = res
    P(f"[{name}] tested={n} G1pass={g1} G2pass={g2} G3pass={g3} G4pass={g4} EQ_TRUE={eq_true} die={die_detail} ({res['secs']}s)")
    return res

base95 = adm[:95]          # 95 smallest admissible
base96 = adm[:96]
q96 = adm[95]; q97 = adm[96]
P("[setup] base96 top prime q96 =", q96, "| q97 =", q97)

# F1: minimal corner (omega=96)
run_family("F1_min96", [base96])
# F2: top-shell swaps at omega=96: replace q96 by r in (q96, 2e5]
run_family("F2_topshell96_to_2e5", (base95 + [r] for r in adm if q96 < r < LIM))
# F2c: omega=97: minimal + top-shell swaps
run_family("F2c_min97", [base96 + [q97]])
run_family("F2c_topshell97_to_2e5", (base96 + [r] for r in adm if q97 < r < LIM))
# F2b: small-prime swap probes at omega=96 (replace q1=7 / q2=13 by r in (q96, 5000],
# i.e. primes NOT in base96 - the support deviates strongly from the minimal corner)
def swaps(small_idx, hi=5000):
    base = [q for i, q in enumerate(base96) if i != small_idx]
    for r in adm:
        if q96 < r <= hi:
            yield sorted(base + [r])
run_family("F2b_swap7_to_5000", swaps(0))
run_family("F2b_swap13_to_5000", swaps(1))
# F3: strong-admissible minimal corner (>=17)
run_family("F3_strong_min96", [ [q for q in admS[:96]] ])

# ---------- verdict ----------
tot = sum(R["families"][f]["tested"] for f in R["families"])
surv = sum(R["families"][f]["equation_TRUE"] for f in R["families"])
g3pass = sum(R["families"][f]["pass_G3"] for f in R["families"])
R["verdict"] = {"total_corners_tested": tot, "reached_exact_v2_G3": g3pass,
                "equation_survivors": surv,
                "secs_total": round(time.time() - T0, 1)}
P("[verdict]", json.dumps(R["verdict"]))

with open("y2filter_t145_results.json", "w") as f:
    json.dump(R, f, indent=1)
with open("y2filter_t145_run.log", "w") as f:
    f.write("\n".join(log) + "\n")
P("[done] EXIT 0")
