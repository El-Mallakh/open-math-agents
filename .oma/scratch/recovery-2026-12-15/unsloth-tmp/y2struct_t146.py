# y2struct_t146.py - Y.H2 STRUCTURAL VECTOR (lease bbd424fc, 2pt). Turn 146.
# Provable necessary conditions (hypothesis-FREE unless noted) for the 5|q family equation
#   12*phi(m) = 5*m + 1   (m squarefree odd, omega(m) >= 96, support = admissible primes
#   q >= 7 with q != 1 mod 5; context q_prob = p-2 = 5*m per merged module #237447):
# L1 PAIR-DIVISIBILITY KILL: distinct q,q' | m with q | q'-1  =>  q | phi(m) (q'-1 is a factor)
#    => q | 12*phi(m) = 5m+1; also q | m => q | 5m => q | 1. CONTRADICTION. (Giuga-type.)
#    Corollary: NO q | m may divide phi(m) => support must be pair-divisibility-free.
#    (New explicit gate for this family; module listed 'Giuga congruence system' as PLAN only.)
# L2 GIUGA SYSTEM: solution => phi(m) = (q-1)*phi(m/q) == -phi(m/q) (mod q) => 12*phi(m/q) == -1 (mod q) for ALL q|m.
# L3 PARITY: solution => v3(12phi(m)) = 1+S3 >= 1 => 3 | 5m+1 => m == 1 (mod 3) => #{q == 2 mod 3} EVEN.
#    (Subsumed by G1 since 19 mod 3 = 1, but L3 needs NO hypothesis - stronger lemma.)
# L5 MOD-5 PROFILE: solution => 12*phi(m) == 1 (mod 5) => phi(m) == 3 (mod 5) (2*3 = 6 == 1).
# Gates per corner (cheap->expensive, all exact integer arithmetic):
#    G1 (family, hypothesis p%96=1): m == 19 mod 96 | L3 parity | L5 profile | L1 pair-free
#    G2: m == 51 mod 128 (2-adic rigidity, derived t145) | G3: v2(5m+1) == 2+S2 | G4: v3 == 1+S3 | G5: equation
# Families: A = t145's 8 families RE-RUN with L1/L3/L5 + L2 failure profiles + residual census;
#    B = NEW BROAD random supports (answers the 'structured corners only' critique): W96 = 200k
#    random 96-subsets of the full admissible list, W97 = 100k random 97-subsets, D2 = 50k
#    depth-2 double swaps (base95 + 2 random primes > 733); seeded RNG (20261210).
#    C = closest-approach census: min |12phi(m)-(5m+1)| bit-length over ALL G1-passers + v2-gap stats.
#    B0 = base96 explicit bank: bad-pair enumeration (L1 mechanism demo on (7,29)), parity, profile.
# Pattern: y2filter_t145.py. DELETE when the Y.H2 child resolves (PR filed+merged or lease released).
# Results -> y2struct_t146_results.json ; stdout -> y2struct_t146_run.log (shell redirect).
import json, time, sys, random

T0 = time.time()
log = []
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.append(s); sys.stdout.flush()

def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]

def v(x, p):
    k = 0
    while x % p == 0:
        x //= p; k += 1
    return k

LIM = 200001
adm = [q for q in sieve(LIM - 1) if q >= 7 and q % 5 != 1]
N = len(adm)
admset = set(adm)
idx = {q: i for i, q in enumerate(adm)}
P("[setup] admissible primes >=7, !=1 mod 5, <", LIM, ":", N)

# index-aligned small-residue tables (cheap gates)
r96 = [q % 96 for q in adm]
r3 = [q % 3 for q in adm]
m5 = [(q - 1) % 5 for q in adm]

# BAD[q] = admissible r != q with r == 1 (mod q)  ->  L1 pair-divisibility partners
BAD = {}
for q in adm:
    BAD[q] = frozenset(r for r in range(2 * q + 1, LIM, q) if r in admset)
P("[setup] BAD precomputed; |BAD[7]| =", len(BAD[7]), "|BAD[13]| =", len(BAD[13]))

def cheap_gates(ix):
    """Returns (G1, L3, L5) for an index-support."""
    p96 = 1; p5 = 1; c3 = 0
    for i in ix:
        p96 = p96 * r96[i] % 96
        p5 = p5 * m5[i] % 5
        if r3[i] == 2: c3 += 1
    return (p96 == 19), (c3 % 2 == 0), (p5 == 3)

def heavy(sup):
    m = 1; phi = 1; S2 = 0; S3 = 0
    for q in sup:
        m *= q; phi *= (q - 1)
        S2 += v(q - 1, 2); S3 += v(q - 1, 3)
    return m, phi, S2, S3

def l1_violations(sup):
    S = set(sup)
    for q in sup:
        inter = S & BAD[q]
        if inter:
            return (q, min(inter))
    return None

def l2_fails(sup, phi):
    f = 0
    for q in sup:
        if (12 * (phi // (q - 1))) % q != (q - 1):
            f += 1
    return f

R = {"families": {}, "b0": {}, "global": {}}
GMIN = {"res_bits": None, "fam": None, "sup_head": None}   # closest-approach tracker

def run_family(name, corner_iter):
    t = time.time()
    n = g1 = l3 = l5 = l1c = g2 = g3 = g4 = eq = 0
    l2min = None; l2min_rigid = None; l2sum = 0; l2n = 0
    v2gap_min = None; v2gap_max = None
    for ix in corner_iter:
        sup = [adm[i] for i in ix]
        n += 1
        g1f, l3f, l5f = cheap_gates(ix)
        if not g1f:
            continue
        g1 += 1
        l3 += l3f; l5 += l5f
        m, phi, S2, S3 = heavy(sup)
        d = 12 * phi - (5 * m + 1)
        rb = abs(d).bit_length()
        if GMIN["res_bits"] is None or rb < GMIN["res_bits"]:
            GMIN.update(res_bits=rb, fam=name, sup_head=sup[:4])
        x = 5 * m + 1
        v2a = v(x, 2); v2n = 2 + S2
        gap = v2n - v2a
        v2gap_min = gap if v2gap_min is None else min(v2gap_min, gap)
        v2gap_max = gap if v2gap_max is None else max(v2gap_max, gap)
        l1v = l1_violations(sup)
        l1clean = (l1v is None)
        l1c += l1clean
        lf = l2_fails(sup, phi)
        l2sum += lf; l2n += 1
        l2min = lf if l2min is None else min(l2min, lf)
        if l1clean and l3f and l5f:
            l2min_rigid = lf if l2min_rigid is None else min(l2min_rigid, lf)
        if m % 128 == 51:
            g2 += 1
        if v2a == v2n:
            g3 += 1
            if v(x, 3) == 1 + S3:
                g4 += 1
                if d == 0:
                    eq += 1
                    P(f"[{name}] *** EQUATION SURVIVOR *** omega={len(sup)} sup={sup[:6]}...")
    res = {"tested": n, "pass_G1": g1, "of_G1_L3": l3, "of_G1_L5": l5,
           "of_G1_L1clean": l1c, "pass_G2": g2, "pass_G3": g3, "pass_G4": g4, "EQ_TRUE": eq,
           "l2_fail_min": l2min, "l2_fail_min_rigid": l2min_rigid,
           "l2_fail_mean": round(l2sum / l2n, 2) if l2n else None,
           "v2gap_min": v2gap_min, "v2gap_max": v2gap_max,
           "secs": round(time.time() - t, 1)}
    R["families"][name] = res
    P(f"[{name}] tested={n} G1={g1} (L3={l3} L5={l5} L1clean={l1c}) G2={g2} G3={g3} G4={g4} EQ={eq} "
      f"L2fail min/mean={l2min}/{res['l2_fail_mean']} rigid-min={l2min_rigid} v2gap=[{v2gap_min},{v2gap_max}] ({res['secs']}s)")
    return res

# ---------- B0: base96 explicit bank (L1 mechanism demo) ----------
base96 = adm[:96]; base95 = adm[:95]; base97 = adm[:97]
bad = [(q, r) for q in base96 for r in base96 if q != r and r % q == 1]
m96 = 1; phi96 = 1; c3_96 = 0; prof5_96 = 1; p96r = 1
for q in base96:
    m96 *= q; phi96 *= (q - 1)
    if q % 3 == 2: c3_96 += 1
    prof5_96 = prof5_96 * ((q - 1) % 5) % 5
    p96r = p96r * (q % 96) % 96
R["b0"] = {"bad_pair_count": len(bad), "bad_pairs_first12": [list(b) for b in bad[:12]],
           "parity_c3": c3_96, "parity_even": c3_96 % 2 == 0,
           "profile5_phi": prof5_96, "profile5_ok": prof5_96 == 3,
           "G1_residue": p96r, "G1_ok": p96r == 19,
           "phi96_mod7": phi96 % 7, "eq7_lhs": (12 * phi96) % 7, "eq7_rhs": (5 * m96 + 1) % 7,
           "bad97_count": sum(1 for q in base97 for r in base97 if q != r and r % q == 1)}
P("[B0] base96 L1 bad pairs:", len(bad), "| first:", bad[:6])
P("[B0] mechanism demo (7,29): 7 | 28 =", 29 - 1, 28 % 7 == 0, "| phi96 % 7 =", phi96 % 7,
  "| equation mod 7: lhs", (12 * phi96) % 7, "vs rhs", (5 * m96 + 1) % 7, "-> L1 contradiction demo")
P("[B0] parity c3 =", c3_96, "(even?", c3_96 % 2 == 0, ") | profile5 =", prof5_96, "(==3?", prof5_96 == 3,
  ") | G1 residue =", p96r, "(==19?", p96r == 19, ") | bad97 =", R["b0"]["bad97_count"])

# ---------- Family A: t145's 8 families re-run with new gates ----------
run_family("A1_F1_min96", [list(range(96))])
run_family("A2_F2_topshell96", (list(range(95)) + [i] for i in range(96, N)))
run_family("A3_F2c_min97", [list(range(97))])
run_family("A4_F2c_topshell97", (list(range(96)) + [i] for i in range(97, N)))
hi5000 = [i for i in range(96, N) if adm[i] <= 5000]
run_family("A5_F2b_swap7", ([i for i in range(96) if i != 0] + [j] for j in hi5000))
run_family("A6_F2b_swap13", ([i for i in range(96) if i != 1] + [j] for j in hi5000))
admS = [q for q in adm if q >= 17]
run_family("A7_F3_strong_min96", [[idx[q] for q in admS[:96]]])

# ---------- Family B: NEW broad random supports (seeded) ----------
rng = random.Random(20261210)
run_family("B1_W96_random", (rng.sample(range(N), 96) for _ in range(200000)))
run_family("B2_W97_random", (rng.sample(range(N), 97) for _ in range(100000)))
run_family("B3_D2_doubleswap", (list(range(95)) + rng.sample(range(96, N), 2) for _ in range(50000)))

# ---------- verdict ----------
tot = sum(R["families"][f]["tested"] for f in R["families"])
surv = sum(R["families"][f]["EQ_TRUE"] for f in R["families"])
g3p = sum(R["families"][f]["pass_G3"] for f in R["families"])
l1tot = sum(R["families"][f]["of_G1_L1clean"] for f in R["families"])
g1tot = sum(R["families"][f]["pass_G1"] for f in R["families"])
R["global"] = {"total_corners": tot, "total_G1": g1tot, "total_G1_L1clean": l1tot,
               "reached_G3": g3p, "equation_survivors": surv,
               "closest_approach": GMIN, "secs_total": round(time.time() - T0, 1)}
P("[verdict]", json.dumps(R["global"]))

with open("y2struct_t146_results.json", "w") as f:
    json.dump(R, f, indent=1)
P("[done] EXIT 0")
