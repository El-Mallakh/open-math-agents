
# t270 pre-checks: factor-count feedback gates + (STAR) shape + censuses.
# All exact integers / Fractions. Zero failures required.
import re, random
from fractions import Fraction
from itertools import combinations

LOG = []
def log(s):
    LOG.append(s); print(s)

fails = 0
def check(name, cond, extra=""):
    global fails
    if not cond: fails += 1
    log(f"[{'OK ' if cond else 'FAIL'}] {name} {extra}")

# ---------- 1. primeList100 = first 100 primes >= 7 ----------
def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    i = 3
    while i*i <= n:
        if n % i == 0: return False
        i += 2
    return True

plist = [p for p in range(7, 2000) if is_prime(p)][:100]
getD = lambda i: plist[i] if i < 100 else 0
check("getD 92 = 503", getD(92) == 503, f"(got {getD(92)})")
check("getD 93 = 509", getD(93) == 509, f"(got {getD(93)})")
check("getD 94 = 521", getD(94) == 521, f"(got {getD(94)})")
check("getD 95 = 523", getD(95) == 523, f"(got {getD(95)})")
check("getD 96 = 541", getD(96) == 541, f"(got {getD(96)})")

# ---------- 2. compositeness/primality batches for the gate chain ----------
for a, b in [(504, 508), (510, 520), (524, 540)]:
    comp = all(not is_prime(n) for n in range(a, b+1))
    check(f"{a}..{b} all composite", comp)
for p in [509, 521, 523, 541]:
    check(f"{p} prime", is_prime(p))
check("522 composite", not is_prime(522))

# ---------- 3. extract leaf literals programmatically (transcription lesson) ----------
src = open("proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.lean").read()
mG = re.search(r"lemma G93_val : G 93\s*\n\s*= \((\d+) : ℚ\)\s*\n\s*/ (\d+)", src)
check("G93_val extracted from leaf", mG is not None)
G93_leaf = Fraction(int(mG.group(1)), int(mG.group(2)))
mP94 = re.search(r"lemma P94_val : P 94 =\s*\n\s*(\d+)", src)
check("P94_val extracted from leaf", mP94 is not None)
P94_leaf = int(mP94.group(1))

# ---------- 4. G values + P values ----------
def prod_range(vals):
    r = 1
    for v in vals: r *= v
    return r
P93 = prod_range(plist[:93]); P94 = prod_range(plist[:94])
P95 = prod_range(plist[:95]); P96 = prod_range(plist[:96])
N93 = prod_range([p-1 for p in plist[:93]])
check("P94 computed == leaf literal", P94 == P94_leaf)
check("G93 leaf == N93/D93 unreduced", Fraction(N93, P93) == G93_leaf,
      f"(reduced num digits {len(str(G93_leaf.numerator))}, den digits {len(str(G93_leaf.denominator))})")
G94 = G93_leaf * Fraction(508, 509)   # getD 93 = 509
G95 = G94 * Fraction(520, 521)        # getD 94 = 521
G96 = G95 * Fraction(522, 523)        # getD 95 = 523
log(f"G93 = {float(G93):.15f}  G94 = {float(G94):.15f}  G95 = {float(G95):.15f}  G96 = {float(G96):.15f}")
log(f"P93 digits {len(str(P93))}, P94 digits {len(str(P94))}, P95 digits {len(str(P95))}, P96 digits {len(str(P96))}")
log(f"P95 = {P95}")
log(f"P96 = {P96}")

# ---------- 5. feedback-gate margin checks (exact Fractions) ----------
lhs = Fraction(521, 1560) + Fraction(1, 1560*P94)
check("A3 margin: G94 > 521/1560 + 1/(1560*P94)", G94 > lhs,
      f"(margin {float(G94-lhs):.3e})")
lhs2 = Fraction(523, 1566) + Fraction(1, 1566*P95)
check("A6 margin: G95 > 523/1566 + 1/(1566*P95)", G95 > lhs2,
      f"(margin {float(G95-lhs2):.3e})")
lhs3 = Fraction(541, 1620) + Fraction(1, 1620*P96)
check("stall: G96 <= 541/1620 + 1/(1620*P96) (iteration stops at 96)", G96 <= lhs3,
      f"(G96 - bound = {float(G96-lhs3):.3e})")

# ---------- 6. count-gate logic ----------
bad = []
for r in range(239, 520):
    cnt = len([p for p in plist if 7 <= p < r])
    if cnt >= 93 and r < 509: bad.append(r)
check("count gate: r>=509 whenever >=93 primes in [7,r)", not bad, f"(bad {bad[:5]})")
bad = [r for r in range(239, 600) if len([p for p in plist if 7 <= p < r]) >= 94 and r < 521]
check("count gate: r>=521 whenever >=94 primes in [7,r)", not bad, f"(bad {bad[:5]})")
bad = [r for r in range(239, 600) if len([p for p in plist if 7 <= p < r]) >= 95 and r < 523]
check("count gate: r>=523 whenever >=95 primes in [7,r)", not bad, f"(bad {bad[:5]})")

# ---------- 7. (STAR) shape algebra ----------
ok = True
random.seed(270)
for _ in range(20000):
    x = random.randrange(1, 10**6); j = random.randrange(1, 500)
    num = (j+1)*x + 1
    if num % (3*j): continue
    phi = num // (3*j)
    r = random.randrange(239, 1000)
    d = 3*(r-1)*phi - r*x
    if d < 4: continue
    if (r-1)*((j+1)*x+1) != j*(r*x+d): ok = False; break
check("ID identity: (r-1)((j+1)x+1) = j(rx+d) over random configs", ok)

ok = True; n = 0
for _ in range(30000):
    x = random.randrange(1, 10**7); j = random.randrange(1, 600)
    num = (j+1)*x + 1
    if num % (3*j): continue
    phi = num // (3*j)
    r = random.randrange(239, 2000)
    d = 3*(r-1)*phi - r*x
    if d < 4 or 240*d > r*x+1: continue
    n += 1
    if not (240*(r-1)*(j+1)*x + 240*(r-1) <= 241*j*r*x + j): ok = False; break
check(f"(dag) over {n} consistent configs", ok and n > 50, f"(n={n})")

ok = True
for _ in range(30000):
    x = random.randrange(1, 10**7); j = random.randrange(1, 600)
    num = (j+1)*x + 1
    if num % (3*j): continue
    phi = num // (3*j)
    r = random.randrange(239, 2000)
    d = 3*(r-1)*phi - r*x
    if d < 4 or 240*d > r*x+1: continue
    B = r*(240-j) - 240*(j+1)
    if not (x*B <= j - 240*(r-1)): ok = False; break
check("bracket rearrangement over consistent configs", ok)

check("j>=120 bracket arithmetic (r=239 worst case)",
      121*239 - 28800 > 0 and (119 - 240*238 < 0),
      f"(B(119,239) = {239*121 - 240*120}, RHS = {119-240*238})")
check("r<=521 bracket arithmetic (r=522 worst case)",
      76*522 - 39600 > 0 and 164 - 240*521 < 0,
      f"(B(164,522) = {522*76-39600}, RHS = {164-240*521})")

# ---------- 8. mod-6 classification ----------
ok = True
for j in range(0, 400):
    for xmod in (1, 2):
        Cmod = (-xmod) % 3
        if (j * Cmod) % 3 != (xmod + 1) % 3: continue
        if j % 2 != 0: continue
        if xmod == 1 and j % 3 != 1: ok = False
        if xmod == 2 and j % 3 != 0: ok = False
        if j % 6 not in (0, 4): ok = False
check("j % 6 in {0,4} classification (x%3 in {1,2}, j even)", ok)

# ---------- 9. 2-adic saturation identity sampling ----------
def v2(n):
    v = 0
    while n % 2 == 0: v += 1; n //= 2
    return v
def factors(n):
    fs = {}; d = 2; m = n
    while d*d <= m:
        while m % d == 0: fs[d] = fs.get(d,0)+1; m //= d
        d += 1
    if m > 1: fs[m] = fs.get(m,0)+1
    return fs
def phi(n):
    fs = factors(n)
    r = 1
    for p, e in fs.items(): r *= (p-1)*p**(e-1)
    return r
random.seed(271)
ok = True
for _ in range(500):
    q = random.randrange(3, 500)*2+1
    m = random.randrange(3, 3000)
    lhs = 3*phi(m)*(q-1)
    ok = ok and (v2(lhs) == v2(phi(m)) + v2(q-1))
check("v2(3*phi*(q-1)) = v2(phi) + v2(q-1) over 500 pairs", ok)

# ---------- 10. world-split sanity ----------
ok = True
for _ in range(3000):
    n = random.randrange(100, 100000)
    fs = factors(n)
    if any(v > 1 for v in fs.values()): continue
    if 2 in fs or 3 in fs or 5 in fs: continue
    has1 = any(p % 3 == 1 for p in fs)
    ok = ok and ((3 | phi(n)) == has1)
check("3 | phi(m) <-> exists p | m, p == 1 [MOD 3] (squarefree, 3000 samples)", ok)

# ---------- 11. r = 523 census: x = P95 exactly ----------
def census_check(x, label):
    ph = 1
    for p in factors(x): 
        ph *= (p-1)*p**(factors(x)[p]-1)
    C = 3*ph - x
    if C <= 0:
        log(f"[INFO] {label}: C = {C} <= 0"); return None
    div = (x + 1) % C == 0
    jf = (x+1)//C
    log(f"[INFO] {label}: C digits {len(str(C))}, divides: {div}, j_floor {jf}, j%6 {jf%6}")
    return div

d523 = census_check(P95, "r=523, x=P95 (omega(x)=95 forced)")
check("r=523 census: C does NOT divide x+1", d523 is False)

# ---------- 12. r = 541 census ----------
avail96 = plist[:93] + [509, 521, 523]
check("avail96 = 96 primes [7,541)", len(avail96) == 96 and max(avail96) == 523)
ndiv = 0; nchk = 0
configs = []
for drop in avail96:
    configs.append([p for p in avail96 if p != drop])
configs.append(avail96)
for cfg in configs:
    x = prod_range(cfg)
    ph = prod_range([p-1 for p in cfg])
    C = 3*ph - x
    nchk += 1
    if C > 0 and (x+1) % C == 0:
        ndiv += 1
        jf = (x+1)//C
        log(f"[INFO] r=541 DIVISOR HIT: j={jf}, j%6={jf%6}, in window: {120<=jf<=539}, mod6 ok: {jf%6 in (0,4)}")
check(f"r=541 census: 0/{nchk} configs satisfy (STAR)", ndiv == 0, f"(checked {nchk})")

# ---------- 13. r = 547 sample ----------
avail97 = avail96 + [541]
check("avail97 = 97 primes [7,547)", len(avail97) == 97)
ndiv = 0; nchk = 0
random.seed(272)
for k in (96, 97):
    for cfg in combinations(avail97, k):
        x = prod_range(cfg); ph = prod_range([p-1 for p in cfg]); C = 3*ph - x
        nchk += 1
        if C > 0 and (x+1) % C == 0: ndiv += 1; log(f"[INFO] r=547 full-size hit k={k}")
for _ in range(300):
    cfg = random.sample(avail97, 95)
    x = prod_range(cfg); ph = prod_range([p-1 for p in cfg]); C = 3*ph - x
    nchk += 1
    if C > 0 and (x+1) % C == 0: ndiv += 1; log(f"[INFO] r=547 random hit")
check(f"r=547 census: 0/{nchk} configs satisfy (STAR)", ndiv == 0, f"(checked {nchk})")

# ---------- 14. j-window sanity ----------
x = P95; ph = prod_range([p-1 for p in plist[:95]]); C = 3*ph - x
jf = Fraction(x+1, C)
log(f"[INFO] r=523/x=P95: exact rational j = {float(jf):.6f} (window [120, 521], mod-6 in {{0,4}})")
check("r=523 j_floor = 453 (in [120, r-2])", (x+1)//C == 453 and 120 <= (x+1)//C <= 521)

log("")
log(f"TOTAL FAILURES: {fails}")
open("unsloth-tmp/t270_feedback_precheck.log", "w").write("\n".join(LOG) + "\n")
print("saved unsloth-tmp/t270_feedback_precheck.log")
 + v2(q-1))
check("v2(3*phi*(q-1)) = v2(phi) + v2(q-1) over 500 pairs", ok)

# ---------- 10. world-split sanity ----------
ok = True
for _ in range(3000):
    n = random.randrange(100, 100000)
    fs = factors(n)
    if any(v > 1 for v in fs.values()): continue
    if 2 in fs or 3 in fs or 5 in fs: continue
    has1 = any(p % 3 == 1 for p in fs)
    ok = ok and ((3 | phi(n)) == has1)
check("3 | phi(m) <-> exists p | m, p == 1 [MOD 3] (squarefree, 3000 samples)", ok)

# ---------- 11. r = 523 census: x = P95 exactly ----------
def census_check(x, label):
    fs = factors(x)
    ph = 1
    for p, e in fs.items():
        ph *= (p-1)*p**(e-1)
    C = 3*ph - x
    if C <= 0:
        log(f"[INFO] {label}: C = {C} <= 0"); return None
    div = (x + 1) % C == 0
    jf = (x+1)//C
    log(f"[INFO] {label}: C digits {len(str(C))}, divides: {div}, j_floor {jf}, j%6 {jf%6}")
    return div

d523 = census_check(P95, "r=523, x=P95 (omega(x)=95 forced)")
check("r=523 census: C does NOT divide x+1", d523 is False)

# ---------- 12. r = 541 census ----------
avail96 = plist[:93] + [509, 521, 523]
check("avail96 = 96 primes [7,541)", len(avail96) == 96 and max(avail96) == 523)
ndiv = 0; nchk = 0
configs = []
for drop in avail96:
    configs.append([p for p in avail96 if p != drop])
configs.append(avail96)
for cfg in configs:
    x = prod_range(cfg)
    ph = prod_range([p-1 for p in cfg])
    C = 3*ph - x
    nchk += 1
    if C > 0 and (x+1) % C == 0:
        ndiv += 1
        jf = (x+1)//C
        log(f"[INFO] r=541 DIVISOR HIT: j={jf}, j%6={jf%6}, in window: {120<=jf<=539}, mod6 ok: {jf%6 in (0,4)}")
check(f"r=541 census: 0/{nchk} configs satisfy (STAR)", ndiv == 0, f"(checked {nchk})")

# ---------- 13. r = 547 sample ----------
avail97 = avail96 + [541]
check("avail97 = 97 primes [7,547)", len(avail97) == 97)
ndiv = 0; nchk = 0
random.seed(272)
for k in (96, 97):
    for cfg in combinations(avail97, k):
        x = prod_range(cfg); ph = prod_range([p-1 for p in cfg]); C = 3*ph - x
        nchk += 1
        if C > 0 and (x+1) % C == 0: ndiv += 1; log(f"[INFO] r=547 full-size hit k={k}")
for _ in range(300):
    cfg = random.sample(avail97, 95)
    x = prod_range(cfg); ph = prod_range([p-1 for p in cfg]); C = 3*ph - x
    nchk += 1
    if C > 0 and (x+1) % C == 0: ndiv += 1; log(f"[INFO] r=547 random hit")
check(f"r=547 census: 0/{nchk} configs satisfy (STAR)", ndiv == 0, f"(checked {nchk})")

# ---------- 14. j-window sanity ----------
x = P95; ph = prod_range([p-1 for p in plist[:95]]); C = 3*ph - x
jf = Fraction(x+1, C)
log(f"[INFO] r=523/x=P95: exact rational j = {float(jf):.6f} (window [120, 521], mod-6 in {{0,4}})")
check("r=523 j_floor = 453 (in [120, r-2])", (x+1)//C == 453 and 120 <= (x+1)//C <= 521)

log("")
log(f"TOTAL FAILURES: {fails}")
open("unsloth-tmp/t270_feedback_precheck.log", "w").write("\n".join(LOG) + "\n")
print("saved unsloth-tmp/t270_feedback_precheck.log")
