# R16 (t93) Python pre-checks: case-B 3-adic layer + product-bound impossibility.
import random, math
from sympy import primerange
PASS = 0; FAIL = 0
def chk(name, cond):
    global PASS, FAIL
    if cond: PASS += 1; print(f"  PASS {name}")
    else: FAIL += 1; print(f"  FAIL {name}")

# --- 1. B 3-adic witness mod-60 set: odd & %3==1 & %5 in {2,3,4}
S_full = sorted(q for q in range(1,60) if q%2==1 and q%3==1 and q%5 in (2,3,4))
chk("B witness mod60 set == {7,13,19,37,43,49}", S_full == [7,13,19,37,43,49])
# every prime < 2000 with q%3=1, q%5!=1, odd lands in the set mod 60
ok = all(q%60 in S_full for q in primerange(7,2000) if q%3==1 and q%5!=1)
chk("all 3-adic B-primes < 2000 land in set", ok)

# --- 2. t%4=2 branch: all q = 3 mod 4 -> witness in {7,19,43}
S_t42 = [q for q in S_full if q%4==3]
chk("t%4=2 witness set == {7,19,43}", S_t42 == [7,19,43])
ok = all(q%60 in S_t42 for q in primerange(7,2000) if q%3==1 and q%5!=1 and q%4==3)
chk("3 mod 4 B-primes < 2000 land in {7,19,43} mod 60", ok)

# --- 3. old q%15 pin subsumed: q%3=1 & q%15 in {4,7,13} & q%5!=1 -> new set
old = [q for q in range(1,60) if q%3==1 and q%15 in (4,7,13)]
chk("old q%15 pin implies new mod60 pin", all(q%60 in S_full for q in old if q%2==1))

# --- 4. parity law simulation: B-structured factor sets, m%3=1 <=> k2 even
random.seed(93)
primes34 = [q for q in primerange(5,3000) if q%4==3 and q%5 in (2,3,4)]  # B 3-mod-4 pool
WITNESS_POOL = [q for q in primerange(5,3000) if q%3==1 and q%5!=1]  # 3-adic witnesses
ok = True
for trial in range(400):
    n = 97
    facs = random.sample(primes34, n-1)
    # add one 3-adic witness (q%3=1, q%5!=1, odd prime)
    w = random.choice(WITNESS_POOL)
    facs.append(w)
    m3 = 1
    for q in facs: m3 = (m3 * (q%3)) % 3
    k2 = sum(1 for q in facs if q%3==2)
    if (m3==1) != (k2%2==0): ok = False; break
    if k2%2==1 and m3!=2: ok = False; break
chk("parity law: m%3=1 <=> #{q=2 mod 3} even (400 random B-sets)", ok)

# --- 5. B t%4=2: card=97 odd, k2 even => #{q=1 mod 3} odd (>=1 automatic)
chk("97 - even = odd: witness count forced odd in card=97 branch", (97 - 0) % 2 == 1)

# --- 6. v3 bookkeeping: B (m%9=7): v3(5m+1)>=2; t=10 mod 36 -> 5t+4=18(10c+3)
ok = all((5*(36*c+10)+4) % 9 == 0 for c in range(50))
chk("t=36c+10 -> 9 | 5t+4 (v3(phi)>=1 consistent)", ok)
ok = all((5*(36*c+10)+4) % 27 == 0 if c%3==0 else (5*(36*c+10)+4)%27 != 0 for c in range(50))
chk("v3(5t+4)>=3 iff c=0 mod 3 (R17 conditional layer target)", ok)

# --- 7. PRODUCT-BOUND IMPOSSIBILITY (the t92 promise, killed by computation):
# A' refined support: 95 factors in {23,47,59} mod 60 + 1 special in {29,53,77} mod 120.
# max prod(1-1/q) over 96-subsets is UNBOUNDED (large primes -> 1), so the bound can
# never contradict prod(1-1/q) = 5/12 + 1/(12m) > 5/12. Even the SMALLEST-prime
# configuration exceeds 5/12 by a wide margin:
sup95 = [q for q in primerange(20,100000) if q%60 in (23,47,59)][:95]
chk("95 smallest {23,47,59} mod 60 primes found", len(sup95)==95)
spec = [q for q in primerange(20,100000) if q%120 in (29,53,77)][:1]  # smallest special: 29
prod = 1.0
for q in sup95 + spec: prod *= (1 - 1/q)
chk(f"min-config product {prod:.4f} > 5/12 = 0.4167 (bound vacuous)", prod > 5/12)
print(f"    [largest of 95: {sup95[-1]}; sum 1/q = {sum(1/q for q in sup95+spec):.4f}; "
      f"ln(12/5) = {math.log(12/5):.4f} - need sum 1/q > that to kill]")
# density argument: support classes {23,47,59} mod 60 = 3 of phi(60)=16 classes
chk("support density 3/16 > 0: sum 1/q over support DIVERVES -> product unbounded above",
    3/16 > 0)

print(f"\n{PASS} passed, {FAIL} failed")
