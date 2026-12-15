# t283: decomposition verification for the boost>=B14 lemma (H1 blueprint ingredient).
# The 2^14 enumeration is NOT needed in the kernel: per-clause certificates + disjoint
# head/witness unions + boost(U)==B14 exact + submultiplicativity give boost(O') >= B14
# for every clause-satisfying O'. All checks below are EXACT integer arithmetic, and all
# constants are PARSED from the banked proof file (never hand-transcribed).
import re
from fractions import Fraction

PROOF = r"proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean"
txt = open(PROOF, encoding="utf-8").read()

def int_def(name):
    m = re.search(rf"def {name} : ℕ := (\d+)", txt)
    assert m, name
    return int(m.group(1))

B14N, B14D = int_def("B14N"), int_def("B14D")
P844N, P844D = int_def("P844N"), int_def("P844D")

# smallPrimes97 list, parsed from the file
m = re.search(r"def smallPrimes : List ℕ :=\s*\[(.*?)\]", txt, re.S)
SP = [int(x) for x in re.findall(r"\d+", m.group(1))]
assert SP[-1] == 523 and len(SP) == 96, (len(SP), SP[-1])
SP97 = SP + [541]
assert len(SP97) == 97

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

assert SP97 == [q for q in sieve(541) if q >= 7], "smallPrimes97 list mismatch"

C = [7, 11, 13, 17, 19, 31, 37, 41, 47, 61, 73, 97, 173, 179]
assert len(C) == 14 and all(c in SP97 for c in C)
W = {q: [w for w in SP97 if w > q and w % q == 1] for q in C}
U = sorted(set().union(*W.values()))

# CHECK 1: per-clause head certificate  q * prod(w-1) >= (q-1) * prod(w)   (Nat, exact)
maxdigits = 0
for q in C:
    pw  = 1
    pw1 = 1
    for w in W[q]:
        pw *= w; pw1 *= (w - 1)
    lhs, rhs = q * pw1, (q - 1) * pw
    assert lhs >= rhs, f"CHECK1 FAIL q={q}"
    maxdigits = max(maxdigits, len(str(lhs)), len(str(rhs)))
print(f"CHECK1 OK: 14/14 per-clause head certificates hold; max product digits = {maxdigits} (kernel decide: trivial)")

# CHECK 2: heads disjoint from witness sets: q1 != q2 in C => q1 not in W[q2]; also q not in W[q]
for q1 in C:
    for q2 in C:
        if q1 != q2:
            assert q1 not in W[q2], f"CHECK2 FAIL {q1} in W{q2}"
    assert q1 not in W[q1]
print("CHECK2 OK: 14x14 head/witness grid disjoint (no q_i = 1 mod q_j with q_i > q_j in C)")

# CHECK 3: boost(U) == B14N/B14D EXACTLY, cross-multiplied Nat form
Uw  = 1
Uw1 = 1
for w in U:
    Uw *= w; Uw1 *= (w - 1)
assert B14D * Uw == B14N * Uw1, "CHECK3 FAIL"
print(f"CHECK3 OK: boost(U) == B14N/B14D exactly; |U| = {len(U)}; cross-mult digits: {len(str(B14D*Uw))} (kernel decide: trivial)")
print(f"        witness counts per clause: " + ", ".join(f"{q}:{len(W[q])}" for q in C))

# CHECK 4: P844N/P844D == product over the 844 smallest primes > 541 (exact Fraction)
big = [p for p in sieve(20000) if p > 541][:844]
assert len(big) == 844 and big[0] == 547
prod = Fraction(1)
for p in big:
    prod *= Fraction(p - 1, p)
assert Fraction(P844N, P844D) == prod, "P844 literal mismatch"
p844, p845 = big[-1], [p for p in sieve(20000) if p > 541][844]
print(f"CHECK4 OK: P844N/P844D == prod over 844 smallest primes > 541 exactly")
print(f"        p844 = {p844} (844th smallest prime > 541 = {100+844}th prime overall), p845 = {p845}; sieve range [547, {p844}] has {p844-546} integers")

# CHECK 5: the banked certificate omega98_large_cap_cert_B14 re-verified (exact Nat)
R97 = 1
for q in SP97: R97 *= q
M97 = 1
for q in SP97: M97 *= (q - 1)
nmin98 = R97 * 547
LHS = P844N * 3 * nmin98 * M97 * B14N
RHS = (nmin98 + 1) * P844D * R97 * B14D
assert LHS > RHS, "CHECK5 FAIL"
margin = (LHS - RHS) / RHS
print(f"CHECK5 OK: omega98_large_cap_cert_B14 inequality holds exactly; relative margin = {float(margin):.3e}")
print(f"        m97 = {float(Fraction(M97, R97)):.10f}, B14 = {float(Fraction(B14N, B14D)):.10f}, P844 = {float(prod):.10f}")
print("ALL CHECKS PASS")
