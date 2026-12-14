# t282: EXACT reconstruction of the 14-clause B14 bound (desk note 2628375 follow-up).
# B14 = min boost(O') over O' satisfying the 14 witness clauses
#   (q in O' OR Wq subset O', for q in {7,11,13,17,19,31,37,41,47,61,73,97,173,179}),
#   where Wq = {w in smallPrimes97 : w > q, w = 1 mod q}, boost(S) = prod_{w in S} w/(w-1).
# Result: min == B14N/B14D EXACTLY (diff 0.0); argmin = all-witnesses cover = U Wq (49 elems).
# Lean architecture for boost_ge_B14: clause-satisfying O' -> per-q by_cases assignment
#   (head q in O', else Wq subset O') -> union subset O' -> boost(O') >= boost(union)
#   (monotone, factors > 1) >= enumeration min = B14 (kernel-verified closed computation).
from fractions import Fraction
from itertools import product

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

SP97 = [q for q in sieve(541) if q >= 7]          # 97 primes in [7, 541]
C = [7, 11, 13, 17, 41, 19, 37, 31, 73, 47, 173, 179, 61, 97]
W = {q: frozenset(w for w in SP97 if w > q and w % q == 1) for q in C}

def boost(S):
    p = Fraction(1)
    for q in S: p *= Fraction(q, q - 1)
    return p

BN, BD = 10326968455427497639435248169977209974431951997071379, 8385776264129451485279066477916868070338461696000000
B14N = 471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727
B14D = 333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000

assert boost(W[7] | W[11]) == Fraction(BN, BD), "B check failed"          # 4-branch level exact
best = min((boost(set().union(*[ ({q} if h else set(W[q])) for q, h in zip(C, a) ])), a)
           for a in product(*[(True, False)] * 14))
assert best[0] == Fraction(B14N, B14D), "B14 reconstruction failed"       # exact match, diff 0.0
print("reconstruction OK: min boost over 2^14 assignments ==", "B14N/B14D exactly;",
      "argmin all-witnesses |U Wq| =", len(set().union(*W.values())))
