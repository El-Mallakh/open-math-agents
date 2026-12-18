# t376 Band-C k=2 enumerator (omega=8..13) -- EVIDENCE SCRIPT
# Structure proved this turn (see NOTES t6):
#   n = 2*phi(n)+1, 3!|n, w=omega(n) in [7,13]  =>
#   (1) n SQUAREFREE: p|n, a_p>=2 => p | phi(n)=(n-1)/2, but n==0 mod p => (n-1)/2 == -inv2 != 0 (p odd).
#   (2) n = prod S, phi(n) = prod(p-1), equation: prod S = 2*prod(p-1)+1, S = w distinct odd primes, 3 not in S.
#   (3) ratio := prod p/(p-1) = 2 + 1/phi(n) EXACTLY, so ratio in (2, 2+1/G(w)] with G(w) = greedy prod(p-1).
#   (4) 2-adic: n == 1 mod 2^(w+1).  mod-3: at least one p == 1 mod 3 (else 3|n).
# omega=7 COMPLETE ELIMINATION (separate check, exact rationals):
#   (a) prime P>=41 in S => ratio <= (323323/165888)*(41/40) = 13256243/6635520 < 2. CONTRADICTION.
#       [323323/165888 = greedy-6 ratio = t5 b5_bound2 constant]
#   (b) all primes <= 37: C(10,7)=120 sets, exact prod S == 2*prod(p-1)+1 check: 0 solutions.
#       (4 of 120 have ratio > 2; none inside window (2, 2+1/18247680].)
# This script: omega=8..13, split S = T (primes <= 37) union L (m = w-|T| primes >= 41).
#   t-prune: greedy(t)*(41/40)^m <= 2 => skip (total ratio can't exceed 2).
#   T-window: sr*(41/40)^m <= 2 or sr >= hi => skip.
#   m=0: exact equation check.  m=1: Q = (2D-1)/A unique candidate (A = 2D-C), primality check.
#   m=2: SFFT (A*Q1-2D)(A*Q2-2D) = 2D(C-1)+C = K, enumerate divisor pairs of K, both sign patterns.
#   m>=3: skeleton count only (open: BCF 2011 route or a|prod-Q divisibility cascade).
# RESULTS (run 2026-12-18): omega=8: m0=0 m1=11 m2=5, m>=3 skeletons=0 -> OMEGA=8 FULLY ELIMINATED.
#   omega=9: m1=7 m2=26 -> 0 sols; 19 m>=3 skeletons remain (t=6,m=3).
#   omega=10: m2=11 -> 0; 85 skeletons.  omega=11: 141.  omega=12: 190.  omega=13: 241.
#   TOTAL remaining: 676 m>=3 skeletons across omega 9..13.
from fractions import Fraction
from itertools import combinations
from sympy import factorint, isprime

small = [5,7,11,13,17,19,23,29,31,37]
greedy = [5,7,11,13,17,19,23,29,31,37,41,43,47]

def ratio(S):
    r = Fraction(1)
    for p in S: r *= Fraction(p, p-1)
    return r

def Gprod(w):
    g = 1
    for p in greedy[:w]: g *= p-1
    return g

for w in range(8, 14):
    G = Gprod(w)
    hi = Fraction(2) + Fraction(1, G)
    cases_m0 = cases_m1 = cases_m2 = 0
    m1_sols = []; m2_sols = []; m3plus_skeletons = 0
    for t in range(0, 11):
        m = w - t
        gmax = ratio(greedy[:t]) if t else Fraction(1)
        if gmax * Fraction(41,40)**m <= 2: continue
        for T in combinations(small, t):
            sr = ratio(T)
            if sr * Fraction(41,40)**m <= 2 or sr >= hi: continue
            if m == 0:
                cases_m0 += 1
                prodS = 1; prodP1 = 1
                for p in T: prodS *= p; prodP1 *= p-1
                if prodS == 2*prodP1 + 1: print("M0 SOLUTION", T)
            elif m == 1:
                cases_m1 += 1
                C = 1; D = 1
                for p in T: C *= p; D *= p-1
                A = 2*D - C
                if A > 0 and (2*D - 1) % A == 0:
                    Q = (2*D - 1)//A
                    if Q >= 41 and isprime(Q): m1_sols.append((T, Q))
            elif m == 2:
                cases_m2 += 1
                C = 1; D = 1
                for p in T: C *= p; D *= p-1
                A = 2*D - C
                if A <= 0: continue
                K = 2*D*(C-1) + C
                fs = factorint(K)
                ds = [1]
                for p, e in fs.items():
                    ds = [d * p**k for d in ds for k in range(e+1)]
                for d1 in ds:
                    d2 = K // d1
                    num = d1 + 2*D
                    if num % A == 0:
                        Q1 = num // A
                        num2 = d2 + 2*D
                        if num2 % A == 0:
                            Q2 = num2 // A
                            if Q1 >= 41 and Q2 >= 41 and isprime(Q1) and isprime(Q2):
                                m2_sols.append((T, Q1, Q2))
                    if 2*D - d1 > 0 and (2*D - d1) % A == 0 and 2*D - d2 > 0 and (2*D - d2) % A == 0:
                        Q1 = (2*D - d1)//A; Q2 = (2*D - d2)//A
                        if Q1 >= 41 and Q2 >= 41 and isprime(Q1) and isprime(Q2):
                            m2_sols.append((T, Q1, Q2))
            else:
                m3plus_skeletons += 1
    print("omega=%d: m0=%d m1=%d m2=%d cases; m>=3 skeletons=%d; m1 sols=%d; m2 sols=%d"
          % (w, cases_m0, cases_m1, cases_m2, m3plus_skeletons, len(m1_sols), len(m2_sols)))
    for s in m1_sols: print("   M1 SOL:", s)
    for s in m2_sols[:5]: print("   M2 SOL:", s)
print("DONE")
