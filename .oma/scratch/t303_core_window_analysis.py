# t303: H2-core (D>=3) mass-window analysis - leaf oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
# Exact-rational; dependency-free. BANKED FINDINGS (prose in NOTES Turn 303):
#  F1. A := S(n) cap [7,541], L := S(n) cap (541,inf). 13 in S(n) + L1 => A avoids
#      E13 = [53,79,131,157,313,443,521] (q == 1 mod 13). Hence P(A) >= P0 :=
#      prod_{[7,541]\E13} (1-1/q) = 0.35100447449432953... (exact Fraction, 158 digits).
#  F2. Equation n+1 = 3*phi(n) => P(S) = 1/3 + 1/(3n) > 1/3. With n >= 10^6:
#      P(L) = P(S)/P(A) <= (1/3 + 1/(3*10^6))/P0 = 0.94965646...
#  F3. => sum_{q in L} 1/q >= -ln(P(L)max)/corr = 0.051608...  (corr = max_{q>541}
#      (-ln(1-1/q))/(1/q) = 1.000915). L (|L| >= 845) CANNOT be entirely enormous:
#      it must carry moderate reciprocal mass. If L's mass sits at the bottom, the
#      34 smallest valid primes > 541 (557..773, skipping 547,599,677 == 1 mod 13)
#      already give 0.05181 >= 0.051608.
#  F4. L1 pairs => gcd(phi(A), A) = 1 (q0 in A divides phi(A) only via some
#      q == 1 mod q0 in A - L1 forbids it). Equation => 3*phi(A)*phi(L) = A*L+1
#      => phi(L) == (3*phi(A))^{-1} (mod A): a concrete congruence attack surface.
#  F5. A = {13} slice instantiates the wall as  36*phi(L) = 13*L + 1  with L a
#      product of >= 845 L1-independent primes > 541, != 1 mod 13, sum 1/q ~ 1.0185
#      (P(L) = 13/36 forced). Heuristically empty by counting (~10^{1.7M} candidate
#      L-sets vs 1/(36L) ~ 10^{-4*10^7} window) but unconditionally open.
#  F6. Congruence census: (D,r) with Dr == 1 mod 36, D odd, 3!|D, r odd, r!===1
#      mod 13: 11/216 residue pairs pass; 1008 feasible (D,r) with D in [5,400),
#      r prime in (541,2000) also satisfying 96 | (r-1)(Dr-1). NO modular kill.
#  F7. Census: n+1 = 3*phi(n) has ONLY n=2 for n <= 200000 (phi sieve, exact).
#  Identities (kernel-grade, match banked pinned_* lemmas):
#      m = D(r-1) - 1 ; D*r = 3*phi(m)+1 ; n+1 = (r-1)*(D*r-1) ; Dr == 1 (mod 36)
#      (13|m => 12|phi(m) => 36 | m+D) ; 13 !| phi(m) (L1) => D == nonzero mod 13.
from fractions import Fraction as F
import math
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return s
s=sieve(200000)
P97=[p for p in range(7,542) if s[p]]
E13=[q for q in P97 if q%13==1]
P0=F(1,1)
for q in P97:
    if q not in E13: P0*=F(q-1,q)
Pu=(F(1,3)+F(1,3*10**6))/P0
x0=1/547; corr=math.log(1/(1-x0))/x0
need=math.log(1/float(Pu))/corr
above=[p for p in range(542,3000) if s[p] and p%13!=1]
run=0.0;k=0
for p in above:
    run+=1/p;k+=1
    if run>=need: break
phi=list(range(200001))
for pv in range(2,200001):
    if phi[pv]==pv:
        for qv in range(pv,200001,pv): phi[qv]-=phi[qv]//pv
sols=[n for n in range(2,200001) if 3*phi[n]==n+1]
assert k==34 and p==773  # bottom-set facts (var-collision guard)
print("E13 =",E13); print("P0 =",float(P0)); print("P(L) <=",float(Pu))
print("sum_L 1/q >=",need,"| bottom-set:",k,"primes, max",p,"sum",round(run,5))
print("census n<=2e5:",sols)
assert E13==[53,79,131,157,313,443,521] and P0>F(1,3) and sols==[2]
print("t303 prechecks OK")
