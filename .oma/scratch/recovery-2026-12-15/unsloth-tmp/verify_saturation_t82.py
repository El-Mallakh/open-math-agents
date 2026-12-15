#!/usr/bin/env python3
"""T82 independent verification for equation-core child (lease 86582f51):
(1) recompute kstar boundary from banked t63 constants;
(2) empirical check of NEW mod-4 odd-count rigidity on the Mersenne family;
(3) constructive density-window compatibility at |L| = 845 (saturation is real:
    R-window AND A-window simultaneously satisfiable; exact 1/(3n) landing = open core).
KEPT as equation-core child evidence (t82 verification); delete when the child resolves (PR filed/merged or released)."""
import json, math, random
from fractions import Fraction
from functools import reduce

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
prod = lambda fs: reduce(lambda a,b:a*b, fs, Fraction(1))

# ---------- (1) kstar boundary recomputation ----------
res = json.load(open("cnf_bound2_t63_results.json"))
bestB = Fraction(res["provenB"]); UB = Fraction(res["UB"])
small97 = [p for p in sieve(541) if 7 <= p <= 541]
m97 = prod([Fraction(p-1,p) for p in small97])
R97 = reduce(lambda a,p:a*p, small97, 1)
PRIMES = sieve(2_000_000); largeU = [p for p in PRIMES if p > 541]
PminU = lambda k: prod([Fraction(p-1,p) for p in largeU[:k]])
nmin98 = R97*547
cap  = (Fraction(1,3) + Fraction(1,3*nmin98)) / (m97*bestB)
cap2 = (Fraction(1,3) + Fraction(1,3*nmin98)) / (m97*UB)
k1 = next(k for k in range(1,4000)  if PminU(k) <= cap)
k2 = next(k for k in range(1,20000) if PminU(k) <= cap2)
print("(1) kstar recompute: proven=%d (banked %d)  UB=%d (banked %d)  %s"
      % (k1, res["kstar_proven"], k2, res["kstar_if_UB"],
         "MATCH" if (k1==res["kstar_proven"] and k2==res["kstar_if_UB"]) else "MISMATCH!"))
win = Fraction(1,3)+Fraction(1,3*nmin98)
print("    bound(844)=%.10f > window=%.10f : %s | bound(845)=%.10f <= cap : %s"
      % (float(m97*bestB*PminU(844)), float(win), m97*bestB*PminU(844) > win,
         float(m97*bestB*PminU(845)), m97*bestB*PminU(845) <= cap))

# ---------- (2) mod-4 odd-count rigidity on Mersenne family ----------
def factor(n):
    fs=[]; d=2; m=n
    while d*d<=m:
        while m%d==0: fs.append(d); m//=d
        d+=1
    if m>1: fs.append(m)
    return fs
print("(2) mod-4 odd-count on n+1=2*phi(n) (premise v2(n+1)>=2):")
ok=True
for N in (4,8,16,32):
    n=2**N-1; fs=factor(n)
    phi=reduce(lambda a,p:a*(p-1),fs,1)
    v2=(n+1)&-(n+1); v2e=v2.bit_length()-1
    cnt3=sum(1 for q in fs if q%4==3)
    good=(n+1==2*phi) and v2e>=2 and n%4==3 and cnt3%2==1
    ok&=good
    print("    n=2^%d-1: eq:%s v2>=%d:%s n%%4=3:%s #q==3mod4=%d odd:%s => %s"
          %(N,n+1==2*phi,v2e,v2e>=2,n%4==3,cnt3,cnt3%2==1,"PASS" if good else "FAIL"))
print("    ALL:","PASS" if ok else "FAIL")

# ---------- (3) constructive density-window compatibility at |L|=845 ----------
print("(3) saturation construction, |L|=845:")
A = [p for p in small97 if p != 7]          # A = small97 \ {7}
rA = prod([Fraction(p-1,p) for p in A])
rL_need = Fraction(1,3)/rA
print("    A=small97\{7}: rA=%.6f  => need rL=(1/3)/rA=%.6f ; rL range at |L|=845 = [%.6f, 1) : %s"
      %(float(rA),float(rL_need),float(PminU(845)), PminU(845)<=rL_need<=1))
# A-window (reciprocal-sum) constraints: C = sum -log(1-1/q) = log3 - log(1+1/n) < log3
# and C <= c_min * Asum with c_min = inflation at smallest prime of S (=11 here).
ln3=math.log(3); cmin=11*(-math.log(10/11))
Alo=ln3/cmin - sum(1/p for p in A); Ahi=ln3 - sum(1/p for p in A)
print("    A-window for A_L: [%.4f, %.4f)"%(Alo,Ahi))
# build L: 845 distinct primes > 547, then GREEDY-steer rL down to rL_need
mid=[p for p in PRIMES if 547<p<=1500]
def is_prime(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1; r=0
    while d%2==0: d//=2; r+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(r-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
bigpool=[]; cand=10**9+7
while len(bigpool)<900:
    if is_prime(cand): bigpool.append(cand)
    cand+=2
random.seed(82)
L=mid[:]+random.sample(bigpool,845-len(mid))
assert len(set(L))==845 and min(L)>547
AP=sum(1/p for p in A)
def stats(L):
    rL=float(prod([Fraction(p-1,p) for p in L]))
    AL=sum(1/p for p in L)
    C=sum(-math.log(1-1/p) for p in L)+sum(-math.log(1-1/q) for q in A)
    return rL,AL,C
pool=[p for p in PRIMES if 1500<p<=20000]
inL=set(L)
rL,AL,C=stats(L)
best=[1e9,None]
def note_best():
    R=float(rA)*rL
    if R>1/3 and abs(R-1/3)<best[0] and C<ln3 and Alo<=AL<Ahi:
        best[0]=abs(R-1/3); best[1]=L[:]
print("    start: rL=%.6f (need %.6f) A_L=%.4f window[%.4f,%.4f):%s R=%.8f"
      %(rL,float(rL_need),AL,Alo,Ahi,Alo<=AL<Ahi,float(rA)*rL))
# greedy: while rL too high, swap the LARGEST prime in L for the SMALLEST unused pool
# prime (raises A_L, lowers rL); respect A_L <= Ahi.
swaps=0
while rL > float(rL_need) and swaps < 200:
    big_in_L = max((p for p in L if p > 10**6), default=None)
    if big_in_L is None: break
    add = min((p for p in pool if p not in inL), default=None)
    if add is None: break
    ALnew = AL - 1/big_in_L + 1/add
    if ALnew >= Ahi: break
    L[L.index(big_in_L)] = add; inL.discard(big_in_L); inL.add(add)
    rL,AL,C=stats(L); swaps+=1
    note_best()
note_best()
if best[1] is not None:
    L = best[1]; inL=set(L); rL,AL,C=stats(L)
R=float(rA)*rL; AS=AP+AL
goodR = abs(R-1/3) < 3e-4 and R > 1/3
goodA = Alo <= AL < Ahi and C < ln3
print("    tuned after %d swaps: rL=%.6f A_L=%.4f in window:%s  C=%.6f<ln3:%s"
      %(swaps,rL,AL,goodA,C,C<ln3))
print("    R=%.8f  |R-1/3|=%.2e  (target band |R-1/3|<3e-4 AND R>1/3): %s"
      %(R,abs(R-1/3),goodR))
print("    Asum total=%.4f in [%.4f,%.4f): %s"%(AS,ln3/cmin,ln3,(ln3/cmin)<=AS<ln3))
assert goodR and goodA and (ln3/cmin)<=AS<ln3, "saturation construction FAILED"
print("    => density windows SIMULTANEOUSLY satisfiable at |L|=845: saturation REAL;")
print("       exact landing R = 1/3 + 1/(3n) (width ~1e-2700, 3F-n=1 integer eq) = OPEN CORE.")
