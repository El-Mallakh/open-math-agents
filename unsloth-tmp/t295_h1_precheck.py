# t295 pre-checks for step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
# (13-in-S branch kill). Exact-rational; dependency-free. Verdicts printed below.
from fractions import Fraction as F
import math, random
LIM=200000
sieve=bytearray([1])*LIM; sieve[0]=sieve[1]=0
for i in range(2,int(LIM**0.5)+1):
    if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
primes=[i for i in range(LIM) if sieve[i]]
SP97=[p for p in primes if p>=7][:97]
R97=1
for p in SP97: R97*=p
M97=1
for p in SP97: M97*=p-1
nmin98=R97*547
m97=F(M97,R97)
B14N=471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727
B14D=333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000
B14=F(B14N,B14D)   # 1.4127299852538378
B844=[p for p in primes if p>541][:844]   # 547..7457
num=den=1
for p in B844: num*=(p-1); den*=p
P844=F(num,den)                                   # 0.7090065484744114
boundary=F(nmin98+1,3*nmin98)
cap=boundary/(m97*B14)                            # 0.7089580226272567
assert P844>cap and m97*B14*P844>boundary         # chain alive
nxt=[p for p in primes if p>7457][0]              # 7459
assert P844*F(nxt-1,nxt)<cap                      # saturation exactly at 845
P1024=[p for p in primes if p>=1024]              # 244th = 2861
prod=F(1,1)
for p in P1024[:244]: prod*=F(p-1,p)              # P244 = 0.8717091771499091
Pmid=F(1,1)
for p in primes:
    if 541<p<1024: Pmid*=F(p-1,p)                 # 72 primes, Pmid = 0.9086976341799794
assert prod*Pmid>cap                              # >=244@1024 alone does NOT kill
Bstar=F(14245,10000)                              # vertex-cover cap (docstring B* <= 1.4245)
plo=boundary/(m97*Bstar); phi_=boundary/(m97*B14)
mass_lo=math.log(1/float(phi_)); mass_hi=math.log(1/float(plo))   # [0.343959, 0.352256]
chosen=[]; mass=0.0; n1024=0; entry=None
for q in primes:
    if q<=541 or q%13==1 or any(q%r==1 for r in chosen): continue
    chosen.append(q); mass+=math.log(q/(q-1))
    if q>=1024: n1024+=1
    if entry is None and mass>=mass_lo: entry=(q,mass,n1024)     # (18061, 0.344005, 1324)
    if mass>mass_hi: break
assert entry and entry[2]>=244                    # density-feasible: the core is real
# Giuga vacuity (under the equation): q | 3*prod_{r!=q}(r-1)+1 is automatic -
#   3*prod_{r!=q}(r-1)+1 = (n+q)/(q-1) = Y, and n+q=Y(q-1) -> Y == -n == 0 [q].
# 2-adic vacuity: under the equation 3*2^card | n+1 <=> 2^card | phi(n), each r-1 even.
random.seed(20261215); ok=tot=0
for _ in range(2000):
    q=random.choice([p for p in primes if 7<=p<5000]); n=random.randint(1,10**6)*q
    if (n+q)%(q-1): continue
    tot+=1; ok+= ((n+q)//(q-1))%q==0
print("Giuga-vacuity check %d/%d"%(ok,tot)); print("prechecks OK")
