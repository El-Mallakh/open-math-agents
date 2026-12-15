#!/usr/bin/env python3
"""T63: DENSITY+WINDOW kill for omega=97 branch of E (H2 rigid core), EXACT rational arithmetic.
Equation n+1=3*phi(n) => P(S)=phi(n)/n=(n+1)/(3n)=1/3+1/(3n), n=prod S.
Support S = A u L: A subset small97 (primes [7,541], independent in witness graph), L large
primes (541,3507] (smooth_le_3507), b=|L|=97-|A|, O'=small97\A is a VERTEX COVER (A indep).
Boost bound: for any q with W(q)!={}: q in O' (boost>=q/(q-1)) or W(q) subset O'
(boost>=prod_{w in W(q)} w/(w-1)) => boost(O') >= max_q min(...); pair-combined via 4-branch min.
P(A) = m97 * boost(O') >= m97 * B.  P(L) >= PminL(b) (b smallest in (541,3507]).
n >= Nmin(b) = prod((97-b) smallest small97) * prod(b smallest large).
KILL(b) iff  m97*B*PminL(b) > 1/3 + 1/(3*Nmin(b))   [exact Fraction comparison].
Purpose: exact b-elimination for omega=97 / delete-when E submission filed or superseded."""
import json, sys
from fractions import Fraction
sys.setrecursionlimit(10000)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

small97 = [p for p in sieve(541) if 7 <= p <= 541]
large   = [p for p in sieve(3507) if 541 < p <= 3507]
assert len(small97)==97
print("small97=%d large=%d"%(len(small97),len(large)))

def prod(fracs):
    r = Fraction(1)
    for f in fracs: r *= f
    return r
one_minus = lambda ps: [Fraction(p-1,p) for p in ps]
m97 = prod(one_minus(small97))   # P over all 97 smallest = 0.33281...
print("m97 =", float(m97))

# witness sets W(q) = {w in small97 : q | w-1, w != q}
W = {q: [w for w in small97 if w!=q and w%q==1] for q in small97}
# single-q boost bound
def boost(ps): return prod([Fraction(p,p-1) for p in ps])
single = {}
for q in small97:
    if W[q]:
        single[q] = min(Fraction(q,q-1), boost(W[q]))
best_q = max(single, key=lambda q: single[q])
print("best single-q bound: q=%d  B=%.6f  (q/(q-1)=%.6f boostW=%.6f)"%(
    best_q, float(single[best_q]), float(Fraction(best_q,best_q-1)), float(boost(W[best_q]))))
# top few for pairing
top = sorted(single, key=lambda q: -single[q])[:4]
print("top single-q:", [(q,float(single[q]),len(W[q])) for q in top])

# pair-combined bound for (q1,q2): min over 4 branches
def pair_bound(q1,q2):
    b1,b2 = Fraction(q1,q1-1), Fraction(q2,q2-1)
    w1,w2 = boost(W[q1]), boost(W[q2])
    u12 = boost(sorted(set(W[q1])|set(W[q2])))
    return min(b1*b2, b1*w2, w1*b2, u12)
pairB = {}
for i in range(len(top)):
    for j in range(i+1,len(top)):
        q1,q2 = top[i],top[j]
        pairB[(q1,q2)] = pair_bound(q1,q2)
for k,v in sorted(pairB.items(), key=lambda kv:-kv[1])[:6]:
    print("pair",k,"=%.6f"%float(v))

B = max([single[q] for q in single] + list(pairB.values()))
print("B (max bound) =", B, "=", float(B))

# PminL(b), Nmin(b)
def PminL(b): return prod(one_minus(large[:b]))
def Nmin(b):
    a = small97[:97-b]; l = large[:b]
    n = 1
    for p in a: n *= p
    for p in l: n *= p
    return n
results = {}
killed = []
for b in range(27,98):
    LB = m97 * B * PminL(b)
    rhs = Fraction(1,3) + Fraction(1,3*Nmin(b))
    kill = LB > rhs
    results[b] = {"kill":kill, "LB":float(LB), "gap":float(LB-rhs)}
    if kill: killed.append(b)
print("KILLED b in [27,97]:", killed[0] if killed else None, "...", killed[-1] if killed else None, " count:", len(killed))
missing = [b for b in range(27,98) if b not in killed]
print("SURVIVING b:", missing[:20], "..." if len(missing)>20 else "", " count:", len(missing))
for b in missing[:10]:
    print("  b=%d LB-rhs = %.3e  (LB=%.10f)"%(b, results[b]["gap"], results[b]["LB"]))
# exact certificate for the SMALLEST killed b and for b=97 (edge of range)
def cert(b):
    LB = m97 * B * PminL(b); N = Nmin(b)
    # LB > (N+1)/(3N)  <=>  3N*num(LB) > den(LB)*(N+1)
    return 3*N*LB.numerator > LB.denominator*(N+1), LB.numerator, LB.denominator, N
for b in ([killed[0], killed[-1]] if killed else [27]):
    ok,num,den,N = cert(b)
    print("cert b=%d: holds=%s  digits(num)=%d digits(den)=%d digits(N)=%d"%(b,ok,len(str(num)),len(str(den)),len(str(N))))
json.dump({"B":str(B),"killed":killed,"surviving":missing,
           "sample":{str(b):{"kill":results[b]["kill"],"gap":results[b]["gap"]} for b in [27,28,50,60,70,90,97]}},
          open("window_kill_t63_results.json","w"), indent=1)
