from fractions import Fraction

def primes_upto(n):
    sieve = bytearray([1])*(n+1); sieve[0]=sieve[1]=0
    for i in range(2,int(n**0.5)+1):
        if sieve[i]:
            sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
    return [i for i in range(n+1) if sieve[i]]

allowed = [q for q in primes_upto(200000) if q >= 7 and q % 5 in (2,3,4)]
print("num allowed primes < 2e5:", len(allowed))
print("first 15:", allowed[:15])

P = Fraction(1); N = 1
kstar = None
for k, q in enumerate(allowed, start=1):
    P *= Fraction(q, q-1)
    N *= q
    if k in (96, 100, 110, 120, 130, 140, 150, 160, 180, 200):
        print(f"k={k}: P_k={float(P):.6f}  12/5-P_k={float(Fraction(12,5)-P):.6f}  q_k={q}")
    if kstar is None and P >= Fraction(12,5):
        kstar = k
        print(f"*** k* = {k}: P_k = {float(P):.6f} >= 2.4, q_k = {q}")
        break
if kstar is None: print("no k* <= ", k)
