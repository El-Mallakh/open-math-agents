
"""t229: EXACT (rational-arithmetic) verification of the sibling MWIS dual certificate.
Claim: for every set S of distinct primes with 7 <= q < X and no r in S dividing q-1
for another q in S (the L1/Giuga independence forced by n+1 = 3*phi(n)),
        sum_{q in S} log(q/(q-1))  <=  Btilde  <  log(45/16).
Method: take the HiGHS duals (edge multipliers y_e >= 0, bound multipliers z_q >= 0),
round each UP to a rational (denominator 10^12) plus a 1e-9 safety epsilon, then verify
componentwise, in EXACT Fraction arithmetic,
        sum_{e incident to q} ytilde_e + ztilde_q  >=  U_q  >=  log(q/(q-1)),
where U_q is a 12-decimal rational UPPER bound of log(q/(q-1)) (Decimal, 40 digits).
Weak duality then gives the bound for every 0/1 (indeed every [0,1]) feasible x.
"""
import math, json, time
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 40

X = 1_800_000
D = Fraction(10**12)
EPS = Fraction(1, 10**9)
t0 = time.time()
spf = np.load("sibling_spf_t229.npy")
primes = [p for p in range(7, X) if spf[p] == p]
n = len(primes); idx = {q: i for i, q in enumerate(primes)}
edges = []
for q in primes:
    x = q - 1
    while x > 1:
        r = int(spf[x])
        if r in idx:
            edges.append((idx[r], idx[q]))
        while x % r == 0: x //= r
e = len(edges)
y = np.load("sibling_dual_y_t229.npy"); z = np.load("sibling_dual_z_t229.npy")
print("nodes", n, "edges", e, "graph", round(time.time()-t0,1), "s", flush=True)

# incident lists
inc = [[] for _ in range(n)]
for i,(a,b) in enumerate(edges):
    inc[a].append(i); inc[b].append(i)

def ceil_rat(v):
    f = Fraction(v) + EPS
    return Fraction(math.ceil(f * 10**12), 10**12)

yt = [ceil_rat(float(y[i])) for i in range(e) if y[i] > 0]
zt = [ceil_rat(float(z[i])) for i in range(n) if z[i] > 0]
yt_map = {i: ceil_rat(float(y[i])) for i in range(e) if y[i] > 0}
zt_map = {i: ceil_rat(float(z[i])) for i in range(n) if z[i] > 0}
B = sum(yt_map.values(), Fraction(0)) + sum(zt_map.values(), Fraction(0))
print("Btilde =", float(B), " (exact frac denominator", B.denominator, ")", flush=True)

# exact per-node check against rational UPPER bounds of the irrational weights
def upper_log_ratio(q):
    w = (Decimal(q) / (Decimal(q) - 1)).ln()
    return Fraction(int((w.scaleb(12)).to_integral_value(rounding=ROUND_CEILING)), 10**12)

worst = None; bad = 0
t1 = time.time()
for i, q in enumerate(primes):
    lhs = sum((yt_map.get(j, Fraction(0)) for j in inc[i]), Fraction(0)) + zt_map.get(i, Fraction(0))
    U = upper_log_ratio(q)
    if lhs < U:
        bad += 1
        if bad < 4: print("  FAIL node", q, float(lhs), float(U), flush=True)
    d = lhs - U
    if worst is None or d < worst[0]: worst = (d, q)
print("exact check done", round(time.time()-t1,1), "s ; nodes failing lhs>=U_q:", bad, flush=True)
print("worst slack (lhs - U_q):", float(worst[0]), "at q =", worst[1], flush=True)

# final comparison: Btilde < log(45/16)  (rational LOWER bound of log(45/16))
L = (Decimal(45)/Decimal(16)).ln()
Lfloor = Fraction(int((L.scaleb(12)).to_integral_value(rounding=ROUND_FLOOR)), 10**12)
print("Btilde  =", float(B))
print("log45/16 =", float(L), " floor12 =", float(Lfloor))
print("MARGIN (Lfloor - Btilde) =", float(Lfloor - B), flush=True)
ok = (bad == 0) and (B < Lfloor)
json.dump({"X":X,"nodes":n,"edges":e,"Btilde_float":float(B),"Btilde_num":str(B.numerator)[:40],
           "Btilde_den":str(B.denominator),"worst_slack":float(worst[0]),"worst_q":worst[1],
           "nodes_failing":bad,"log45_16":float(L),"margin":float(Lfloor-B),"CERTIFIED":ok},
          open("lts/sibling_cert_t229.json","w"), indent=1)
print("CERTIFIED:", ok, flush=True)
