"""t231: strengthen both certified large-prime-factor gates.
H1 branch  (q = 5m, m-world 12*phi(m) = 5m+1): admissible primes q>=7, q%5!=1,
           conflicts r|s-1; required weight log(12m/(5m+1)) >= log(12/5)-1e-6.
Sibling    (n-world n+1 = 3*phi(n), leaf forces n >= 323323): admissible primes
           q>=7; required weight log(3n/(n+1)) >= log(3*323323/323324).
Method: HiGHS LP -> duals -> round UP to rationals (den 1e12, +1e-9 eps) ->
        EXACT Fraction check against 12-decimal rational upper bounds of log(q/(q-1)).
"""
import math, json, time, sys
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from scipy.optimize import linprog
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 40

def build(X, filt):
    spf = np.zeros(X+1, dtype=np.int64)
    for i in range(2, X+1):
        if spf[i] == 0:
            spf[i] = i
            if i*i <= X:
                for j in range(i*i, X+1, i):
                    if spf[j] == 0: spf[j] = i
    primes = [p for p in range(7, X) if spf[p] == p and filt(p)]
    idx = {q:i for i,q in enumerate(primes)}
    edges = []
    for q in primes:
        x = q-1
        while x > 1:
            r = int(spf[x])
            if r in idx: edges.append((idx[r], idx[q]))
            while x % r == 0: x //= r
    return primes, edges, spf

def ceil_rat(v):
    f = Fraction(v) + Fraction(1, 10**9)
    return Fraction(math.ceil(f*10**12), 10**12)

def upper_log_ratio(q):
    w = (Decimal(q)/(Decimal(q)-1)).ln()
    return Fraction(int((w.scaleb(12)).to_integral_value(rounding=ROUND_CEILING)), 10**12)

def certify(tag, X, filt, thr_dec):
    T = Fraction(int((thr_dec.scaleb(12)).to_integral_value(rounding=ROUND_FLOOR)), 10**12)
    t0 = time.time()
    primes, edges, _ = build(X, filt)
    n = len(primes); e = len(edges)
    print(f"[{tag}] X={X} nodes={n} edges={e} build={time.time()-t0:.1f}s thr={float(T)}", flush=True)
    w = np.array([math.log(q/(q-1)) for q in primes])
    rows=[];cols=[];vals=[]
    for k,(a,b) in enumerate(edges): rows+=[k,k]; cols+=[a,b]; vals+=[1.0,1.0]
    A = coo_matrix((vals,(rows,cols)), shape=(e,n)).tocsr()
    Aaug = vstack([A, identity(n, format="csr", dtype=float)]).tocsr()
    t1 = time.time()
    res = linprog(-w, A_ub=Aaug, b_ub=np.ones(e+n), bounds=(0.0, None), method="highs")
    print(f"[{tag}] lp status={res.status} obj={float(-res.fun):.10f} sec={time.time()-t1:.1f}", flush=True)
    if res.status != 0:
        print(f"[{tag}] LP FAILED", flush=True); return None
    marg = np.asarray(res.ineqlin.marginals).ravel()
    y = np.maximum(-marg[:e], 0.0); z = np.maximum(-marg[e:], 0.0)
    inc = [[] for _ in range(n)]
    for k,(a,b) in enumerate(edges): inc[a].append(k); inc[b].append(k)
    ym = {k: ceil_rat(float(y[k])) for k in range(e) if y[k] > 0}
    zm = {k: ceil_rat(float(z[k])) for k in range(n) if z[k] > 0}
    B = sum(ym.values(), Fraction(0)) + sum(zm.values(), Fraction(0))
    bad = 0; worst = None
    for i,q in enumerate(primes):
        lhs = sum((ym.get(j, Fraction(0)) for j in inc[i]), Fraction(0)) + zm.get(i, Fraction(0))
        U = upper_log_ratio(q)
        if lhs < U: bad += 1
        d = lhs - U
        if worst is None or d < worst[0]: worst = (d, q)
    ok = (bad == 0) and (B < T)
    out = {"tag":tag,"X":X,"nodes":n,"edges":e,"lp_obj":float(-res.fun),"Btilde":float(B),
           "threshold":float(T),"failing":bad,"worst_slack":float(worst[0]),
           "margin":float(T-B),"CERTIFIED":ok}
    print(f"[{tag}] Btilde={float(B):.11f} failing={bad} worst_slack={float(worst[0]):.2e} margin={float(T-B):.6f} CERTIFIED={ok}", flush=True)
    json.dump(out, open(f"lts/cert_{tag}_t231.json","w"), indent=1)
    return out

r1 = certify("h1_3p6m", 3_600_000, lambda p: p % 5 != 1, (Decimal(12)/Decimal(5)).ln() - Decimal("1e-6"))
r2 = certify("sibling_6m", 6_000_000, lambda p: True, Decimal(3*323323)/Decimal(323324).ln().__class__(0) if False else (Decimal(3*323323)/Decimal(323324)).ln())
print("DONE", flush=True)
