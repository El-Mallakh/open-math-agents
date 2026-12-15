#!/usr/bin/env python3
"""t227b: extended scan. (a) f-form peak grid with exact (integral) F(X);
(b) g-form (weight 1/(q-1), target 7/5 via prod(1+x) >= 1+sum x and
m/phi(m) = (7m-1)/(5m+1) < 7/5) with LP integrality checks -> rigorous tail
bounds + m lower bounds via smallest admissible prime >= X."""
import math, json, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from decimal import Decimal, getcontext, ROUND_CEILING
getcontext().prec = 80

t0 = time.time()
XMAX = 6_500_000
spf = np.zeros(XMAX + 1, dtype=np.int32)
for i in range(2, XMAX + 1):
    if spf[i] == 0:
        spf[i] = i
        if i * i <= XMAX:
            for j in range(i * i, XMAX + 1, i):
                if spf[j] == 0:
                    spf[j] = i
print(f"sieve {time.time()-t0:.0f}s", flush=True)

def admissible_below(X):
    return [p for p in range(7, X) if spf[p] == p and p % 5 != 1]

def pmin_at_or_above(X):
    p = max(X, 7)
    while True:
        if spf[p] == p and p % 5 != 1:
            return p
        p += 1

def greedy(primes, weight):
    taken, taken_set = [], set()
    for q in primes:
        x = q - 1; ok = True
        while x > 1:
            r = int(spf[x])
            if r in taken_set:
                ok = False; break
            while x % r == 0: x //= r
        if ok:
            taken.append(q); taken_set.add(q)
    return taken, math.fsum(weight(q) for q in taken)

def lp_solve(primes, weight):
    idx = {q: i for i, q in enumerate(primes)}
    n = len(primes)
    w = np.array([weight(q) for q in primes])
    rows, cols, vals = [], [], []
    e = 0
    for q in primes:
        x = q - 1
        while x > 1:
            r = int(spf[x])
            if r in idx:
                rows.append(e); cols.append(idx[r]); vals.append(1.0)
                rows.append(e); cols.append(idx[q]); vals.append(1.0)
                e += 1
            while x % r == 0: x //= r
    A = coo_matrix((vals, (rows, cols)), shape=(e, n)).tocsr()
    res = linprog(-w, A_ub=A, b_ub=np.ones(e), bounds=(0.0, 1.0), method="highs")
    x = res.x
    frac = int(np.sum((x > 1e-7) & (x < 1 - 1e-7)))
    support = sorted(primes[i] for i in np.nonzero(x > 0.5)[0])
    return dict(lp=float(-res.fun), status=int(res.status), edges=e, n=n,
                fractional=frac, support=support)

f_w = lambda q: math.log(q / (q - 1))
g_w = lambda q: 1.0 / (q - 1)
target_f = (Decimal(12) / Decimal(5)).ln()

out = {"f_form": {}, "g_form": {}}
for X in (1_850_000, 1_900_000, 2_000_000, 2_200_000, 2_500_000, 3_000_000, 4_000_000, 6_000_000):
    t1 = time.time()
    primes = admissible_below(X)
    taken, gs = greedy(primes, f_w)
    r = lp_solve(primes, f_w)
    integral = (r["fractional"] == 0)
    sup_eq = (r["support"] == taken)
    lp_dec = Decimal(repr(r["lp"])) + Decimal("1e-9")
    fX = (Decimal(X) / Decimal(X - 1)).ln()
    raw = (target_f - lp_dec) / fX
    omega = int(raw.to_integral_value(rounding=ROUND_CEILING)) if raw > 0 else None
    margin = min(float(raw - (omega - 1)), float(1 - (raw - (omega - 1)))) if omega else None
    out["f_form"][str(X)] = dict(greedy=gs, lp=r["lp"], integral=integral,
        support_eq_greedy=sup_eq, raw=float(raw) if raw > 0 else None,
        omega=omega, margin=margin, seconds=time.time() - t1)
    print(f"f X={X}: greedy={gs:.9f} lp={r['lp']:.9f} integral={integral} sup_eq={sup_eq} "
          f"raw={float(raw):.2f} omega>={omega} ({time.time()-t1:.0f}s)", flush=True)

for X in (2_600_000, 4_000_000, 5_200_000, 6_400_000):
    t1 = time.time()
    primes = admissible_below(X)
    taken, gs = greedy(primes, g_w)
    r = lp_solve(primes, g_w)
    integral = (r["fractional"] == 0)
    sup_eq = (r["support"] == taken)
    lp_dec = Decimal(repr(r["lp"])) + Decimal("1e-9")
    T_g = Decimal("7") / Decimal(5) - Decimal("1e-9")   # 7/5 minus deficit slack (deficit < 1e-80)
    gX = Decimal(1) / Decimal(X - 1)
    raw = (T_g - lp_dec) / gX
    t_bound = int(raw.to_integral_value(rounding=ROUND_CEILING)) if raw > 0 else None
    margin = min(float(raw - (t_bound - 1)), float(1 - (raw - (t_bound - 1)))) if t_bound else None
    pm = pmin_at_or_above(X)
    log10m = t_bound * Decimal(pm).log10() if t_bound else None
    out["g_form"][str(X)] = dict(greedy=gs, lp=r["lp"], integral=integral,
        support_eq_greedy=sup_eq, raw=float(raw) if raw > 0 else None,
        t_bound=t_bound, margin=margin, pmin=pm,
        log10_m=float(log10m) if log10m is not None else None, seconds=time.time() - t1)
    print(f"g X={X}: greedy_g={gs:.9f} lp={r['lp']:.9f} integral={integral} sup_eq={sup_eq} "
          f"raw={float(raw):.2f} t>={t_bound} pmin={pm} log10m>={float(log10m) if log10m else None:.0f} "
          f"({time.time()-t1:.0f}s)", flush=True)

with open("lts/lp_t227b_results.json", "w") as f:
    json.dump(out, f, indent=1)
print(f"TOTAL {time.time()-t0:.0f}s", flush=True)
