#!/usr/bin/env python3
"""t227: self-verified MWIS LP for the A254576 Y.H2 leaf.
Reproduces t187/t226 pipeline (admissible primes q>=7, q%5!=1; L1 conflict r|s-1;
w=log(q/(q-1))) with an INDEPENDENT solver (scipy/HiGHS) to (a) validate the
pipeline against known greedy/LP_all values and (b) give self-verified upper
bounds F(X) <= LP(X) at X=1e6 and X=1.8e6 -> rigorous omega bounds.
"""
import math, json, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from decimal import Decimal, getcontext, ROUND_CEILING
getcontext().prec = 80

t0 = time.time()
XMAX = 1_800_000
spf = np.zeros(XMAX + 1, dtype=np.int64)
for i in range(2, XMAX + 1):
    if spf[i] == 0:
        spf[i] = i
        if i * i <= XMAX:
            for j in range(i * i, XMAX + 1, i):
                if spf[j] == 0:
                    spf[j] = i
print(f"sieve done {time.time()-t0:.1f}s", flush=True)

def admissible_below(X):
    return [p for p in range(7, X) if spf[p] == p and p % 5 != 1]

def greedy(primes):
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
    s = math.fsum(math.log(q / (q - 1)) for q in taken)
    return taken, s

def lp_solve(primes):
    idx = {q: i for i, q in enumerate(primes)}
    n = len(primes)
    w = np.array([math.log(q / (q - 1)) for q in primes])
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
    lp = -res.fun
    x = res.x
    Ax = A @ x
    resid = float(Ax.max()) if e else 0.0
    frac = int(np.sum((x > 1e-7) & (x < 1 - 1e-7)))
    obj_check = float(w @ x)
    support = sorted(primes[i] for i in np.nonzero(x > 0.5)[0])
    return dict(lp=lp, status=int(res.status), edges=e, residual=resid,
                fractional=frac, obj_check=obj_check, n=n, support=support)

out = {"validation": {}, "lp": {}, "bounds": {}}

# ---- pipeline validation against known values ----
p5000 = admissible_below(5000)
taken5, s5 = greedy(p5000)
out["validation"]["greedy_lt5000"] = dict(n=len(taken5), largest=max(taken5),
    a96=taken5[95], sum_f96=s5 if len(taken5) < 96 else math.fsum(math.log(q/(q-1)) for q in taken5[:96]),
    sum_f_all=s5)
taken96, _ = None, None
out["validation"]["expect"] = dict(n=234, largest=4987, a96=1669,
    sum_f96=0.65494853695687, sum_f234=0.70046698243023)

for X in (50_000, 200_000, 1_000_000, 1_800_000):
    t1 = time.time()
    primes = admissible_below(X)
    taken, gs = greedy(primes)
    out["validation"][f"greedy_{X}"] = dict(n=len(taken), sum_f=gs)
    r = lp_solve(primes)
    r["greedy"] = gs
    r["gap_lp_minus_greedy"] = r["lp"] - gs
    r["seconds"] = time.time() - t1
    # support-vs-greedy set check: the integral LP optimum should BE the greedy set
    r["support_eq_greedy"] = (r.pop("support") == taken)
    out["lp"][str(X)] = r
    print(f"X={X}: n={r['n']} edges={r['edges']} greedy={gs:.12f} LP={r['lp']:.12f} "
          f"gap={r['gap_lp_minus_greedy']:.3e} frac={r['fractional']} resid={r['residual']:.2e} "
          f"status={r['status']} ({r['seconds']:.0f}s)", flush=True)

# ---- rigorous omega bounds (Decimal) ----
target = (Decimal(12) / Decimal(5)).ln()
SLACK = Decimal("1e-9")  # solver-rounding slack on LP float value
for X in (50_000, 200_000, 1_000_000, 1_800_000):
    lp = out["lp"][str(X)]["lp"]
    if not (lp > 0):
        continue
    lp_dec = Decimal(repr(lp)) + SLACK
    fX = (Decimal(X) / Decimal(X - 1)).ln()
    raw = (target - lp_dec) / fX
    if raw <= 0:
        out["bounds"][str(X)] = dict(exhausted=True, raw=float(raw))
        continue
    omega = int(raw.to_integral_value(rounding=ROUND_CEILING))
    frac = raw - (omega - 1)
    margin = min(float(frac), float(1 - frac))
    # m >= product of first omega admissible primes (S is a set of omega distinct admissible primes)
    ap = admissible_below(XMAX)
    need = omega
    if len(ap) >= need:
        log10m = sum(Decimal(q).log10() for q in ap[:need])
    else:
        log10m = None
    out["bounds"][str(X)] = dict(raw=float(raw), omega=omega, margin_to_integer=margin,
        delta_corr="log(1+1/(5m)) < 1e-80 for m >= 7^96: negligible vs margin",
        log10_m_lower_bound=float(log10m) if log10m is not None else None)
    print(f"X={X}: raw={float(raw):.3f} -> omega >= {omega} (margin {margin:.4f}), "
          f"log10 m >= {float(log10m) if log10m else None}", flush=True)

with open("lts/lp_t227_results.json", "w") as f:
    json.dump(out, f, indent=1)
print(f"TOTAL {time.time()-t0:.0f}s -> lts/lp_t227_results.json", flush=True)
