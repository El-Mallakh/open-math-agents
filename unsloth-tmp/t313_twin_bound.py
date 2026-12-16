# t313_twin_bound.py - D=1 TWIN branch forces m >= 111,546,435 (exact Fractions).
# Rig: D = 1 => phi/m = 1/3 + 1/(3m) (wall_three_phi_eq_m_add_D). m odd with
# <= 7 distinct odd prime factors => phi/m = prod (1-1/p) >= P7 (factorwise
# monotonicity + P_k strictly decreasing, both asserted) => m <= 38 (exact)
# => direct check kills all odd m <= 38 => >= 8 distinct odd prime factors
# => m >= 3*5*7*11*13*17*19*23 = 111,546,435. Twin branch: r = m+2 (kernel).
from fractions import Fraction as F
import json, math
oddp = [3, 5, 7, 11, 13, 17, 19, 23, 29]
P = [F(1)]
for p in oddp:
    P.append(P[-1] * F(p - 1, p))
for k in range(1, len(P) - 1):
    assert P[k+1] < P[k], ("P not decreasing", k)
for i in range(len(oddp) - 1):
    assert F(oddp[i]-1, oddp[i]) < F(oddp[i+1]-1, oddp[i+1]), ("factor mono", i)
P7 = P[7]
assert P7 == F(2*4*6*10*12*16*18, 4849845), P7
thr = 1 / (3 * (P7 - F(1, 3)))
assert thr < 39 and math.floor(thr) == 38, thr
def phi_small(n):
    c, d, t = 1, 2, n
    while d * d <= t:
        if t % d == 0:
            while t % d == 0:
                t //= d
            c *= d - 1
        d += 1
    if t > 1:
        c *= t - 1
    return c
bad = [m for m in range(3, 39, 2) if 3 * phi_small(m) == m + 1]
assert not bad, bad
m8 = 3*5*7*11*13*17*19*23
assert m8 == 111546435 and m8 < 2 * 10**8
out = {"tag": "t313_twin_bound", "P7": str(P7), "P7_float": float(P7),
       "m_le_threshold_exact": str(thr), "m_le_threshold_float": float(thr),
       "floor_threshold": 38, "small_m_D1_solutions": bad, "m8": m8,
       "conclusion": "D=1 (twin branch) => m >= 111546435 and r = m+2 >= 111546437",
       "census_consistency": "t313 census at 2e8 covers ALL m < m8: twin branch empty below 2e8"}
json.dump(out, open(".oma/scratch/t313_twin_bound.json", "w"), indent=1)
print("twin bound OK: D=1 => m >=", m8, "| P7 =", float(P7), "| thr =", float(thr))
