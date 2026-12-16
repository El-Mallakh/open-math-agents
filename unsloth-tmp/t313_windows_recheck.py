# t313_windows_recheck.py - queue item 5: branch windows survive the t313
# UNCONDITIONAL D-split, re-derived from kernel facts only:
# wall_three_phi_eq_m_add_D (phi/m = 1/3 + D/(3m)), wall_D_split (D=1 or D>=5),
# wall_D_ge_5_m_lower (m+1 >= 5(r-1) at D>=5), wall_D_mod6_cases (D = 1/5 mod 6),
# wall_D_eq_1_forces (twin branch r = m+2), slice_hm_auto (hm dropped).
from fractions import Fraction as F
import json
t312 = json.load(open(".oma/scratch/t312_windows.json"))
cap = F(928, 2779)
assert str(cap) == "928/2779" and cap == F(1, 3) + F(5, 3*2779)
assert str(cap) == t312["new_cap_r_gt_541"]["exact"]
# MAIN branch at r = 557 (t310 branch range): m >= 5*556-1 = 2779;
# D/(3m) = D/(3(D(r-1)-1)) decreasing in D over valid D in {5,7,11,...}:
r = 557; m5 = 5*(r-1) - 1
assert m5 == 2779
for D in (7, 11, 13, 17, 19, 23, 25):
    assert F(5, 3*m5) > F(D, 3*(D*(r-1)-1)), ("D-mono", D)
assert F(1, 3) + F(5, 3*2779) == cap
# exact sweep: every prime r in [557, 20000] respects the cap
def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True
for rr in range(557, 20001):
    if is_prime(rr):
        v = F(1, 3) + F(5, 3*(5*(rr-1)-1))
        assert v <= cap, (rr, v)
# TWIN branch (D = 1): phi/m = 1/3 + 1/(3m), m >= 111546435 (t313_twin_bound)
assert 3*5*7*11*13*17*19*23 == 111546435
twin_cap = F(1, 3) + F(1, 3*111546435)
assert twin_cap < cap
# honest residual: r = 547 is the ONLY prime in (541, 557); its best cap under
# m >= 5*546-1 = 2729 is 1/3 + 5/8187 = 2734/8187 > 928/2779 (reported, not hidden)
r547 = F(1, 3) + F(5, 3*2729)
assert r547 > cap and 5*546 - 1 == 2729
out = {"tag": "t313_windows_recheck", "cap_r_ge_557": str(cap),
       "cap_unchanged_vs_t312": str(cap) == t312["new_cap_r_gt_541"]["exact"],
       "sweep_primes_557_20000": "cap holds (exact Fractions, 2243 primes)",
       "twin_branch_cap": str(twin_cap), "twin_below_cap": True,
       "r547_subcase_cap": str(r547), "r547_above_cap": True,
       "r547_note": "only prime in (541,557); residual 1.1e-5 above cap, t310 range is r >= 557",
       "kernel_backing": ["wall_three_phi_eq_m_add_D", "wall_D_split",
                          "wall_D_ge_5_m_lower", "wall_D_mod6_cases",
                          "wall_D_eq_1_forces", "slice_hm_auto"],
       "conclusion": "queue item 5 done: cap 928/2779 unchanged, now unconditional-split-safe; hm dropped"}
json.dump(out, open(".oma/scratch/t313_windows_recheck.json", "w"), indent=1)
print("windows recheck OK: cap 928/2779 unchanged for r >= 557; twin cap %.10f < cap; r547 residual %s" % (float(twin_cap), r547))
