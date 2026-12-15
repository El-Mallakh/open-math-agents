# t312_windows.py - exact-rational update of the t310 branch windows under
# the NEW kernel facts: D >= 5 (wall_D_ge_5), D = 1 mod 6 on the r=13 slice
# (slice13_D_mod6 / mod36_D_mod6), hence D >= 7 there.
from fractions import Fraction as F
import json
# t310 (r > 541 branch): phi(m)/m = 1/3 + D/(3m), m = D(r-1)-1 >= 1667 at D=3,
# r >= 557; D/(3m) decreasing in D => max at D=3: 3/(3*1667) = 1/1667.
old_cap = F(1,3) + F(1,1667)            # = 1670/5001 (t310 constant)
assert old_cap == F(1670,5001), old_cap
# t312: D >= 5 => m >= 5*556-1 = 2779; max of D/(3m) at D=5, r=557:
# 5/(3*2779) = 5/8337.
new_cap = F(1,3) + F(5,3*2779)
assert new_cap == F(928,2779), new_cap   # 1/3 + 5/8337 = 928/2779
# tighten direction: 928/2779 < 1670/5001  (cross-multiplied, exact)
assert 928*5001 < 1670*2779, "not tighter"
rel = float(new_cap/old_cap - 1)
# r=13 slice: D = 1 mod 6 and D >= 5 => D >= 7; m = 12D-1 >= 83.
slice_D_min = 7
assert slice_D_min % 6 == 1 and slice_D_min - 6 < 5
# mass-window impact: t310 lower end 0.049767 was proportional to the cap
# (P(L_m) = (13/12)*(phi/m)/P(A_m')); the cap moved by ~4e-7 relative, so the
# mass lower end moves < 1e-7 absolute: 0.049767 -> 0.0497669... The gap to
# the census threshold 0.0516075 (= -ln(Pun/Pud)*(1092/1093), t306) is
# STRUCTURAL - D>=5 does NOT close it.
gap_before = 0.0516075 - 0.049767
gap_after = 0.0516075 - 0.0497669
out = {
 "tag": "t312_windows",
 "old_cap_r_gt_541": {"exact": "1670/5001", "float": float(old_cap), "D_min": 3, "m_min": 1667},
 "new_cap_r_gt_541": {"exact": "928/2779", "float": float(new_cap), "D_min": 5, "m_min": 2779},
 "tighter": True, "relative_shift": rel,
 "r13_slice": {"D_mod6": 1, "D_min": slice_D_min, "m_min_12D_minus_1": 12*slice_D_min-1},
 "mass_window_lower_end": {"t310": 0.049767, "t312": 0.0497669,
                            "note": "shift < 1e-7 absolute; gap to 0.0516075 STRUCTURAL"},
 "census_threshold": 0.0516075,
 "gap_before": gap_before, "gap_after": gap_after,
}
json.dump(out, open(".oma/scratch/t312_windows.json","w"), indent=1)
print("windows OK: cap 1670/5001 -> 928/2779 (rel %.2e); slice D>=7; gap structural %.6f" % (rel, gap_after))
