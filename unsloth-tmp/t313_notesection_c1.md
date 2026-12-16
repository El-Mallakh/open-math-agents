## Turn 313 (2026-12-16 00:06Z) - MOD-3 ELIMINATION + UNCONDITIONAL D-SPLIT: wall_t313.lean RC=0 zero warnings FIRST compile (424 lines = wall_t312 verbatim + 126-line t313 section; 33 decls total, 11 new name-disjoint); census 2e8 ALL ZERO/EXACT (48.5 s, chunked scan); twin-branch bound m >= 111,546,435 (exact Fractions); window cap 928/2779 UNCHANGED (queue item 5 done); verdicts #299090/#296670/#299670/#299498 all still OPEN (merged=False, live-checked)

- WHY: the t312 invariants close mod 3 against the equation: D := 3*phi(m) - m gives D = -m (mod 3), so 3 | m => 3 | D => (pinned_D_dvd).2 3 | 3*phi+1 => 3 | 1. Hence m not= 0 mod 3 on the wall surface - the 3|m sub-branch dies outright. And D odd + D >= 1 + D != 3 => UNCONDITIONAL dichotomy D = 1 or D >= 5 (t312's wall_D_ge_5 needed hd3 : 3 <= D as a hypothesis - now discharged). D = 1 forces r = m+2, 3*phi(m) = m+1, m = 2 mod 3 (rigid TWIN branch); D >= 5 kernelizes m >= 5*(r-1)-1 (t312 had it only as a hand note at r >= 557).
- PROBE: probe_t313.lean r1 = 1 error (P5 `refine <;> omega`: omega abstracts the PRODUCT (3*phi-m)*(r-1) as an opaque atom - hD1 : D = 1 cannot be substituted inside it) -> fix: `rw [hD1] at i2; simp only [one_mul] at i2`, then linear omega; r2 RC=0 zero warnings (compile_probe_t313_r1.log 348 B preserves the class; r2 log 0 B). The other 6 patterns (disjunctive omega D%6 in {1,5}, the D-split, the mul_le_mul_right nonlinear step) passed r1 as-is.
- NEW DECLARATIONS (11), t313 section:
  * wall_three_phi_eq_m_add_D: 3*phi(m) = m + D (normalization from pinned_three_phi_gt; omega).
  * wall_D_dvd_mplus1: D | m+1 (standalone = pinned_D_dvd.1).
  * wall_m_not_dvd_3: NOT 3 | m (the mod-3 elimination). Spine: intro h3m; obtain t (m = 3t); 3 | D via witness phi - t (omega, m < 3*phi); Nat.dvd_trans into (pinned_D_dvd).2 : D | 3*phi+1; obtain k; omega (3k = 3phi+1).
  * wall_m_mod3_cases: m % 3 = 1 v 2 (disjunctive omega from m%3 != 0).
  * wall_m_mod6_cases: m % 6 = 1 v 5 (odd + never-3-div).
  * wall_D_mod3_eq: (3*phi - m) % 3 = (3 - m%3) % 3 (unconditional congruence, hle only; omega).
  * wall_D_mod6_cases: D % 6 = 1 v 5 (GENERAL form of t312's mod36_D_mod6; pinned_D_odd + wall_D_not3 => D%3 != 0; disjunctive omega).
  * wall_D_split: D = 1 v D >= 5 UNCONDITIONAL (odd + >=1 + !=3; omega disjunction).
  * wall_D_eq_1_forces: D = 1 => r = m+2 AND 3*phi = m+1 AND m % 3 = 2 (TWIN branch; rw-then-omega per the r1 lesson).
  * wall_D_ge_5_m_lower: D >= 5 => m + 1 >= 5*(r-1) (NONLINEAR step: Nat.mul_le_mul_right (r-1) hd5; omega only rewrites the SHARED product atom (3*phi-m)*(r-1) - it cannot see through products on its own).
  * wall_dichotomy: merge-ready wall-surface normal form - TWIN (D=1, r=m+2, 3phi=m+1, m=2 mod 3) OR MAIN (D>=5, m >= 5(r-1)-1, D=1/5 mod 6, m=1/5 mod 6); pure assembly (rcases + Or.inl/inr over the 8 lemmas).
