/-!
# t312 SECTION - wall invariants beyond the t311 slice + census cross-checked.
# All 9 patterns probe-validated FIRST (probe_t312.lean, RC=0 zero warnings,
# compile_probe_t312_r2.log; kit + slice stubbed as axioms there per the
# pattern-probe lesson). Real proofs below: kit = t290 pinned lemmas (part 1),
# slice lemmas = t311 section (part 2). Mathlib names verified this turn:
#   Nat.totient_even (hn : 2 < n) : Even n.totient  [Data/Nat/Totient.lean:123]
#   even_iff_two_dvd : Even a <-> 2 | a             [Algebra/Ring/Parity.lean:80]
#   Nat.totient_zero : phi 0 = 0                    [Data/Nat/Totient.lean:44]
#
# (1) wall_D_not3 / wall_D_ge_5: D := 3*phi(m) - m is NEVER divisible by 3
#   (3 | D => D | 3*phi(m)+1 via pinned_D_dvd => 3 | 1), so with D odd
#   (pinned_D_odd) and D >= 3 (wall hyp) we get D >= 5. Tightens the t310
#   branch windows: m = D(r-1)-1 >= 5*556-1 = 2779 for r >= 557 (was 1667
#   at D=3); phi(m)/m <= 1/3 + 5/8337 = 928/2779 (was 1670/5001) - exact
#   rationals cross-checked in t312_windows.py; the window moves by ~4e-7
#   relative, the 0.0498-vs-0.0516 census-threshold gap is STRUCTURAL.
# (2) r=13 slice upgrades: D odd + 12D = m+1 => m = 11 mod 24; CRT with
#   m = 11 mod 36 (slice13_m_mod36) => m = 11 mod 72; and the GENERAL census
#   fact: m = 11 mod 36 => D = 1 mod 6 (t312_census.json: ALL 277,778 slice
#   candidates <= 1e7 have D % 6 = 1; 1e8 run pending). D >= 5 then gives
#   D >= 7 on the slice (D = 1 mod 6 excludes 5).
# (3) slice_hm_auto: 0 < m from heq ALONE (m = 0 => heq : 1 = 0 via
#   Nat.totient_zero) - slice_uniform_identity_auto drops the hm hypothesis.
# Census context (t312_census.json / t312_census_1e8.json): odd m in [3,1e7]:
#   D | m+1 ZERO hits (t310 2e6 boundary reproduced exactly: 999,999 with
#   D >= 3); D >= 3 holds for ALL 4,999,999 odd m >= 3 (first possible
#   failure: odd primorial-8 m = 111,546,435, phi = 36,495,360, D truncates
#   to 0); D even ZERO (pinned_D_odd cross-checked at scale); slice identity
#   36*phi = 13m+1 ZERO hits over m = 11 mod 36.
-/

-- (1) 3 never divides D (no extra hypotheses: pinned_D_id_1's rhs shape)
lemma wall_D_not3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    ¬ (3 : ℕ) ∣ 3 * m.totient - m := by
  intro h3
  have hdvd := (pinned_D_dvd r m hr hrn heq).2
  have h3d : 3 ∣ 3 * m.totient + 1 := Nat.dvd_trans h3 hdvd
  obtain ⟨k, hk⟩ := h3d
  omega

-- (2) D >= 5 (odd + not-3-divisible + >= 3)
lemma wall_D_ge_5 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1)
    (hd3 : 3 ≤ 3 * m.totient - m) :
    5 ≤ 3 * m.totient - m := by
  have hgt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := by omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hne : 3 * m.totient - m ≠ 3 := by
    intro h
    have hD3 : 3 ∣ 3 * m.totient - m := by omega
    exact wall_D_not3 r m hr hrn heq hD3
  omega

-- (3) r=13 slice: D odd
lemma slice13_D_odd (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    (3 * m.totient - m) % 2 = 1 := by
  have h36 : 36 * m.totient = 13 * m + 1 := by
    have i1 := pinned_D_id_1 13 m (by decide) hrn heq
    omega
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hodd : m % 2 = 1 := by omega
  have hle : m ≤ 3 * m.totient := by omega
  exact pinned_D_odd m hle hphi hodd

-- (4) r=13 slice: m = 11 mod 24 (D odd + 12D = m+1)
lemma slice13_m_mod24 (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    m % 24 = 11 := by
  have hdodd := slice13_D_odd m hrn heq
  have i2 : (3 * m.totient - m) * 12 = m + 1 := by
    have j := pinned_D_id_2 13 m (by decide) hrn heq
    omega
  omega

-- (5) r=13 slice: m = 11 mod 72 (CRT with slice13_m_mod36)
lemma slice13_m_mod72 (m : ℕ) (h36 : 36 * m.totient = 13 * m + 1)
    (h24 : m % 24 = 11) : m % 72 = 11 := by omega

-- (6) GENERAL: m = 11 mod 36 => D = 1 mod 6 (census-verified on ALL 277,778
-- candidates <= 1e7; hle automatic in wall contexts via pinned_three_phi_gt)
lemma mod36_D_mod6 (m : ℕ) (hle : m ≤ 3 * m.totient) (h : m % 36 = 11) :
    (3 * m.totient - m) % 6 = 1 := by
  have h2m : 2 < m := by omega
  have hphi : 2 ∣ m.totient := even_iff_two_dvd.mp (totient_even h2m)
  have hodd : m % 2 = 1 := by omega
  have hdodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hodd
  omega

lemma slice13_D_mod6 (m : ℕ) (h36 : 36 * m.totient = 13 * m + 1) :
    (3 * m.totient - m) % 6 = 1 := by
  have hle : m ≤ 3 * m.totient := by omega
  have h36m : m % 36 = 11 := by omega
  exact mod36_D_mod6 m hle h36m

-- (7) 0 < m automatic (drops the hm hypothesis of slice_uniform_identity)
lemma slice_hm_auto (r m : ℕ) (_hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : 0 < m := by
  by_contra h
  have h0 : m = 0 := by omega
  subst h0
  simp only [Nat.zero_add, Nat.totient_zero, mul_zero] at heq
  omega

lemma slice_uniform_identity_auto (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (m.totient : ℚ) / (m : ℚ)
      = (r : ℚ) / (3 * ((r : ℚ) - 1)) + 1 / (3 * (m : ℚ) * ((r : ℚ) - 1)) :=
  slice_uniform_identity r m hr hrn (slice_hm_auto r m hr hrn heq) heq
