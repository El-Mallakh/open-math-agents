-- probe_t312.lean - pattern probe for wall_t312.lean (t312).
-- NEW wall invariants beyond the t290 kit + t311 slice:
--  (1) wall_D_not3: 3 | D => D | 3*phi(m)+1 (pinned_D_dvd) => 3 | 1 - NO extra
--      hypotheses (pinned_D_id_1's rhs shape does it).
--  (2) wall_D_ge_5: D >= 3 (wall hyp) + D odd (pinned_D_odd, phi even via
--      Nat.totient_even) + D != 3 (from (1)) => D >= 5. Tightens the t310
--      branch windows: m = D(r-1)-1 >= 5*556-1 = 2779 for r >= 557.
--  (3) r=13 slice upgrades: D odd + 12D = m+1 => m = 11 mod 24; CRT with
--      m = 11 mod 36 => m = 11 mod 72. And the GENERAL fact the t312 census
--      found true for ALL 277,778 slice candidates: m = 11 mod 36 =>
--      D = 3*phi(m)-m = 1 mod 6 (D odd via totient_even; D = -m = 1 mod 3).
--  (4) slice_hm_auto: 0 < m from heq alone (m=0 => heq reduces to 1 = 0 via
--      Nat.totient_zero) - drops the hm hypothesis of slice_uniform_identity.
-- Kit signatures stubbed as AXIOMS verbatim from slice_t311.lean (pattern-probe
-- lesson: never proved stub bodies). Mathlib names verified this turn:
--   Nat.totient_even (hn : 2 < n) : Even n.totient   [Data/Nat/Totient.lean:123]
--   even_iff_two_dvd : Even a <-> 2 | a              [Algebra/Ring/Parity.lean:80]
--   Nat.totient_zero : phi 0 = 0                     [Data/Nat/Totient.lean:44]

import Mathlib

open Nat

axiom pinned_D_id_1 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    r * (3 * m.totient - m) = 3 * m.totient + 1
axiom pinned_D_id_2 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) * (r - 1) = m + 1
axiom pinned_D_dvd (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (3 * m.totient - m) ∣ m + 1 ∧ (3 * m.totient - m) ∣ 3 * m.totient + 1
axiom pinned_three_phi_gt (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m < 3 * m.totient
axiom pinned_D_odd (m : ℕ) (hle : m ≤ 3 * m.totient) (hphi : 2 ∣ m.totient)
    (hmodd : m % 2 = 1) : (3 * m.totient - m) % 2 = 1
axiom slice_uniform_identity (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm : 0 < m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (m.totient : ℚ) / (m : ℚ)
      = (r : ℚ) / (3 * ((r : ℚ) - 1)) + 1 / (3 * (m : ℚ) * ((r : ℚ) - 1))

-- (1) 3 never divides D
lemma wall_D_not3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    ¬ (3 : ℕ) ∣ 3 * m.totient - m := by
  intro h3
  have hdvd := (pinned_D_dvd r m hr hrn heq).2
  have h3d : 3 ∣ 3 * m.totient + 1 := Nat.dvd_trans h3 hdvd
  obtain ⟨k, hk⟩ := h3d
  omega

-- (2) D >= 5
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

-- (3) r=13 slice upgrades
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

lemma slice13_m_mod24 (m : ℕ) (hrn : ¬ (13 : ℕ) ∣ m)
    (heq : 13 * m + 1 = 3 * (13 * m).totient) :
    m % 24 = 11 := by
  have hdodd := slice13_D_odd m hrn heq
  have i2 : (3 * m.totient - m) * 12 = m + 1 := by
    have j := pinned_D_id_2 13 m (by decide) hrn heq
    omega
  omega

lemma slice13_m_mod72 (m : ℕ) (h36 : 36 * m.totient = 13 * m + 1)
    (h24 : m % 24 = 11) : m % 72 = 11 := by omega

-- GENERAL census fact: m = 11 mod 36 => D = 1 mod 6 (unconditional given hle;
-- hle is automatic in every wall context via pinned_three_phi_gt)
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

-- (4) 0 < m automatic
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
