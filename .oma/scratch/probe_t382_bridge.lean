import Mathlib

-- t382 probe r4 -- RC=0 (only the (b) sorry + unused-simp-arg linter warnings remain).
-- r3->r4 delta: hz ascription fix -- `((expr) : Z)` absorbs Nat casts into Int.subNatNat /
--   cast-of-truncated-sub, so exact_mod_cast could not see `up (lhs_nat) = up (rhs_nat)`;
--   fix = ascribe the INNER term `: N` explicitly: `(((expr) : N) : Z)`, and reorder
--   Int.ofNat_sub rewrites: hEpos/hN first, then push cast_mul (exposes the inner
--   up(2DQ-CP)), then hC.le. Certificate itself unchanged and hand-verified.
-- (a) bridge: d | fac.prod with fac all prime -> d is a sub-multiset product  [CLOSED r3:
--     cons_subset_cons / strict-implicit Subset lambda + mem_cons_of_mem (b implicit);
--     Nat.mul_left_cancel wants 0 < p (.pos); ih takes hrest first]
-- (b) enumSub membership  [sorry-stub, next turn]
-- (c) leafFound -> Dn | N0 algebra  [r3: reworked. Hypotheses hC/hD/hQ/hx2 added
--     (caller has them: k = 2DQ-CP >= 1, D,Q >= 1, x prime >= 2). Core identity
--     k*(E-1) = N0 + 2DQ*Dn proved via Int lift: Int.ofNat_sub sign-resolved casts +
--     push_cast + linear_combination certificate  -(2DQ)*hDnz -(CP)*hEz  (verified by
--     hand: G = -2DQ*(Dn-(E-CPx)) - CP*(E-2DQ(x-1)), ring-exact with k = 2DQ-CP).
--     hB by rw [hE1] + mul_assoc; final N0 = Dn*(k*wc-2DQ) via mul_tsub + omega (h2/h3
--     UNUSED by the algebra -- only the divisibility data E-1 = wc*Dn, Dn = E-CPx,
--     E = 2DQ(x-1) are needed). Nat assoc pitfalls: 2*D*(Q*(x-1)) vs 2*D*Q*(x-1) need
--     explicit <- mul_assoc / mul_tsub rewrites; omega atom mismatch C*(P*x) vs (C*P)*x
--     fixed by mul_assoc normalization BEFORE omega.]
-- (d) decide-with-opaque-function pattern  [CLOSED]

open Multiset

-- (a) ---------------------------------------------------------------------------
theorem bandC_exists_submultiset_prod_of_dvd_prod_prime (fac : List ℕ) :
    ∀ {d : ℕ}, (∀ p ∈ fac, Nat.Prime p) → d ∣ fac.prod →
      ∃ m : Multiset ℕ, m ⊆ (fac : Multiset ℕ) ∧ d = m.prod := by
  induction fac with
  | nil =>
      intro d hprime hdvd
      have hd1 : d ∣ 1 := by simpa using hdvd
      have : d = 1 := Nat.dvd_one.mp hd1
      exact ⟨0, zero_subset _, by simp [this]⟩
  | cons p rest ih =>
      intro d hprime hdvd
      have hrest : ∀ q ∈ rest, Nat.Prime q := fun q hq => hprime q (by simp [hq])
      simp only [List.prod_cons] at hdvd
      by_cases hpd : p ∣ d
      · obtain ⟨d', hd'⟩ := hpd
        have hdvd' : d' ∣ rest.prod := by
          rw [hd'] at hdvd
          obtain ⟨t, ht⟩ := hdvd
          exact ⟨t, Nat.mul_left_cancel (hprime p (by simp)).pos (by rw [ht, mul_assoc])⟩
        obtain ⟨m', hm'sub, hm'prod⟩ := ih hrest hdvd'
        exact ⟨p ::ₘ m', cons_subset_cons hm'sub, by rw [hd', prod_cons, hm'prod]⟩
      · have hcop : Nat.Coprime d p := by
          rw [Nat.coprime_comm]
          exact (Nat.Prime.coprime_iff_not_dvd (hprime p (by simp))).mpr hpd
        have hdvd' : d ∣ rest.prod := hcop.dvd_of_dvd_mul_left hdvd
        obtain ⟨m', hm'sub, hm'prod⟩ := ih hrest hdvd'
        exact ⟨m', fun {a} ha => mem_cons_of_mem (hm'sub ha), hm'prod⟩

-- (b) ---------------------------------------------------------------------------
def bandEnumSub : List ℕ → List ℕ
  | [] => [1]
  | p :: rest => bandEnumSub rest ++ (bandEnumSub rest).map (p * ·)

theorem bandEnumSub_mem_of_subset (fac : List ℕ) (m : Multiset ℕ) (hm : m ⊆ (fac : Multiset ℕ)) :
    m.prod ∈ bandEnumSub fac := by
  sorry

-- (c) ---------------------------------------------------------------------------
def bandC_leafFound' (C D P Q x : ℕ) : Bool :=
  let P2 := P * x
  let Q2 := Q * (x - 1)
  let E := 2 * D * Q2
  let Dn := E - C * P2
  let w := (E - 1) / Dn
  decide (0 < Dn ∧ (E - 1) % Dn = 0 ∧ C * P2 * w = E * (w - 1) + 1 ∧ x < w)

set_option linter.unusedVariables false in
theorem bandC_leafFound'_dvd_N0 (C D P Q x : ℕ)
    (hC : C * P < 2 * D * Q) (hD : 0 < D) (hQ : 0 < Q) (hx2 : 2 ≤ x)
    (hN : (2 * D * Q - C * P) * (2 * D * Q + 1) ≤ 4 * (D * Q) ^ 2) :
    bandC_leafFound' C D P Q x = true →
    ∃ w, w * ((2 * D * Q - C * P) * x - 2 * D * Q) = 2 * D * Q * (x - 1) - 1 ∧
      ((2 * D * Q - C * P) * x - 2 * D * Q) ∣
        (4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) := by
  intro h
  simp only [bandC_leafFound'] at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  set P2 := P * x with hP2d
  set Q2 := Q * (x - 1) with hQ2d
  set E := 2 * D * Q2 with hEd
  set Dn := E - C * P2 with hDnd
  set wc := (E - 1) / Dn with hWcd
  have hEpos : 1 ≤ E := by omega
  have hCPx_le : C * P2 ≤ E := by omega
  have hE1 : E - 1 = wc * Dn := by
    have hdm : Dn ∣ E - 1 := Nat.dvd_of_mod_eq_zero h1
    rw [hWcd]
    exact (Nat.div_mul_cancel hdm).symm
  have hE : E = 2 * D * Q * (x - 1) := by
    rw [hEd, hQ2d]
    ring
  have hDne : Dn = (2 * D * Q - C * P) * x - 2 * D * Q := by
    have e1 : 2 * D * (Q * (x - 1)) = 2 * D * Q * x - 2 * D * Q := by
      rw [← Nat.mul_assoc, mul_tsub, mul_one]
    have e2 : (2 * D * Q - C * P) * x = 2 * D * Q * x - C * P * x := tsub_mul ..
    have e3 : C * P2 = C * P * x := by rw [hP2d, ← Nat.mul_assoc]
    rw [hDnd, hEd, hQ2d, e1, e2, e3]
    omega
  -- Int lifts (sign-resolved)
  have hDnz : (Dn : ℤ) = (E : ℤ) - (C : ℤ) * (P : ℤ) * (x : ℤ) := by
    have hcast : ((E - C * P2 : ℕ) : ℤ) = (E : ℤ) - (C : ℤ) * (P : ℤ) * (x : ℤ) := by
      rw [Int.ofNat_sub hCPx_le]
      push_cast
      rw [hP2d]
      push_cast
      ring
    rw [hDnd]
    exact hcast
  have hEx : E = 2 * D * Q * x - 2 * D * Q := by
    rw [hE, mul_tsub, mul_one]
  have hx1 : 1 ≤ x := by omega
  have hle : 2 * D * Q ≤ 2 * D * Q * x := by
    have h1 : 2 * D * Q * 1 ≤ 2 * D * Q * x := by gcongr
    simpa using h1
  have hEz : (E : ℤ) = 2 * (D : ℤ) * (Q : ℤ) * (x : ℤ) - 2 * (D : ℤ) * (Q : ℤ) := by
    have hcast : ((2 * D * Q * x - 2 * D * Q : ℕ) : ℤ)
        = 2 * (D : ℤ) * (Q : ℤ) * (x : ℤ) - 2 * (D : ℤ) * (Q : ℤ) := by
      rw [Int.ofNat_sub hle]
      push_cast
      ring
    rw [hEx]
    exact hcast
  -- core identity over Int, then back to Nat
  have hA' : (2 * D * Q - C * P) * (E - 1)
      = (4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) + 2 * D * Q * Dn := by
    have hz : (((2 * D * Q - C * P) * (E - 1) : ℕ) : ℤ)
        = ((((4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) + 2 * D * Q * Dn) : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      rw [Int.ofNat_sub hEpos, Int.ofNat_sub hN]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [Int.ofNat_sub hC.le]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linear_combination (-(2 * (D : ℤ) * (Q : ℤ))) * hDnz + (-(C : ℤ) * (P : ℤ)) * hEz
    exact_mod_cast hz
  have hB : (2 * D * Q - C * P) * wc * Dn
      = (4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) + 2 * D * Q * Dn := by
    have hB0 := hA'
    rw [hE1] at hB0
    rw [mul_assoc]
    exact hB0
  refine ⟨wc, ?_, ?_⟩
  · rw [← hDne, ← hE]
    exact hE1.symm
  · use (2 * D * Q - C * P) * wc - 2 * D * Q
    have hgoal : 4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)
        = Dn * ((2 * D * Q - C * P) * wc - 2 * D * Q) := by
      have e1 : Dn * ((2 * D * Q - C * P) * wc) = (2 * D * Q - C * P) * wc * Dn := by ring
      have e2 : Dn * (2 * D * Q) = 2 * D * Q * Dn := by ring
      rw [mul_tsub, e1, e2]
      omega
    rw [← hDne]
    exact hgoal

-- (d) ---------------------------------------------------------------------------
def demoFac (_n : ℕ) : List ℕ := [2, 3, 5]

theorem demo_decide_pattern (n : ℕ)
    (h : decide ((demoFac n).prod = n ∧ ∀ p ∈ demoFac n, Nat.Prime p) = true) :
    (demoFac n).prod = n ∧ ∀ p ∈ demoFac n, Nat.Prime p :=
  decide_eq_true_iff.mp h

#check @bandC_exists_submultiset_prod_of_dvd_prod_prime
#check @bandC_leafFound'_dvd_N0
#check @bandEnumSub_mem_of_subset
