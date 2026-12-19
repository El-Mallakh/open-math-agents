import Mathlib

-- t382 probe r2: kernel-side pieces for the bandCRecDiv leaf-level divisor certificate.
-- (a) bridge: d | fac.prod with fac all prime -> d is a sub-multiset product
--     [nil case + ih plumbing + coprime/cons split PROVED; two Multiset-subset
--      steps sorried: plumbing names for next turn]
-- (b) enumSub + membership plumbing  [sorry-stub, next turn]
-- (c) leafFound -> Dn | N0 algebra  [CLOSED r1 except dsimp stall; r2 removes it]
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
          exact ⟨t, Nat.mul_left_cancel (hprime p (by simp)).ne_zero (by rw [ht, mul_assoc])⟩
        obtain ⟨m', hm'sub, hm'prod⟩ := ih hrest hdvd'
        -- TODO r3: p ::ₘ m' ⊆ p :: rest from m' ⊆ rest (Multiset cons-subset lemma name)
        exact ⟨p ::ₘ m', by sorry, by rw [hd', hm'prod]; simp⟩
      · have hcop : Nat.Coprime d p := by
          rw [Nat.coprime_comm]
          exact (Nat.Prime.coprime_iff_not_dvd (hprime p (by simp))).mpr hpd
        have hdvd' : d ∣ rest.prod := hcop.dvd_of_dvd_mul_left hdvd
        obtain ⟨m', hm'sub, hm'prod⟩ := ih hrest hdvd'
        -- TODO r3: m' ⊆ rest -> m' ⊆ p :: rest (Multiset skip-subset lemma name)
        exact ⟨m', by sorry, hm'prod⟩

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

theorem bandC_leafFound'_dvd_N0 (C D P Q x : ℕ)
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
  have hE1 : E - 1 = wc * Dn := by
    have hdm : Dn ∣ E - 1 := Nat.dvd_of_mod_eq_zero h1
    rw [hWcd]; exact (Nat.div_mul_cancel hdm).symm
  have hkey : wc * (E - C * P2) = E - 1 := by
    have e2 : C * P2 * wc = E * (wc - 1) + 1 := h2
    have hEge : C * P2 ≤ E := by omega
    have e3 : E * wc = C * P2 * wc + (E - C * P2) * wc := by
      calc E * wc = (C * P2 + (E - C * P2)) * wc := by rw [Nat.add_sub_cancel' hEge]
        _ = C * P2 * wc + (E - C * P2) * wc := by ring
    nlinarith
  have hid : (2 * D * Q - C * P) * (E - 1) - 2 * D * Q * Dn
      = 4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1) := by
    have hE : E = 2 * D * Q * (x - 1) := by rw [hEd, hQ2d]
    subst_vars
    ring_nf
    omega
  refine ⟨wc, ?_, ?_⟩
  · have hDne : Dn = (2 * D * Q - C * P) * x - 2 * D * Q := by
      subst_vars; ring_nf; omega
    rw [← hDne, ← hE1]; ring
  · have h1 : (2 * D * Q - C * P) * (E - 1) = 4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1) + 2 * D * Q * Dn := by
      omega
    use (2 * D * Q - C * P) * wc - 2 * D * Q
    have hkw : (2 * D * Q - C * P) * wc ≥ 2 * D * Q := by
      by_contra hc
      push Not at hc
      have : (2 * D * Q - C * P) * wc - 2 * D * Q = 0 := by omega
      nlinarith
    nlinarith

-- (d) ---------------------------------------------------------------------------
def demoFac (_n : ℕ) : List ℕ := [2, 3, 5]

theorem demo_decide_pattern (n : ℕ)
    (h : decide ((demoFac n).prod = n ∧ ∀ p ∈ demoFac n, Nat.Prime p) = true) :
    (demoFac n).prod = n ∧ ∀ p ∈ demoFac n, Nat.Prime p :=
  decide_eq_true_iff.mp h

#check @bandC_exists_submultiset_prod_of_dvd_prod_prime
#check @bandC_leafFound'_dvd_N0
#check @bandEnumSub_mem_of_subset
