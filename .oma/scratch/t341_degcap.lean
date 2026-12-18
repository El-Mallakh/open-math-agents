import Mathlib

-- t341 scratch: kernelize "d_a(rho) <= 36" (t336 follow-up (1), pure counting).
-- S = family of 3-subsets of U all containing `a`; each pair {a,x} lies in at
-- most 2 members of S (split-fiber bound, t333 kernel / Fiber827.pair_radius_fiber
-- at the geometric level). Each T in S consumes TWO pair-slots {a,x}, x in T-a,
-- so 2*|S| = sum_x m_{{a,x}} <= 2*(|U|-1) = 72  ==>  |S| <= 36 for |U| = 37.
-- Geometry-free; the radius structure only enters through hbnd at splice time.
--
-- NOTATION LESSON (t341): pinned Mathlib v4.33.1 parses `sum x in s, f x` as a
-- parse ERROR ("unexpected token 'in'"); only the `sum x ∈ s, f x` form works
-- (checked via #check probe t341_notation_test.lean). Also: `simp only` with
-- `Finset.sum_comm` loops (maxRecDepth) - use it as an explicit `exact`/`calc`
-- step instead.

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem pair_slot_double_count (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T) :
    2 * S.card = ∑ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card := by
  -- per-x rewrite of the filter predicate: {a,x} ⊆ T <-> x ∈ T.erase a
  have h1 : ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card
        = ∑ T ∈ S, (if x ∈ T.erase a then 1 else 0) := by
    intro x hx
    have hne : x ≠ a := (Finset.mem_erase.mp hx).1
    have hfeq : S.filter (fun T => ({a, x} : Finset α) ⊆ T)
        = S.filter (fun T => x ∈ T.erase a) := by
      apply Finset.filter_congr
      intro T hT
      constructor
      · intro h
        have hxT : x ∈ T := h (by simp)
        exact Finset.mem_erase.mpr ⟨hne, hxT⟩
      · intro hmem
        have hxT : x ∈ T := (Finset.mem_erase.mp hmem).2
        intro b hb
        have hb' : b = a ∨ b = x := by simpa using hb
        cases hb' with
        | inl h => rw [h]; exact haS T hT
        | inr h => rw [h]; exact hxT
    rw [hfeq]
    have hb := (Finset.sum_boole (R := ℕ) (fun T => x ∈ T.erase a) S).symm
    rwa [Nat.cast_id] at hb
  have hin : ∀ T ∈ S, ∑ x ∈ U.erase a,
      (if x ∈ T.erase a then 1 else 0) = 2 := by
    intro T hT
    have hfe : (U.erase a).filter (fun x => x ∈ T.erase a) = T.erase a := by
      apply Finset.ext; intro y
      constructor
      · intro hy
        have hy1 : y ∈ U.erase a := (Finset.mem_filter.mp hy).1
        have hy2 : y ∈ T.erase a := (Finset.mem_filter.mp hy).2
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hy1).1, (Finset.mem_erase.mp hy2).2⟩
      · intro hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
            hS T hT (Finset.mem_erase.mp hy).2⟩, hy⟩
    have hb := (Finset.sum_boole (R := ℕ) (fun x => x ∈ T.erase a) (U.erase a)).symm
    rw [Nat.cast_id] at hb
    rw [← hb, hfe, Finset.card_erase_of_mem (haS T hT), hS3 T hT]
  calc 2 * S.card
      = S.card * 2 := Nat.mul_comm _ _
    _ = ∑ T ∈ S, 2 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ T ∈ S, ∑ x ∈ U.erase a, (if x ∈ T.erase a then 1 else 0) := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          rw [hin T hT]
    _ = ∑ x ∈ U.erase a, ∑ T ∈ S, (if x ∈ T.erase a then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ U.erase a,
          (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [h1 x hx]

theorem deg_cap_36 (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hU : U.card = 37) (ha : a ∈ U)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T)
    (hbnd : ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card ≤ 2) :
    S.card ≤ 36 := by
  have h5 : 2 * S.card ≤ 2 * 36 := by
    calc 2 * S.card
        = ∑ x ∈ U.erase a,
            (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card :=
          pair_slot_double_count S U a hS hS3 haS
      _ ≤ ∑ _x ∈ U.erase a, 2 :=
          Finset.sum_le_sum (fun x hx => hbnd x hx)
      _ = (U.erase a).card * 2 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ = 36 * 2 := by rw [Finset.card_erase_of_mem ha, hU]
  exact Nat.le_of_mul_le_mul_left h5 (by norm_num)

-- census instance (the t336 (a) answer, kernel form)
theorem deg_cap_37_instance (S : Finset (Finset ℕ)) (a : ℕ)
    (ha : a ∈ Finset.range 37)
    (hS : ∀ T ∈ S, T ⊆ Finset.range 37)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T)
    (hbnd : ∀ x ∈ (Finset.range 37).erase a,
      (S.filter (fun T => ({a, x} : Finset ℕ) ⊆ T)).card ≤ 2) :
    S.card ≤ 36 :=
  deg_cap_36 S (Finset.range 37) a (by simp) ha hS hS3 haS hbnd

