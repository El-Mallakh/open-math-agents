import Mathlib

-- t343 scratch: TIGHT-CENSUS => PAIR-LEVEL DESIGN RIGIDITY (pure counting,
-- geometry-free). The census (37 points, per-point fiber d_a = 36, geometric
-- per-pair cap <= 2) has ZERO slack: 2*d_a = 72 = sum of 36 pair-multiplicities
-- each <= 2 forces EVERY pair {a,x} into exactly 2 members. Consequences:
-- (1) pair_forced_two: per-point lambda=2 forcing;
-- (2) design_lambda_two: every 2-subset of the universe lies in exactly 2
--     members => the block system is exactly a 2-(37,3,2) design structure;
-- (3) blocks_meet_in_pair: two distinct members through a pair meet in exactly
--     that pair (linearity);
-- (4) card_eq_444: design consistency - d_a = 36 for all 37 points forces
--     |S| = 444 exactly (sum_a d_a = 3|S| incidence swap).
-- NOTATION LESSONS (banked t341): only `sum x ∈ s` binder syntax; sum_boole
-- needs (R := ℕ) + Nat.cast_id; sum_comm as explicit calc step; filter chains
-- on one line.

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

-- toolkit (verbatim copy of OMA.Fiber827.pair_slot_double_count, t341)
theorem pair_slot_double_count (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T) :
    2 * S.card = ∑ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card := by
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

/-- **(1) Tightness forcing.** If every member of S contains `a`, S is a family
of 3-subsets of the 37-set U with d_a = 36 and every pair {a,x} has multiplicity
at most 2, then EVERY pair {a,x} has multiplicity exactly 2 (the slot sum is
72 = 36 terms each <= 2; any deficit drops the sum below 72). -/
theorem pair_forced_two (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hU : U.card = 37) (ha : a ∈ U)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T)
    (hdeg : S.card = 36)
    (hbnd : ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card ≤ 2) :
    ∀ x ∈ U.erase a, (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card = 2 := by
  have h1 := pair_slot_double_count S U a hS hS3 haS
  have hsum : ∑ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card = 72 := by
    rw [hdeg] at h1
    omega
  have h72 : ∑ _y ∈ U.erase a, 2 = 72 := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      Finset.card_erase_of_mem ha, hU]
    norm_num
  intro x hx
  have hle := hbnd x hx
  rcases Nat.lt_or_ge (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card 2 with h | h
  · exfalso
    have hlt : ∑ y ∈ U.erase a,
        (S.filter (fun T => ({a, y} : Finset α) ⊆ T)).card
        < ∑ _y ∈ U.erase a, 2 :=
      Finset.sum_lt_sum (fun y hy => hbnd y hy) ⟨x, hx, h⟩
    omega
  · omega

/-- **(2) Global design rigidity.** Under the tight census hypotheses, EVERY
2-subset p of U lies in exactly 2 members of S: the block system is exactly a
2-(37,3,2) design (lambda = 2 per pair, forced, with zero geometric slack). -/
theorem design_lambda_two (S : Finset (Finset α)) (U : Finset α)
    (hU : U.card = 37)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ U, (S.filter (fun T => a ∈ T)).card = 36)
    (hbnd : ∀ a ∈ U, ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card ≤ 2) :
    ∀ p ∈ U.powersetCard 2, (S.filter (fun T => (p : Finset α) ⊆ T)).card = 2 := by
  intro p hp
  have hpU : p ⊆ U := (Finset.mem_powersetCard.mp hp).1
  have hpc : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  obtain ⟨a, x, hax, rfl⟩ := Finset.card_eq_two.mp hpc
  have haU : a ∈ U := hpU (Finset.mem_insert_self a {x})
  have hxU : x ∈ U := hpU (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
  have hne : x ∈ U.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, hxU⟩
  have hfe_gen : ∀ z : α,
      (S.filter (fun T => a ∈ T)).filter (fun T => ({a, z} : Finset α) ⊆ T)
        = S.filter (fun T => ({a, z} : Finset α) ⊆ T) := by
    intro z
    rw [Finset.filter_filter]
    apply Finset.filter_congr; intro T _
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h (Finset.mem_insert_self a {z}), h⟩
  have key := pair_forced_two (S.filter (fun T => a ∈ T)) U a hU haU
    (fun T hT => hS T (Finset.mem_filter.mp hT).1)
    (fun T hT => hS3 T (Finset.mem_filter.mp hT).1)
    (fun T hT => (Finset.mem_filter.mp hT).2)
    (hdeg a haU)
    (fun y hy => by rw [hfe_gen y]; exact hbnd a haU y hy)
  rw [← hfe_gen x]
  exact key x hne

/-- **(3) Linearity.** Two distinct members of S that both contain the pair
{a,x} (a ≠ x) meet in EXACTLY {a,x}: a shared third point would force equality
of the two 3-sets. -/
theorem blocks_meet_in_pair (S : Finset (Finset α)) (a x : α) (hax : a ≠ x)
    (T₁ T₂ : Finset α)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hT1 : T₁ ∈ S) (hT2 : T₂ ∈ S)
    (hax1 : ({a, x} : Finset α) ⊆ T₁) (hax2 : ({a, x} : Finset α) ⊆ T₂)
    (hne : T₁ ≠ T₂) : T₁ ∩ T₂ = {a, x} := by
  apply Finset.Subset.antisymm
  · intro y hy
    have hy1 : y ∈ T₁ := (Finset.mem_inter.mp hy).1
    have hy2 : y ∈ T₂ := (Finset.mem_inter.mp hy).2
    by_cases ha : y = a
    · rw [ha]; exact Finset.mem_insert_self a {x}
    · by_cases hx : y = x
      · rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      · exfalso
        have hsub1 : ({a, x, y} : Finset α) ⊆ T₁ := by
          intro b hb
          have hb' : b = a ∨ b = x ∨ b = y := by simpa using hb
          rcases hb' with hba | hbx | hby
          · rw [hba]; exact hax1 (Finset.mem_insert_self a {x})
          · rw [hbx]; exact hax1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
          · rw [hby]; exact hy1
        have hsub2 : ({a, x, y} : Finset α) ⊆ T₂ := by
          intro b hb
          have hb' : b = a ∨ b = x ∨ b = y := by simpa using hb
          rcases hb' with hba | hbx | hby
          · rw [hba]; exact hax2 (Finset.mem_insert_self a {x})
          · rw [hbx]; exact hax2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
          · rw [hby]; exact hy2
        have hcard : ({a, x, y} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · intro hmem
            have : x = y := by simpa using hmem
            exact hx this.symm
          · intro hmem
            have : a = x ∨ a = y := by simpa using hmem
            rcases this with h | h
            · exact hax h
            · exact ha h.symm
        have h1 : ({a, x, y} : Finset α) = T₁ :=
          Finset.eq_of_subset_of_card_le hsub1 (by rw [hS3 T₁ hT1, hcard])
        have h2 : ({a, x, y} : Finset α) = T₂ :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [hS3 T₂ hT2, hcard])
        exact hne (h1.symm.trans h2)
  · intro y hy
    exact Finset.mem_inter.mpr ⟨hax1 hy, hax2 hy⟩

/-- **(4a) Generic incidence swap** (the t339 identity, universe-generic):
sum_a #{T in S : a in T} = 3 * |S| for any family of 3-subsets of U. -/
theorem sum_card_fibers_eq_three_mul (S : Finset (Finset α)) (U : Finset α)
    (hS : ∀ T ∈ S, T ⊆ U) (hS3 : ∀ T ∈ S, T.card = 3) :
    ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card = 3 * S.card := by
  calc ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card
      = ∑ a ∈ U, ∑ T ∈ S, (if a ∈ T then 1 else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact (Finset.sum_boole (R := ℕ) (fun T => a ∈ T) S).symm
    _ = ∑ T ∈ S, ∑ a ∈ U, (if a ∈ T then 1 else 0) := Finset.sum_comm
    _ = ∑ T ∈ S, T.card := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hb := (Finset.sum_boole (R := ℕ) (fun a => a ∈ T) U).symm
        rw [Nat.cast_id] at hb
        rw [← hb]
        have hfe : U.filter (fun a => a ∈ T) = T := by
          apply Finset.ext; intro z
          constructor
          · intro h; exact (Finset.mem_filter.mp h).2
          · intro h; exact Finset.mem_filter.mpr ⟨hS T hT h, h⟩
        rw [hfe]
    _ = ∑ _T ∈ S, 3 := by
        refine Finset.sum_congr rfl (fun T hT => hS3 T hT)
    _ = 3 * S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- **(4b) Design consistency pin.** d_a = 36 at every one of the 37 points
forces |S| = 444 exactly (3*444 = 1332 = 37*36; the 2-(37,3,2) block count). -/
theorem card_eq_444 (S : Finset (Finset α)) (U : Finset α)
    (hU : U.card = 37)
    (hS : ∀ T ∈ S, T ⊆ U) (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ U, (S.filter (fun T => a ∈ T)).card = 36) :
    S.card = 444 := by
  have h1 : ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card = 3 * S.card :=
    sum_card_fibers_eq_three_mul S U hS hS3
  have h2 : ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card = 37 * 36 := by
    rw [Finset.sum_congr rfl (fun a ha => hdeg a ha)]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hU]
  omega

/-- census arithmetic pin: 37*36 = 3*444 and 2*C(37,2) = 1332. -/
lemma design_arith_pin : 37 * 36 = 3 * 444 ∧ 2 * Nat.choose 37 2 = 1332 := by
  constructor
  · norm_num
  · norm_num [Nat.choose]

/-- census instance of design_lambda_two on the standard 37-point universe. -/
theorem design_lambda_two_37 (S : Finset (Finset ℕ))
    (hS : ∀ T ∈ S, T ⊆ Finset.range 37)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ Finset.range 37, (S.filter (fun T => a ∈ T)).card = 36)
    (hbnd : ∀ a ∈ Finset.range 37, ∀ x ∈ (Finset.range 37).erase a,
      (S.filter (fun T => ({a, x} : Finset ℕ) ⊆ T)).card ≤ 2) :
    ∀ p ∈ (Finset.range 37).powersetCard 2,
      (S.filter (fun T => (p : Finset ℕ) ⊆ T)).card = 2 :=
  design_lambda_two S (Finset.range 37) (by simp) hS hS3 hdeg hbnd

/-- census instance of card_eq_444. -/
theorem card_eq_444_37 (S : Finset (Finset ℕ))
    (hS : ∀ T ∈ S, T ⊆ Finset.range 37)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ Finset.range 37, (S.filter (fun T => a ∈ T)).card = 36) :
    S.card = 444 :=
  card_eq_444 S (Finset.range 37) (by simp) hS hS3 hdeg
