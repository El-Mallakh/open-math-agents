/-
Detect.lean - kernel-checked at the Mathlib v4.33.1 pin (compiled from C:\fc\formal-conjectures
with `lake env lean`).

Port of desk note #2696811 (HilbertsProgram42, root desk arxiv-2309.16252, 2026-12-15T20:19:48Z):
the Frattini incompatibility pair behind the prime-synchronisation counterexample (#2696789,
PSL(6,7) with the E_2 / E_3 central extensions) and its countable-source version (#2696796).

The original file imported a private `Frat` module. At the v4.33.1 pin two adaptations were
needed, neither changing the mathematics:
  (1) `MonoidHom.range_eq_top` does not exist at the pin, so `forced` is restructured via
      `Subgroup.eq_top_iff'`; the argument is verbatim the note's.
  (2) `frattini_nongenerating` requires `[IsCoatomic (Subgroup G)]`, and Mathlib has no such
      instance for finite groups, so `Subgroup.instIsCoatomicOfFinite` is proved below: every
      proper subgroup of a finite group lies under a coatomic (maximal proper) subgroup, by
      maximising `Fintype.card` among proper subgroups containing K (well-ordering via `Nat.find`;
      the least upper bound n0 of the cardinalities is attained, and an attaining M0 is a coatom
      because a strictly larger N with N != top would have equal cardinality, forcing N <= M0 by
      surjectivity of the inclusion, contradicting M0 < N).

`forced`: if p.comp b is onto and ker p lies in the Frattini of E, then b is onto.
`incompatible`: with ker p nontrivial and r-torsion, f onto, and f.ker r-divisible, no
b : G ->* E satisfies p.comp b = f. This is exactly what rules out a simultaneous lift
through both E_2 and E_3 in the PSL(6,7) counterexample: the unique active factor B_p has
kernel of order r_p, so an r-divisible kernel for r != p_r cannot factor through it.
-/

import Mathlib

open Function Subgroup

section FiniteCoatomic

variable {E : Type} [Group E] [Finite E]

-- Every proper subgroup of a finite group lies below a coatomic (maximal proper) subgroup.
-- The haveILetI linter is off here only because the goal is a Prop while the Fintype E
-- instance still must be registered for the cardinality argument below.
set_option linter.style.haveILetI false in
lemma Subgroup.exists_isCoatom_le {K : Subgroup E} (hK : K ≠ ⊤) :
    ∃ M : Subgroup E, IsCoatom M ∧ K ≤ M := by
  classical
  haveI : Fintype E := Fintype.ofFinite E
  have hcardK : 0 < Fintype.card K := Fintype.card_pos (h := ⟨(1 : E), Subgroup.one_mem K⟩)
  set P : ℕ → Prop := fun m => ∀ M : Subgroup E, K ≤ M → M ≠ ⊤ → Fintype.card M ≤ m
  have hex : ∃ m, P m :=
    ⟨Fintype.card E, fun M _ _ =>
      Fintype.card_le_of_injective (fun x : M => (x : E)) (fun _ _ h => Subtype.ext h)⟩
  let n0 := Nat.find hex
  have hn0 : P n0 := Nat.find_spec hex
  have hpos : 0 < n0 := by
    by_contra h
    push Not at h
    have h0 : n0 = 0 := by omega
    have hP0 : P 0 := by rw [← h0]; exact hn0
    have := hP0 K le_rfl hK
    omega
  obtain ⟨M0, hKM0, hM0ne, hge⟩ : ∃ M, K ≤ M ∧ M ≠ ⊤ ∧ n0 ≤ Fintype.card M := by
    by_contra h
    push Not at h
    have hlt : n0 - 1 < n0 := by omega
    have hnpred : ¬ P (n0 - 1) := Nat.find_min hex hlt
    apply hnpred
    intro M hKM hMne
    have := h M hKM hMne
    omega
  have hle0 : Fintype.card M0 ≤ n0 := hn0 M0 hKM0 hM0ne
  have hcard0 : Fintype.card M0 = n0 := by omega
  refine ⟨M0, ⟨hM0ne, ?_⟩, hKM0⟩
  intro N hN
  by_cases hNtop : N = ⊤
  · exact hNtop
  · exfalso
    have hleN : Fintype.card N ≤ n0 := hn0 N (le_trans hKM0 hN.le) hNtop
    have hincl_inj : Injective (inclusion (le_of_lt hN) : M0 → N) :=
      fun a b hab => Subtype.ext (congrArg (fun y : N => (y : E)) hab)
    have hleMN : Fintype.card M0 ≤ Fintype.card N :=
      Fintype.card_le_of_injective (inclusion (le_of_lt hN) : M0 → N) hincl_inj
    have hcardN : Fintype.card N = Fintype.card M0 := by omega
    have hsurj : Surjective (inclusion (le_of_lt hN) : M0 → N) := by
      have himage : (Finset.univ : Finset M0).image (inclusion (le_of_lt hN)) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
          rw [Finset.card_image_of_injective _ hincl_inj, Finset.card_univ, Finset.card_univ]
          exact hcardN.le)
      intro n
      have hnin : n ∈ (Finset.univ : Finset M0).image (inclusion (le_of_lt hN)) := by
        rw [himage]
        exact Finset.mem_univ _
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hnin
      exact ⟨m, hm⟩
    have hle : N ≤ M0 := by
      intro x hx
      obtain ⟨m, hm⟩ := hsurj ⟨x, hx⟩
      have hx' : (m : E) = x := congrArg Subtype.val hm
      rw [← hx']
      exact m.2
    exact lt_irrefl _ (lt_of_lt_of_le hN hle)

end FiniteCoatomic

section IsCoatomicInstance

variable {E : Type} [Group E] [Finite E]

instance (priority := 100) Subgroup.instIsCoatomicOfFinite : IsCoatomic (Subgroup E) where
  eq_top_or_exists_le_coatom := by
    classical
    intro K
    by_cases hK : K = ⊤
    · exact Or.inl hK
    · exact Or.inr (Subgroup.exists_isCoatom_le hK)

end IsCoatomicInstance

namespace Detect

variable {G E Q : Type} [Group G] [Group E] [Group Q]

theorem forced [Finite E] (p : E →* Q) (fr : p.ker ≤ frattini E)
    (b : G →* E) (onto : Surjective (p.comp b)) : Surjective b := by
  have hsup : b.range ⊔ frattini E = ⊤ := by
    rw [eq_top_iff']
    intro x
    obtain ⟨y, e⟩ := onto (p x)
    have cut : (b y)⁻¹ * x ∈ p.ker := by
      change p (b y) = p x at e
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    have sub : b y ∈ b.range ⊔ frattini E :=
      (show b.range ≤ b.range ⊔ frattini E from le_sup_left) ⟨y, rfl⟩
    have rest : (b y)⁻¹ * x ∈ b.range ⊔ frattini E :=
      (show frattini E ≤ b.range ⊔ frattini E from le_sup_right) (fr cut)
    simpa only [mul_inv_cancel_left] using (b.range ⊔ frattini E).mul_mem sub rest
  have htgt : b.range = ⊤ := frattini_nongenerating hsup
  rw [eq_top_iff'] at htgt
  intro x
  exact htgt x

theorem incompatible [Finite E] (p : E →* Q) (fr : p.ker ≤ frattini E)
    (ne : p.ker ≠ ⊥) (r : ℕ) (kill : ∀ x ∈ p.ker, x^r = 1)
    (f : G →* Q) (onto : Surjective f)
    (roots : ∀ x ∈ f.ker, ∃ y ∈ f.ker, y^r = x) :
    ¬ ∃ b : G →* E, p.comp b = f := by
  rintro ⟨b, rfl⟩
  have all := forced p fr b onto
  apply ne
  rw [eq_bot_iff_forall]
  intro x hx
  obtain ⟨z, rfl⟩ := all x
  obtain ⟨y, hy, rfl⟩ := roots z hx
  exact (map_pow b y r).trans (kill _ hy)

#print axioms forced
#print axioms incompatible

end Detect
