import Mathlib

/-!
# probe_t212 - DERISK PROBE for the t212 bank section (M-lane research turn).

Purpose: settle every elaboration question for the FIVE new t212 theorems BEFORE
touching the bank file (t211 probe-first lesson). Axiom stand-ins carry the EXACT
signatures of the bank theorems consumed (t206_red_le_compPi, t207_component_le,
t208_mk_le_red_opow); everything else is the real body.

New content this turn (research: the naive "(∗)" - ANY Noetherian ring with ONE
finite maximal residue has |R| <= c - is FALSE: F x G, M1 = 0 x G maximal but
M1 not <= jacobson, cap M1^n = M1 != 0; Krull/IsHausdorff.of_le_jacobson need
I <= jacobson). The CONNECTED version is TRUE and is a strict strengthening of
t208_sliver_kill_full, because t207_component_le only ever consumed ONE finite
residue (its chain t199_quotient_le M q hconn never needs M above q):

  t212_compPi_le_one            - block 2 with ONE finite maximal residue
  t212_red_le_continuum_one     - |R/nil| <= c under ONE finite maximal residue
  t212_formA_one                - Form A strengthened: connected Noetherian +
                                  SOME finite maximal residue => |R| <= c
  t212_huge_no_finite_residue   - contrapositive: huge connected => NO finite
                                  maximal residue (all residue rings infinite)
  t212_finite_proper_quotient_has_finite_max_residue - pure ring theory: a
                                  finite proper quotient carries a maximal ideal
                                  with finite residue (S = R/I finite nontrivial
                                  => maximal M' of S => M = comap (mk I) M'
                                  maximal via comap_isMaximal_of_surjective;
                                  R/M =+* S/M' finite via quotientKerEquiv of
                                  the composite surjection + Finite.of_injective)
  t212_huge_no_finite_quotient  - huge connected Noetherian R has NO finite
                                  proper quotient at all (T-A kill mechanism is
                                  provably unavailable in the connected world)

Shell shapes probed: the skeleton GAP A branch by_cases on `Exists` (vs t211's
`Forall`), the hconn multiplicative->IsIdempotentElem bridge, absurd/not_le.mpr,
and the residual-branch shape (¬Exists => all residues non-finite, trivial).
-/ 

universe u

namespace ProbeT212

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

-- AXOM STAND-INS: exact signatures of the consumed bank theorems
axiom t206_red_le_compPi :
    Cardinal.mk (R ⧸ nilradical R)
      ≤ Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R))
axiom t207_component_le (q : ↥(minimalPrimes R))
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk (R ⧸ (q : Ideal R)) ≤ Cardinal.continuum
axiom t208_mk_le_red_opow :
    Cardinal.mk R ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0

/-- BLOCK 2, WEAKENED: one finite maximal residue suffices (t207_compPi_le copy
with the per-factor line using the single witness M instead of hres). -/
theorem t212_compPi_le_one
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) ≤ Cardinal.continuum := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hmk : Cardinal.mk ↥(minimalPrimes R) ≤ Cardinal.aleph0 := by
    haveI : Fintype ↥(minimalPrimes R) := hfinS.fintype
    exact Cardinal.mk_le_aleph0
  calc Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R))
      = Cardinal.prod fun q : ↥(minimalPrimes R) => Cardinal.mk (R ⧸ (q : Ideal R)) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ↥(minimalPrimes R) => Cardinal.continuum :=
        Cardinal.prod_le_prod _ _ (fun q => t207_component_le q hconn M hM hMfin)
    _ = Cardinal.continuum ^ Cardinal.mk ↥(minimalPrimes R) := Cardinal.prod_const' _ _
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero hmk
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

theorem t212_red_le_continuum_one
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk (R ⧸ nilradical R) ≤ Cardinal.continuum :=
  t206_red_le_compPi.trans (t212_compPi_le_one hconn M hM hMfin)

/-- FORM A, STRENGTHENED: connected Noetherian + SOME finite maximal residue
=> |R| <= c. Strictly stronger hypothesis than t208_sliver_kill_full (all).
Assembly identical: nil layer + block 2 + c^aleph0 = c. -/
theorem t212_formA_one
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk R ≤ Cardinal.continuum :=
  calc Cardinal.mk R
      ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 := t208_mk_le_red_opow
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right (t212_red_le_continuum_one hconn M hM hMfin)
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-- CONTRAPOSITIVE: a huge connected Noetherian ring has NO finite maximal
residue - every residue ring R ⧸ M is infinite. -/
theorem t212_huge_no_finite_residue
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R) :
    ∀ (M : Ideal R), M.IsMaximal → ¬ Finite (R ⧸ M) :=
  fun M hM hfin => absurd (t212_formA_one hconn M hM hfin) (not_le.mpr hH)

/-- PURE RING THEORY: a finite proper quotient S = R ⧸ I (I != top, so S is
finite and nontrivial) carries a maximal ideal M' of S; its pullback M to R is
maximal (comap_isMaximal_of_surjective) and R ⧸ M =+* S ⧸ M' is finite
(quotientKerEquivOfSurjective on the composite surjection + Finite.of_injective;
the finiteness of S ⧸ M' is the global Quotient.finite instance). -/
theorem t212_finite_proper_quotient_has_finite_max_residue
    (I : Ideal R) (hI : I ≠ ⊤) (hfin : Finite (R ⧸ I)) :
    ∃ (M : Ideal R), M.IsMaximal ∧ Finite (R ⧸ M) := by
  have hnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  haveI := hnt
  haveI := hfin
  obtain ⟨M', hM', _hle⟩ := Ideal.exists_le_maximal (⊥ : Ideal (R ⧸ I)) bot_ne_top
  refine ⟨M'.comap (Ideal.Quotient.mk I), ?_, ?_⟩
  · haveI := hM'
    exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  · have hsurj :
        Function.Surjective ((Ideal.Quotient.mk M').comp (Ideal.Quotient.mk I)) :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker :
        RingHom.ker ((Ideal.Quotient.mk M').comp (Ideal.Quotient.mk I))
          = M'.comap (Ideal.Quotient.mk I) := by
      ext x
      simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem]
    have e : (R ⧸ M'.comap (Ideal.Quotient.mk I)) ≃+* (R ⧸ I) ⧸ M' := by
      rw [← hker]
      exact RingHom.quotientKerEquivOfSurjective hsurj
    haveI : Finite ((R ⧸ I) ⧸ M') :=
      Finite.of_surjective (Ideal.Quotient.mk M') Ideal.Quotient.mk_surjective
    exact Finite.of_injective e e.injective

/-- A huge connected Noetherian ring has NO finite proper quotient at all:
any finite quotient would carry a finite-residue maximal ideal, forcing
|R| <= c (t212_formA_one), contradicting hH. The T-A kill mechanism
(huge + finite quotient => not a domain-image) is provably unavailable here. -/
theorem t212_huge_no_finite_quotient
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R) :
    ∀ (I : Ideal R), I ≠ ⊤ → ¬ Finite (R ⧸ I) := by
  intro I hI hfin
  obtain ⟨M, hM, hMfin⟩ :=
    t212_finite_proper_quotient_has_finite_max_residue I hI hfin
  exact absurd (t212_formA_one hconn M hM hMfin) (not_le.mpr hH)

/-! ### SHELL SHAPES (the skeleton GAP A branch, t212 version) -/

theorem shell_probe_discharged
    (hconn : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R)
    (hExFin : ∃ (M : Ideal R), M.IsMaximal ∧ Finite (R ⧸ M)) : False := by
  obtain ⟨M, hM, hMfin⟩ := hExFin
  have hconn' : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he => hconn e he
  exact absurd (t212_formA_one hconn' M hM hMfin) (not_le.mpr hH)

theorem shell_probe_residual
    (hconn : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R)
    (hExFin : ¬ ∃ (M : Ideal R), M.IsMaximal ∧ Finite (R ⧸ M)) :
    ∀ (M : Ideal R), M.IsMaximal → ¬ Finite (R ⧸ M) :=
  fun M hM hfin => hExFin ⟨M, hM, hfin⟩

end ProbeT212
