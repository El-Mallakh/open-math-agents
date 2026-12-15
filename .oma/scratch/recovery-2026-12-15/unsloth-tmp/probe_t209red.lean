import Mathlib

universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem probe_red
    (hres : ∀ q : ↥(minimalPrimes R), Finite (R ⧸ (q : Ideal R)))
    (F : R →+* (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)))
    (hker : RingHom.ker F = nilradical R) :
    Finite (R ⧸ nilradical R) := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hfinIdx : Finite ↥(minimalPrimes R) := Fintype.finite hfinS.fintype
  have hfinQ : Finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
    @Pi.finite ↥(minimalPrimes R) (fun q => R ⧸ (q : Ideal R)) hfinIdx hres
  rw [← hker]
  exact @Finite.of_injective (R ⧸ RingHom.ker F) ↥(F.range)
    (@Subtype.finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) hfinQ
      (fun x => x ∈ F.range))
    (RingHom.quotientKerEquivRange F).toEquiv
    ((RingHom.quotientKerEquivRange F).toEquiv.injective)

noncomputable def F2 : R →+* (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
  RingHom.pi fun q => Ideal.Quotient.mk (q : Ideal R)

theorem probe_red2
    (hres : ∀ q : ↥(minimalPrimes R), Finite (R ⧸ (q : Ideal R)))
    (hker : RingHom.ker F2 = nilradical R) :
    Finite (R ⧸ nilradical R) := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hfinIdx : Finite ↥(minimalPrimes R) := Fintype.finite hfinS.fintype
  have hfinQ : Finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
    @Pi.finite ↥(minimalPrimes R) (fun q => R ⧸ (q : Ideal R)) hfinIdx hres
  rw [← hker]
  exact @Finite.of_injective (R ⧸ RingHom.ker F2) ↥(F2.range)
    (@Subtype.finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) hfinQ
      (fun x => x ∈ F2.range))
    (RingHom.quotientKerEquivRange F2).toEquiv
    ((RingHom.quotientKerEquivRange F2).toEquiv.injective)
