import Mathlib

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

noncomputable def F2 : R →+* (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
  RingHom.pi fun q => Ideal.Quotient.mk (q : Ideal R)

-- probe_red3: pin the section def's implicit ring argument at EVERY occurrence
-- via ONE ascribed local (set Fp := (F2 : T)); then every Fp-mention is pinned
-- by unification with T instead of by delta-unfolding F2 = RingHom.pi ...
theorem probe_red3
    (hres : ∀ q : ↥(minimalPrimes R), Finite (R ⧸ (q : Ideal R)))
    (hker : RingHom.ker F2 = nilradical R) :
    Finite (R ⧸ nilradical R) := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hfinIdx : Finite ↥(minimalPrimes R) := Fintype.finite hfinS.fintype
  have hfinQ : Finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
    @Pi.finite ↥(minimalPrimes R) (fun q => R ⧸ (q : Ideal R)) hfinIdx hres
  set Fp := (F2 : R →+* (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)))
  have hkerFp : RingHom.ker Fp = nilradical R := hker
  have heq : (R ⧸ RingHom.ker Fp) ≃ ↥(Fp.range) :=
    (RingHom.quotientKerEquivRange Fp).toEquiv
  rw [← hkerFp]
  exact @Finite.of_injective (R ⧸ RingHom.ker Fp) ↥(Fp.range)
    (@Subtype.finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) hfinQ
      (fun x => x ∈ Fp.range))
    heq heq.injective
