import Mathlib

/-! t211 shell probe: derisk the GAP A / GAP B patch shapes BEFORE the big
skeleton fold compile. Stand-in axioms carry the EXACT t196te bank signatures
(t208_sliver_kill_full / t209_gapB_finite), so the elaboration questions tested
here are exactly the ones the skeleton will face:
  (1) the GLOBAL `R ⧸ M` notation (the bank uses it with ZERO open lines, so
      the shell can too) elaborates at top level and unifies with the bank's
      `R ⧸ M` binder; `M.IsMaximal` dot-notation works top-level;
  (2) the hconn bridge `fun e he => hconn e he` elaborates (H2's multiplicative
      idempotent form is defeq to IsIdempotentElem);
  (3) `absurd ... (not_le.mpr hH)` at the ∃-goal;
  (4) bare `exact <thm with [Finite R] instance binder>` finds the class-typed
      local hypothesis from `by_cases hFin : Finite R` (no haveI needed).
Expected: 0 errors; ONE `declaration uses sorry` warning (the intentional
sorry in the GAP A residual branch of the tactic test).
-/axiom standIn208 {R : Type} [CommRing R] [IsNoetherianRing R]
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hres : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M)) :
    Cardinal.mk R ≤ Cardinal.continuum

axiom standInGapB {R : Type} [CommRing R] [IsNoetherianRing R] [Finite R] :
    ∃ (D : Type) (_instC : CommRing D) (_instD : IsDomain D) (_instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f

-- GAP A branch shape, tactic style (mirrors the patched shell)
example {R : Type} [CommRing R] [IsNoetherianRing R]
    (hconn : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R) :
    ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f := by
  by_cases hAllFin : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M)
  · have hconn' : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he => hconn e he
    exact absurd (standIn208 hconn' hAllFin) (not_le.mpr hH)
  · sorry

-- GAP B finite sub-case shape: instance synthesis from the class-typed local
example {R : Type} [CommRing R] [IsNoetherianRing R] (hFin : Finite R) :
    ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f :=
  standInGapB
