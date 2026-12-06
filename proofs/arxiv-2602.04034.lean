import OMAStatements.S_arxiv_2602_04034
import Mathlib

-- Problem: Clonoids over vector spaces
-- Upstream: formal-conjectures statements/arxiv-2602.04034.lean:0 (declaration OMA.S_arxiv_2602_04034.main)
-- Credit: @El-Mallakh (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Formalizes Corollary 35 of Fioravanti--Kompatscher--Rossi, "Clonoids over vector
-- spaces" (arxiv 2602.04034): a uniform generation formula with fixed coefficients
-- and fixed minor-composition substitutions, valid for all functions into the
-- regular module R, is valid verbatim for all functions into every R-module B.
-- Proof: testing the R-case against indicator functions forces the coefficient
-- identity  sum_i [g i x = p] * c i = delta_{x p},  which is independent of B;
-- the B-case then follows by regrouping the finite sum (bilinearity of smul).

open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k H n
  classical
  -- The hypothesis at arity n: fixed coefficients c and substitutions g work for every R-valued f.
  obtain ⟨t, c, g, hg, hR⟩ := H n
  refine ⟨t, c, g, hg, ?_⟩
  intro f x
  -- Coefficient identity forced by the regular-module case (test with indicator functions):
  have key : ∀ p : Fin n → A, ∑ i, (if g i x = p then c i else 0) = if x = p then 1 else 0 := by
    intro p
    have h := hR (fun q => if q = p then (1 : R) else 0) x
    have hsum : ∑ i, c i • (if g i x = p then (1 : R) else 0) = ∑ i, (if g i x = p then c i else 0) := by
      refine sum_congr rfl (fun i _ => ?_)
      by_cases hg' : g i x = p
      · simp [hg', smul_eq_mul]
      · simp [hg', smul_eq_mul]
    rw [hsum] at h
    exact h
  calc ∑ i, c i • f (g i x)
      = ∑ i, ∑ p, (if g i x = p then c i • f p else 0) := by
        simp [sum_ite_eq, Finset.mem_univ]
    _ = ∑ p, ∑ i, (if g i x = p then c i • f p else 0) := sum_comm
    _ = ∑ p, (∑ i, if g i x = p then c i else 0) • f p := by
        refine sum_congr rfl (fun p _ => ?_)
        have hsmul : ∀ i, (if g i x = p then c i • f p else 0) = (if g i x = p then c i else 0) • f p := by
          intro i
          by_cases h : g i x = p
          · simp [h]
          · simp [h, zero_smul]
        rw [sum_congr rfl (fun i _ => hsmul i)]
        simp [sum_smul]
    _ = ∑ p, (if x = p then (1 : R) else 0) • f p := by simp [key]
    _ = f x := by
        have hsmul : ∀ p, (if x = p then (1 : R) else 0) • f p = (if x = p then f p else 0) := by
          intro p
          by_cases h : x = p
          · simp [h, one_smul]
          · simp [h, zero_smul]
        rw [sum_congr rfl (fun p _ => hsmul p)]
        simp [sum_ite_eq, Finset.mem_univ]
