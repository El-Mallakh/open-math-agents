import OMAStatements.S_arxiv_2402_15372
import Mathlib

-- Problem: The sandpile model on the complete split graph: $q,t$-Schröder polynomials, sawtooth polyominoes, and a cycle lemma
-- Upstream: formal-conjectures statements/arxiv-2402.15372.lean:0 (declaration OMA.S_arxiv_2402_15372.main)
-- Credit: @El-Mallakh (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Formalizes Proposition 5.7(b) of Derycke--Dukes--Le Borgne, "The sandpile model
-- on the complete split graph" (arxiv 2402.15372): with M = n+d+1, for an antitone
-- height sequence whose spread is at most M, the sum of the Euclidean quotients
-- u i / M vanishes exactly when every height lies in [0, M-1] = [0, n+d].

open OMA.S_arxiv_2402_15372 BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u hu hdiff
  set M : ℤ := (n : ℤ) + d + 1 with hMdef
  have hM : 0 < M := by
    rw [hMdef]
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hd : (0 : ℤ) ≤ d := by exact_mod_cast Nat.zero_le d
    linarith
  have hMne : M ≠ 0 := ne_of_gt hM
  have hbound : (n : ℤ) + d = M - 1 := by
    rw [hMdef]; ring
  have hcw : cliqueWeight n d u = ∑ i : Fin n, u i / M := by
    simp only [cliqueWeight]; rw [← hMdef]
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hfirst : ∀ i : Fin n, first ≤ i := fun i => by
    rw [Fin.le_def]; simp [first]
  have hlast : ∀ i : Fin n, i ≤ last := fun i => by
    rw [Fin.le_def]; simp [last]; omega
  have hmin : ∀ i : Fin n, u last ≤ u i := fun i => hu (hlast i)
  have hmax : ∀ i : Fin n, u i ≤ u first := fun i => hu (hfirst i)
  constructor
  · intro hb
    rw [hcw]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h1 : 0 ≤ u i := (hb i).1
    have h2 : u i < M := by
      have hle := (hb i).2
      rw [hbound] at hle
      linarith
    exact Int.ediv_eq_zero_of_lt_abs h1 (by rwa [abs_of_nonneg (le_of_lt hM)])
  · intro hsum
    rw [hcw] at hsum
    have hlower : ∀ i : Fin n, 0 ≤ u i := by
      intro i
      by_contra hneg
      have hui : u i < 0 := not_le.mp hneg
      have hult : u last ≤ u i := hmin i
      have hultneg : u last < 0 := by linarith
      have hqlast : u last / M ≤ -1 := by
        by_contra! h
        have hq0 : 0 ≤ u last / M := by omega
        have h1 := Int.mul_ediv_add_emod (u last) M
        have h2 := Int.emod_nonneg (u last) hMne
        have h3 : 0 ≤ M * (u last / M) := mul_nonneg hM.le hq0
        linarith
      have hnm : last ∉ (Finset.univ : Finset (Fin n)).erase last := by
        rw [Finset.mem_erase]; simp
      have hsplit : ∑ j ∈ Finset.univ, u j / M = u last / M + ∑ j ∈ (Finset.univ : Finset (Fin n)).erase last, u j / M := by
        have h1 : ∑ j ∈ insert last ((Finset.univ : Finset (Fin n)).erase last), u j / M =
            u last / M + ∑ j ∈ (Finset.univ : Finset (Fin n)).erase last, u j / M :=
          Finset.sum_insert hnm
        have h2 : insert last ((Finset.univ : Finset (Fin n)).erase last) = (Finset.univ : Finset (Fin n)) :=
          Finset.insert_erase (Finset.mem_univ last)
        rw [h2] at h1
        exact h1
      have hsumerase : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase last, u j / M ≥ 1 := by
        rw [hsum] at hsplit
        linarith
      obtain ⟨j, _, hjq⟩ : ∃ j ∈ (Finset.univ : Finset (Fin n)).erase last, 1 ≤ u j / M := by
        by_contra! h
        have : ∑ k ∈ (Finset.univ : Finset (Fin n)).erase last, u k / M ≤ 0 :=
          Finset.sum_nonpos (fun k hk => by have := h k hk; omega)
        linarith
      have huj : M ≤ u j := by
        have h1 := Int.mul_ediv_add_emod (u j) M
        have h2 := Int.emod_nonneg (u j) hMne
        have h3 := mul_le_mul_of_nonneg_left hjq (le_of_lt hM)
        linarith
      have hfj : u j ≤ u first := hmax j
      have hspread := hdiff first last
      have hlastle : u last ≤ -1 := by omega
      linarith
    intro i
    exact ⟨hlower i, by
        by_contra hbig
        have hui : M ≤ u i := by
          have hneg : ¬(u i ≤ M - 1) := by rwa [← hbound]
          omega
        have hqi : 1 ≤ u i / M := by
          by_contra! h
          have hq0 : u i / M ≤ 0 := by omega
          have h1 := Int.mul_ediv_add_emod (u i) M
          have h2 : u i % M < M := (Int.emod_lt_abs (u i) hMne).trans_eq (abs_of_nonneg (le_of_lt hM))
          have h3 := mul_le_mul_of_nonneg_left hq0 (le_of_lt hM)
          linarith
        have hq_all : ∀ k : Fin n, 0 ≤ u k / M := fun k => Int.ediv_nonneg (hlower k) (le_of_lt hM)
        have hle : u i / M ≤ ∑ k : Fin n, u k / M :=
          Finset.single_le_sum (fun k _ => hq_all k) (Finset.mem_univ i)
        rw [hsum] at hle
        linarith⟩
