import Mathlib
open Finset
def PX : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

#check @List.sum_toFinset
#check @Nat.prime_of_mem_primeFactors
#check @List.getD_eq_getElem
#check @List.getElem_of_mem

-- mem_PX with raised budget
example : ∀ q ∈ Finset.Ico 7 200, Nat.Prime q → q ∈ PX := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 8000000 in
  decide

-- getElem_of_mem usage
example (q : ℕ) (hq : q ∈ PX) : ∃ i < PX.length, PX.getD i 0 = q := by
  obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hq
  refine ⟨i, hi, ?_⟩
  rw [← hEq]
  -- need PX.getD i 0 = PX[i]
  exact List.getD_eq_getElem (by omega) |>.symm |> fun h => h.trans rfl |>.symm |>.trans hEq |>.symm
