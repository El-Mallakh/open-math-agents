import Mathlib
open Finset
def PX : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

-- bounded decide forms
example : ∀ i ∈ List.range 43, ∀ j ∈ List.range 43, PX.getD i 0 = PX.getD j 0 → i = j := by decide

example : ∀ q ∈ Finset.Ico 7 200, Nat.Prime q → q ∈ PX := by decide

-- mem -> index lemma names
#check @List.getElem_of_mem
#check @List.idxOf
#check @List.getElem_idxOf
