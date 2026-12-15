import Mathlib

def primeList49 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]

def G (k : ℕ) : ℚ := ((primeList49.take k).map (fun q : ℕ => 1 - 1 / (q : ℚ))).prod

-- A. the key numeric fact via kernel decide (TIMING TEST)
example : (8:ℚ)/21 < G 48 := by decide

-- B. Sorted / Pairwise by decide?
example : primeList49.Pairwise (· < ·) := by decide
example : primeList49.Sorted (· < ·) := by decide

-- C. interval_cases + decide with [i] notation
example : ∀ (i : ℕ), i < 3 → ∀ q ∈ Finset.Ico (primeList49[i] + 1) (primeList49[i+1]), ¬ Nat.Prime q := by
  intro i hi
  interval_cases i <;> decide

-- D. take_succ' hand lemma + G_succ
lemma take_succ' (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a l ih =>
      match k with
      | 0 => simp
      | j + 1 =>
          have hj : j < l.length := by simpa using hk
          have h := ih j hj
          simp [List.take_succ, h]

example (k : ℕ) (hk : k < 49) : G (k+1) = G k * (1 - 1/(primeList49[k] : ℚ)) := by
  have h1 : primeList49.take (k+1) = primeList49.take k ++ [primeList49[k]] :=
    take_succ' primeList49 k (by simpa using hk)
  simp [G, h1, List.map_append, List.prod_append]

-- E. name candidates for the embedding / nodup step
#check @List.nodup_append
#check @List.take_succ
#check @List.getElem_cons_succ
#check @List.map_append
#check @List.mem_of_mem_take
#check @List.card_toFinset
#check @List.nodup_take_iff
#check @List.Sorted.pairwise
#check @List.Pairwise.nodup
#check @List.nodup_iff_pairwise_ne
#check @List.take_right_comm
#check @Nat.Prime.coprime_iff_not_dvd
#check @Finset.card_image_of_injOn
#check @List.prod_nonneg
#check @List.prod_le_one
