import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t285 probe 3 (attempt 2): the per-clause Rat comparison pattern for boost >= B14.
-- Attempt-1 lessons: (a) `fun w hw ?_` needs `=>` before the hole; (b) div_le_div_iff_0
-- takes the TWO DENOMINATOR positivity facts (here hp2 and (0:Q) < 7-1 by norm_num);
-- (c) the cast bridge prod (↑w - 1) = ↑(prod (w-1)) needs Nat.cast_sub (side cond
-- 1 <= w from the filter) + ← Nat.cast_prod; (d) Finset-level certificate decide costs
-- ~100s (heavier than List) -> the real proof banks each clause certificate as a
-- separate lemma so each decide runs exactly once.

def SP97list : List ℕ :=
  [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
   137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,
   263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]

def SP97fin : Finset ℕ := SP97list.toFinset

def Wq7 : Finset ℕ := SP97fin.filter (fun w => 7 < w ∧ w % 7 = 1)

example : 7 * ∏ w ∈ Wq7, (w - 1) ≥ 6 * ∏ w ∈ Wq7, w := by decide

example : (7 : ℚ) / (7 - 1) ≥ ∏ w ∈ Wq7, (w : ℚ) / (w - 1) := by
  have hc : 7 * ∏ w ∈ Wq7, (w - 1) ≥ 6 * ∏ w ∈ Wq7, w := by decide
  have h8 : ∀ w ∈ Wq7, (8 : ℕ) ≤ w := by
    intro w hw
    simp only [Wq7, SP97fin, Finset.mem_filter, List.mem_toFinset] at hw
    omega
  have hp1 : (0 : ℚ) < ∏ w ∈ Wq7, (w : ℚ) := by
    apply Finset.prod_pos
    intro w hw
    exact_mod_cast (show 0 < w by have := h8 w hw; omega)
  have hbridge : ∏ w ∈ Wq7, ((w : ℚ) - 1) = (∏ w ∈ Wq7, (w - 1) : ℕ) := by
    have hcong : ∏ w ∈ Wq7, ((w - 1 : ℕ) : ℚ) = ∏ w ∈ Wq7, ((w : ℚ) - 1) := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have h1 : 1 ≤ w := by have := h8 w hw; omega
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← hcong, ← Nat.cast_prod]
  have hp2 : (0 : ℚ) < ∏ w ∈ Wq7, ((w : ℚ) - 1) := by
    rw [hbridge]
    exact_mod_cast Finset.prod_pos (fun w hw => by have := h8 w hw; omega)
  rw [ge_iff_le, Finset.prod_div_distrib]
  rw [div_le_div_iff₀ hp2 (by norm_num : (0 : ℚ) < 7 - 1)]
  -- attempt-3/4 lesson: norm_cast moves casts toward the leaves and refuses to squash
  -- 6 * prod(↑x); go through an explicit single-cast hcast instead (deterministic).
  have hcast : (6 : ℚ) * (∏ w ∈ Wq7, w : ℕ) ≤ (7 : ℚ) * (∏ w ∈ Wq7, (w - 1) : ℕ) := by
    norm_cast
  have hL : (∏ w ∈ Wq7, (w : ℚ)) * (7 - 1) = (6 : ℚ) * (∏ w ∈ Wq7, w : ℕ) := by
    push_cast
    norm_num
    ring
  have hR : (7 : ℚ) * ∏ w ∈ Wq7, ((w : ℚ) - 1) = (7 : ℚ) * (∏ w ∈ Wq7, (w - 1) : ℕ) := by
    rw [hbridge]
  rw [hL, hR]
  exact hcast
