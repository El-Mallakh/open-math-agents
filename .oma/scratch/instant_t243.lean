import Mathlib

/- Instantiation-side pieces for the List-shaped bridge (t243).

1. sum_getD_range: the Finset-range sum of a list's indexed entries IS its sum -
   the identity the Finset route for listed_mass needs (proved via
   Finset.sum_range_succ', which shifts the index so the cons case decomposes).
2. Y200: the X=200 certificate's edge duals in edge order (the global dual list
   the emitters reference by edge index), with its nonnegativity as an explicit
   conjunction - the pattern that reduces in the kernel (t234/t236), unlike
   decide on List.foldl/getD (t233) or Finset sums (t240).
3. Hypothesis instances for the counting step on real nodes: Nodup of the
   incidence index lists and the index bounds, discharged by simp/decide. -/
namespace OMA.A254576InstantT243

/-- the range-sum identity -/
lemma sum_getD_range (Y : List ℚ) :
    ∑ k ∈ Finset.range Y.length, Y.getD k 0 = Y.sum := by
  induction Y with
  | nil => simp
  | cons a l ih =>
    have hlen : (a :: l).length = l.length + 1 := by simp
    rw [hlen, Finset.sum_range_succ']
    have h0 : (a :: l).getD 0 0 = a := by simp
    have hshift : ∀ k ∈ Finset.range l.length, (a :: l).getD (k + 1) 0 = l.getD k 0 := by
      intro k _; simp
    simp only [h0, List.getD_cons_succ, List.sum_cons]
    linarith [ih]

/-- the X=200 global edge-dual list (edge order) -/
def Y200 : List ℚ := [
  (15725310377 / 1000000000000 : ℚ), (4499221863 / 250000000000 : ℚ), (12510745369 / 125000000000 : ℚ), (21506206221 / 1000000000000 : ℚ), (9658455621 / 1000000000000 : ℚ), (427360859 / 25000000000 : ℚ),
  (3007575673 / 200000000000 : ℚ), (1773079499 / 125000000000 : ℚ), (6369513389 / 500000000000 : ℚ), (6115337473 / 1000000000000 : ℚ), (29754600017 / 500000000000 : ℚ), (4878087973 / 500000000000 : ℚ),
  (187794827 / 20000000000 : ℚ), (4444474209 / 500000000000 : ℚ), (1976295127 / 250000000000 : ℚ), (3831436873 / 500000000000 : ℚ), (7326041093 / 1000000000000 : ℚ), (3610124487 / 500000000000 : ℚ),
  (3367016591 / 500000000000 : ℚ), (6389799099 / 1000000000000 : ℚ), (6006025061 / 1000000000000 : ℚ), (1159423737 / 200000000000 : ℚ), (5602256549 / 1000000000000 : ℚ), (5249356887 / 1000000000000 : ℚ),
  (1272267627 / 250000000000 : ℚ), (503779503 / 100000000000 : ℚ),
]
/-- nonnegativity of every edge dual (explicit conjunction, norm_num) -/
lemma Y200_nonneg :
    0 ≤ (15725310377 / 1000000000000 : ℚ) ∧
    0 ≤ (4499221863 / 250000000000 : ℚ) ∧
    0 ≤ (12510745369 / 125000000000 : ℚ) ∧
    0 ≤ (21506206221 / 1000000000000 : ℚ) ∧
    0 ≤ (9658455621 / 1000000000000 : ℚ) ∧
    0 ≤ (427360859 / 25000000000 : ℚ) ∧
    0 ≤ (3007575673 / 200000000000 : ℚ) ∧
    0 ≤ (1773079499 / 125000000000 : ℚ) ∧
    0 ≤ (6369513389 / 500000000000 : ℚ) ∧
    0 ≤ (6115337473 / 1000000000000 : ℚ) ∧
    0 ≤ (29754600017 / 500000000000 : ℚ) ∧
    0 ≤ (4878087973 / 500000000000 : ℚ) ∧
    0 ≤ (187794827 / 20000000000 : ℚ) ∧
    0 ≤ (4444474209 / 500000000000 : ℚ) ∧
    0 ≤ (1976295127 / 250000000000 : ℚ) ∧
    0 ≤ (3831436873 / 500000000000 : ℚ) ∧
    0 ≤ (7326041093 / 1000000000000 : ℚ) ∧
    0 ≤ (3610124487 / 500000000000 : ℚ) ∧
    0 ≤ (3367016591 / 500000000000 : ℚ) ∧
    0 ≤ (6389799099 / 1000000000000 : ℚ) ∧
    0 ≤ (6006025061 / 1000000000000 : ℚ) ∧
    0 ≤ (1159423737 / 200000000000 : ℚ) ∧
    0 ≤ (5602256549 / 1000000000000 : ℚ) ∧
    0 ≤ (5249356887 / 1000000000000 : ℚ) ∧
    0 ≤ (1272267627 / 250000000000 : ℚ) ∧
    0 ≤ (503779503 / 100000000000 : ℚ) := by
  repeat' constructor
  all_goals norm_num

/-- index bounds for the incidence lists (nodes 0..4): every incident edge index
is a valid position in Y200 -/ 
example (i : ℕ) (hi : i = 0) : ∀ k ∈ [1, 2, 7, 13, 14, 24] , k < Y200.length := by
  intro k hk
  simp at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
example (i : ℕ) (hi : i = 1) : ∀ k ∈ [0, 6, 10, 25] , k < Y200.length := by
  intro k hk
  simp at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
example (i : ℕ) (hi : i = 2) : ∀ k ∈ [4, 8, 15, 19] , k < Y200.length := by
  intro k hk
  simp at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
example (i : ℕ) (hi : i = 3) : ∀ k ∈ [11, 16] , k < Y200.length := by
  intro k hk
  simp at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
example (i : ℕ) (hi : i = 4) : ∀ k ∈ [23] , k < Y200.length := by
  intro k hk
  simp at hk
  rcases hk with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end OMA.A254576InstantT243
