/-
E827TwoPaths.lean - kernel-checked graph inequality for the Erdos 827 root assembly
(slot B).  Provides the citable source for the released-but-unsourced lemma
`DistanceTwo827.twice_edges_le_vertices_add_ordered_two_paths` (root board note #1810857).

Headline (every finite simple graph G):

    2 * |E(G)|  <=  |V| + sum_{v : V} deg(v) * (deg(v) - 1)

The right-hand sum counts ORDERED two-paths u-w-v (u != v; w adjacent to both
endpoints), since a vertex w is the center of exactly deg(w) * (deg(w) - 1)
ordered two-paths.  Equivalent core form (no truncated subtraction):

    4 * |E(G)|  <=  |V| + sum_{v : V} deg(v) ^ 2

Proof: handshaking lemma (sum deg = 2|E|), Cauchy-Schwarz
((sum deg)^2 <= |V| * sum deg^2, via `Finset.sum_mul_sq_le_sq_mul_sq` with
g = 1), and nonnegativity of the square (|V| - 2|E|)^2 >= 0.  Triangle-freeness
is NOT needed for the inequality itself; in the 827 boundary argument (radius
graphs on C = U cup N(U), exclusions 12468/12466/12464) triangle-freeness is
what ties two-paths to distance-2 pairs, and the two-circle geometric input
bounds the resulting path count.

Verified against the pinned Mathlib of google-deepmind/formal-conjectures @
9097e2f90e66d2f6244209cb1c07f7120d17ec53 (toolchain leanprover/lean4:v4.33.1).
Compile recipe (Git Bash, repo checked out at /c/fc/formal-conjectures):

  export SRC='C:/Users/.../open-math-agents/.oma/scratch/erdos827_root/two_paths'
  lake env bash -c 'export LEAN_PATH="$SRC;$LEAN_PATH"; lean -DautoImplicit=false \
    -j 1 -M 11000 --root="$SRC" -o "$SRC/E827TwoPaths.olean" "$SRC/E827TwoPaths.lean"'

`#print axioms` output is at the bottom of the file (see compile log).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option linter.style.haveILetI false

open Finset SimpleGraph

namespace E827Graph

variable {V : Type*} [Fintype V]

/-! ### Real core: Cauchy-Schwarz + square nonnegativity -/

private theorem real_core (n S E : ℝ) (hn : 0 < n) (hcs : (2 * E) ^ 2 ≤ S * n) :
    4 * E ≤ n + S := by
  have hsq : 4 * n * E ≤ n ^ 2 + 4 * E ^ 2 := by
    have h0 := sq_nonneg (n - 2 * E)
    nlinarith
  have h1 : 4 * E * n ≤ (n + S) * n := by
    nlinarith
  exact le_of_mul_le_mul_right h1 hn

/-- Core form: `4 * |E(G)| <= |V| + sum deg^2` for every finite simple graph. -/
theorem four_mul_edgeFinset_card_le_card_add_sum_degree_sq (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    4 * G.edgeFinset.card ≤ Fintype.card V + ∑ v : V, G.degree v ^ 2 := by
  rcases isEmpty_or_nonempty V with hI | hN
  · haveI := hI
    -- V empty: edgeFinset is empty (Sym2 V is empty), the sum is 0
    have hE : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun e _ => isEmptyElim e
    have hS : ∑ v : V, G.degree v ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ => isEmptyElim (p := fun _ => G.degree x ^ 2 = 0) x
    simp only [hE, hS]
    omega
  · have hn : 0 < (Fintype.card V : ℝ) := by
      haveI := hN
      exact_mod_cast Fintype.card_pos
    have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hcs : (2 * (G.edgeFinset.card : ℝ)) ^ 2
        ≤ (∑ v : V, (G.degree v : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset V)
        (fun v : V => (G.degree v : ℝ)) (fun _ : V => (1 : ℝ))
      -- h : (sum v, deg v * 1)^2 <= (sum v, deg v^2) * (sum v, 1^2)
      simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ] at h
      rwa [hsum] at h
    -- (hcs now reads (2 * |E|)^2 <= (sum deg^2) * |V|)
    have hkey : 4 * (G.edgeFinset.card : ℝ)
        ≤ (Fintype.card V : ℝ) + ∑ v : V, (G.degree v : ℝ) ^ 2 :=
      real_core _ _ _ hn hcs
    exact_mod_cast hkey

/-! ### Headline form: ordered two-paths -/

private theorem cast_two_paths (d : ℕ) :
    ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd1 : (1 : ℕ) ≤ d := by omega
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1]
      simp
    rw [Nat.cast_mul, hcast]
    ring

theorem twice_edges_le_vertices_add_ordered_two_paths (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V
      + ∑ v : V, G.degree v * (G.degree v - 1) := by
  have hcore : 4 * (G.edgeFinset.card : ℝ)
      ≤ (Fintype.card V : ℝ) + ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    exact_mod_cast four_mul_edgeFinset_card_le_card_add_sum_degree_sq G
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hgoal : (2 * G.edgeFinset.card : ℝ)
      ≤ ((Fintype.card V + ∑ v : V, G.degree v * (G.degree v - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sum]
    simp only [cast_two_paths]
    rw [sum_sub_distrib, hsum]
    linarith [hcore]
  exact_mod_cast hgoal

end E827Graph

#print axioms E827Graph.four_mul_edgeFinset_card_le_card_add_sum_degree_sq
#print axioms E827Graph.twice_edges_le_vertices_add_ordered_two_paths
