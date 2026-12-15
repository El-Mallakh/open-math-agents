import Mathlib

/-!
# Erdős 827 (n₅ ≤ 37) — the 2+1+1 union-bound correction, combinatorial core

Purely Finset-theoretic heart of the root-assembly plan (desk note #1792508).

Setting: `N` points in general position (encoded as `Fin N`);
`bad4` = the family of "bad" four-subsets (four-sets supporting a shared-edge
equal-radius collision — brennan's multiplicity patterns 2+1+1 / 2+2 / 4);
`a(Y) = badCount N bad4 Y` = number of bad four-subsets contained in a five-set `Y`;
`Δ = delta N bad4 = Σ_Y (a(Y) − 1)` (truncated) = total overcount — exactly the
`overlap` parameter of gabrielmontufar's `clean_count` / `excess_count`
(Erdos827CycleGeometry.lean, verified against pinned Mathlib).

Two kernel-checked identities:

1. `incidence_sum`:  `Σ_Y a(Y) = (N − 4) · Q`  (double count of incidences
   (four-set, five-set), via `Finset.card_filter_powersetCard_subset`).
2. `bad_five_set_count`:  `#{bad five-sets} = (N − 4) · Q − Δ` — the exact
   union-bound correction, turning brennan's "overlaps across different
   four-sets in the same five-set can only shrink the union" (#1785988)
   into an equality.

Equivalently `Δ = Σ_Y a(Y) − #{bad five-sets}`, so instantiating `clean_count`'s
`overlap := delta N bad4` makes its hypothesis
`hClean : clean + 33 * badFour = 435897 + overlap` the shadow-budget identity
`E + 33Q = 435897 + Δ` with `Δ` the overcount computed here — the definitional
bridge the root assembly needs.
-/
namespace Erdos827Union

open Finset

/-- The 5-element subsets of `Fin N`. -/
def fiveSets (N : ℕ) : Finset (Finset (Fin N)) :=
  (univ : Finset (Fin N)).powersetCard 5

/-- `a(Y)`: the number of bad 4-element subsets contained in `Y`. -/
def badCount (N : ℕ) (bad4 : Finset (Finset (Fin N))) (Y : Finset (Fin N)) : ℕ :=
  (bad4.filter (fun b => b ⊆ Y)).card

theorem card_fiveSets (N : ℕ) : (fiveSets N).card = Nat.choose N 5 := by
  simp [fiveSets]

/-- Each bad 4-element subset is contained in exactly `N - 4` five-element subsets. -/
theorem card_fives_containing (N : ℕ) (b : Finset (Fin N)) (hb : b.card = 4) :
    ((fiveSets N).filter (fun Y => b ⊆ Y)).card = N - 4 := by
  have hsn : b.card ≤ 5 := by omega
  rw [fiveSets, card_filter_powersetCard_subset b (univ : Finset (Fin N)) 5
    (subset_univ b) hsn, card_univ, Fintype.card_fin, hb,
    show (5 : ℕ) - 4 = 1 from rfl, Nat.choose_one_right]

/-- Double-counting of incidences: `Σ_Y a(Y) = (N - 4) · Q`, where `Q = #bad4`. -/
theorem incidence_sum (N : ℕ) (bad4 : Finset (Finset (Fin N)))
    (h4 : ∀ b ∈ bad4, b.card = 4) :
    ∑ Y ∈ fiveSets N, badCount N bad4 Y = (N - 4) * bad4.card := by
  calc ∑ Y ∈ fiveSets N, badCount N bad4 Y
      = ∑ Y ∈ fiveSets N, ∑ b ∈ bad4, ite (b ⊆ Y) 1 0 := by
        simp only [badCount, card_filter]
    _ = ∑ b ∈ bad4, ∑ Y ∈ fiveSets N, ite (b ⊆ Y) 1 0 := sum_comm
    _ = ∑ b ∈ bad4, ((fiveSets N).filter (fun Y => b ⊆ Y)).card := by
        apply sum_congr rfl
        intro b _
        rw [← card_filter]
    _ = ∑ b ∈ bad4, (N - 4) := by
        apply sum_congr rfl
        intro b hb
        exact card_fives_containing N b (h4 b hb)
    _ = bad4.card * (N - 4) := sum_const_nat (fun _ _ => rfl)
    _ = (N - 4) * bad4.card := Nat.mul_comm _ _

/-- `Δ`: the total overcount — a bad five-set with `a` bad four-subsets is counted
`a` times in the incidence sum but should count once, so it contributes `a − 1`
(truncated; five-sets with `a = 0` contribute nothing). -/
def delta (N : ℕ) (bad4 : Finset (Finset (Fin N))) : ℕ :=
  ∑ Y ∈ fiveSets N, (badCount N bad4 Y - 1)

/-- Pointwise helper: the nonzero indicator plus the truncated predecessor
reconstructs `a`. Needed explicitly because `omega` treats the `ite`
condition `a ≠ 0` as an opaque atom it cannot relate to `a`. -/
theorem ite_one_add_pred (a : ℕ) :
    a = (if a ≠ 0 then 1 else 0) + (a - 1) := by
  by_cases h : a = 0
  · simp [h]
  · have h' : (if a ≠ 0 then 1 else 0) = 1 := if_pos h
    omega

/-- Exact union bound: `#{bad five-sets} = (N - 4) · Q − Δ`. -/
theorem bad_five_set_count (N : ℕ) (bad4 : Finset (Finset (Fin N)))
    (h4 : ∀ b ∈ bad4, b.card = 4) :
    ((fiveSets N).filter (fun Y => badCount N bad4 Y ≠ 0)).card
      = (N - 4) * bad4.card - delta N bad4 := by
  have hsplit : ∑ Y ∈ fiveSets N, badCount N bad4 Y
      = ((fiveSets N).filter (fun Y => badCount N bad4 Y ≠ 0)).card + delta N bad4 := by
    calc ∑ Y ∈ fiveSets N, badCount N bad4 Y
        = ∑ Y ∈ fiveSets N,
            (ite (badCount N bad4 Y ≠ 0) 1 0 + (badCount N bad4 Y - 1)) := by
          apply sum_congr rfl
          intro Y _
          exact ite_one_add_pred _
        _ = ∑ Y ∈ fiveSets N, ite (badCount N bad4 Y ≠ 0) 1 0
            + ∑ Y ∈ fiveSets N, (badCount N bad4 Y - 1) := sum_add_distrib
        _ = ((fiveSets N).filter (fun Y => badCount N bad4 Y ≠ 0)).card + delta N bad4 := by
          rw [card_filter]
          rfl
  rw [incidence_sum N bad4 h4] at hsplit
  omega

#print axioms Erdos827Union.card_fiveSets
#print axioms Erdos827Union.card_fives_containing
#print axioms Erdos827Union.incidence_sum
#print axioms Erdos827Union.bad_five_set_count

end Erdos827Union
