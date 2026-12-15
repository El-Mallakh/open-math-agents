import Mathlib

-- scoped Classical: every `Decidable p` synthesizes (low priority), so the
-- `rel`-filters and `if`-terms below also elaborate inside theorem STATEMENTS.
open scoped Classical

/-!
# Erdős 827 — the D = 12468 boundary exclusion: kernel-checked arithmetic core

Assembly piece for the root `erdos_827.variants.n_five_le : n 5 ≤ 37`
(lease c6430fc8, desk note #1807095).

Source of the argument: `e827-five-set-count.md` @ gabrielmontufar/open-math-agents
`cb54a8db83e6187d3b146660a2c484bfe49db3d4`, section "The high-parallelogram
boundary" (local copy in this directory), plus the bundle re-derived here from
the eight hypotheses of `Erdos827Cycles.tight_deficit_boundary`
(`Erdos827CycleGeometry.lean` @ cb54a8db, sha256 ec3577b6..., re-verified
against the pinned Mathlib: 7.9s, all axioms clean).

Chain, all of it kernel arithmetic (omega / linarith / norm_num / decide):

1. Bundle at deficit D = 12468 forces `T = 5088`, `P = 154`, `H = 0`,
   `Q = 4934`, `16162 ≤ W ≤ 16170`, `5Δ ≤ 2W + 16`
   (the Q-forcing runs through `16Q − 46620 ≤ 2W ≤ 5Δ ≤ 165Q − 781770`,
   i.e. `149Q ≥ 735150` — verified by hand, same as the teammate omega).
2. Every partial five-set (2 ≤ a(Y) ≤ 4) contributes ≥ 3 to `5Δ − 2W ≤ 16`
   (`contribution_ite`), so at most 5 partial five-sets exist
   (`card_partial_le`).
3. Supporting line `C(d,2) ≥ 2d − 3` (`choose_two_ge`) + termwise
   `d − 2 ≤ 2·(C(d,2) − (2d−3))` for d ≥ 4 (`pred_two_le_of_ge_four`) give
   the sum lemma `card_degree_three_ge`:
   `#degree-3 triples ≥ 20Q − 2W − 8·#triples ≥ 4180`.
4. Pigeonhole (`affected_le` + `split` calc): affected degree-3 triples
   (those rel-linked to a five-set) number ≤ 330·5 = 1650, so at least
   4180 − 1650 = 2530 degree-3 triples are UNAFFECTED.
5. Interface slots (the only non-kernel inputs, both from the md):
   - `rel Y U` hygiene (hRel3, hRelPartial, hRelCard ≤ 330 = C(5,3)+32·C(5,2));
   - `hForces`: an unaffected degree-3 triple U has all four-subsets of
     C = U ∪ N(U) bad, so the triangle-free radius-graph inequality
     `e ≤ n/2 + k` forces ≥ 5 single-vertex-overlap equal-radius pairs with
     nonclean union — vs the boundary cap `hCap : nonclean ≤ 3`. Contradiction.

Hence D = 12468 is excluded; with `D = 22644 − 2T` even and the same pattern
for 12466/12464 (see `near-boundary-counts.py`, saved here), the branch
P ≥ 154 satisfies D ≤ 12462.
-/

namespace Erdos827Boundary12468

/-- `2 ∣ d * (d - 1)` — parity helper for `choose_two_right`. -/
theorem two_dvd_mul_pred (d : ℕ) : 2 ∣ d * (d - 1) := by
  rcases Nat.mod_two_eq_zero_or_one d with hm | hm
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
    exact ⟨k * (2 * k - 1), by rw [hk]; ring⟩
  · have h2 : (d - 1) % 2 = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
    exact ⟨d * k, by rw [hk]; ring⟩

/-- Exact doubled form of `Nat.choose_two_right`, over ℤ. -/
theorem two_mul_choose_two (d : ℕ) :
    (2 : ℤ) * (((d.choose 2 : ℕ) : ℤ)) = (d : ℤ) * ((d : ℤ) - 1) := by
  have h1 : 2 * (d.choose 2) = d * (d - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (two_dvd_mul_pred d)]
  rcases eq_or_ne d 0 with rfl | hd
  · decide
  · have h1le : 1 ≤ d := Nat.pos_of_ne_zero hd
    have hcast : ((d * (d - 1) : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
      rw [Nat.cast_mul, Int.natCast_sub h1le, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast h1

/-- Supporting line for the bad-four degree, centred over ℤ: `C(d,2) ≥ 2d − 3`. -/
theorem choose_two_ge (d : ℕ) : (((d.choose 2 : ℕ) : ℤ)) ≥ 2 * (d : ℤ) - 3 := by
  have hsplit : d ≤ 3 ∨ 4 ≤ d := by omega
  rcases hsplit with h | h
  · have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  · have hd2 : (0 : ℤ) ≤ (d : ℤ) - 2 := by
      have : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast (show 2 ≤ d by omega)
      omega
    have hd3 : (0 : ℤ) ≤ (d : ℤ) - 3 := by
      have : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast h
      omega
    nlinarith [two_mul_choose_two d, mul_nonneg hd2 hd3]

/-- Termwise slack bound for degree ≥ 4: `d − 2 ≤ 2·(C(d,2) − (2d − 3))`. -/
theorem pred_two_le_of_ge_four (d : ℕ) (h4 : 4 ≤ d) :
    (d : ℤ) - 2 ≤ 2 * ((((d.choose 2 : ℕ) : ℤ)) - (2 * (d : ℤ) - 3)) := by
  have hd2 : (0 : ℤ) ≤ (d : ℤ) - 2 := by
    have : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast (show 2 ≤ d by omega)
    omega
  have hd4 : (0 : ℤ) ≤ (d : ℤ) - 4 := by
    have : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast h4
    omega
  nlinarith [two_mul_choose_two d, mul_nonneg hd2 hd4]

/-- Per-five-set contribution: `5·max(0, a−1) − 2·C(a,2)` is ≥ 3 exactly on the
partial range `2 ≤ a ≤ 4` and ≥ 0 elsewhere (a ≤ 5: five-sets have ≤ 5 bad
four-subsets). -/
theorem contribution_ite (a : ℕ) (ha : a ≤ 5) :
    (if 2 ≤ a ∧ a ≤ 4 then (3 : ℤ) else 0)
      ≤ 5 * (((a - 1 : ℕ) : ℤ)) - 2 * (((a.choose 2 : ℕ) : ℤ)) := by
  interval_cases a <;> decide

/-- Indicator-sum identities over ℤ. -/
theorem sum_ite_card_int {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℤ) :
    (∑ i ∈ s, if p i then c else 0) = ((s.filter p).card : ℤ) * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s ha ih =>
    by_cases h : p x
    · have hfilter : (insert x s).filter p = insert x (s.filter p) := by
        rw [Finset.filter_insert, if_pos h]
      have hnin : x ∉ s.filter p := fun hm => ha ((Finset.mem_filter.1 hm).1)
      rw [Finset.sum_insert ha, hfilter, Finset.card_insert_of_notMem hnin, ih]
      simp [h]; push_cast; ring
    · have hfilter : (insert x s).filter p = s.filter p := by
        rw [Finset.filter_insert, if_neg h]
      rw [hfilter, Finset.sum_insert ha]
      simp [h, ih]

/-- Indicator-sum identities over ℕ (constant `c`). -/
theorem sum_ite_card_mul_nat {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℕ) :
    (∑ i ∈ s, if p i then c else 0) = (s.filter p).card * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s ha ih =>
    by_cases h : p x
    · have hfilter : (insert x s).filter p = insert x (s.filter p) := by
        rw [Finset.filter_insert, if_pos h]
      have hnin : x ∉ s.filter p := fun hm => ha ((Finset.mem_filter.1 hm).1)
      rw [Finset.sum_insert ha, hfilter, Finset.card_insert_of_notMem hnin, ih]
      simp [h]; ring
    · have hfilter : (insert x s).filter p = s.filter p := by
        rw [Finset.filter_insert, if_neg h]
      rw [hfilter, Finset.sum_insert ha]
      simp [h, ih]

/-- Step 2 of the chain: with `5Δ − 2W ≤ 16` and every partial five-set
contributing ≥ 3, there are at most 5 partial five-sets. -/
theorem card_partial_le {ιY : Type*} (sY : Finset ιY) (a : ιY → ℕ) (Delta W : ℤ)
    (hDelta : Delta = ∑ Y ∈ sY, (((a Y - 1 : ℕ) : ℤ)))
    (hW : W = ∑ Y ∈ sY, ((((a Y).choose 2 : ℕ) : ℤ)))
    (ha : ∀ Y ∈ sY, a Y ≤ 5)
    (h5D2W : 5 * Delta - 2 * W ≤ 16) :
    ((sY.filter (fun Y => 2 ≤ a Y ∧ a Y ≤ 4)).card : ℤ) ≤ 5 := by
  have hsum : 5 * Delta - 2 * W
      = ∑ Y ∈ sY, (5 * (((a Y - 1 : ℕ) : ℤ)) - 2 * ((((a Y).choose 2 : ℕ) : ℤ))) := by
    rw [hDelta, hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∑ Y ∈ sY, (if 2 ≤ a Y ∧ a Y ≤ 4 then (3 : ℤ) else 0)
      ≤ ∑ Y ∈ sY, (5 * (((a Y - 1 : ℕ) : ℤ)) - 2 * ((((a Y).choose 2 : ℕ) : ℤ))) :=
    Finset.sum_le_sum (fun Y hY => contribution_ite (a Y) (ha Y hY))
  have hcard : ∑ Y ∈ sY, (if 2 ≤ a Y ∧ a Y ≤ 4 then (3 : ℤ) else 0)
      = ((sY.filter (fun Y => 2 ≤ a Y ∧ a Y ≤ 4)).card : ℤ) * 3 :=
    sum_ite_card_int sY (fun Y => 2 ≤ a Y ∧ a Y ≤ 4) 3
  omega

theorem sum_pred_two {ιU : Type*} (sU : Finset ιU) (d : ιU → ℕ) (Q : ℤ)
    (hsum : ∑ U ∈ sU, (d U : ℤ) = 4 * Q) :
    ∑ U ∈ sU, ((d U : ℤ) - 2) = 4 * Q - 2 * (sU.card : ℤ) := by
  have hconst : ∑ U ∈ sU, (2 : ℤ) = 2 * (sU.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_sub_distrib, hsum, hconst]

theorem sum_slack {ιU : Type*} (sU : Finset ιU) (d : ιU → ℕ) (W Q : ℤ)
    (hW : W = ∑ U ∈ sU, (((d U).choose 2 : ℕ) : ℤ))
    (hsum : ∑ U ∈ sU, (d U : ℤ) = 4 * Q) :
    ∑ U ∈ sU, ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3))
      = W - (8 * Q - 3 * (sU.card : ℤ)) := by
  have hconst3 : ∑ U ∈ sU, (3 : ℤ) = 3 * (sU.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [Finset.sum_sub_distrib, hW]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hconst3]
  ring

/-- Step 3 of the chain (the supporting-line sum lemma): with `W = Σ C(d(U),2)`
and `Σ d(U) = 4Q` over at most 7770 triples,
`#degree-3 triples ≥ 20Q − 2W − 8·#triples`. -/
theorem card_degree_three_ge {ιU : Type*} (sU : Finset ιU) (d : ιU → ℕ) (Q W : ℤ)
    (hW : W = ∑ U ∈ sU, (((d U).choose 2 : ℕ) : ℤ))
    (hsum : ∑ U ∈ sU, (d U : ℤ) = 4 * Q)
    (hs : (sU.card : ℤ) ≤ 7770) :
    ((sU.filter (fun U => d U = 3)).card : ℤ) ≥ 20 * Q - 2 * W - 8 * (sU.card : ℤ) := by
  have hterm : ∀ U ∈ sU, (d U : ℤ) - 2 ≤
      (if d U = 3 then (1 : ℤ)
        else 2 * ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3))) := by
    intro U _
    by_cases h3 : d U = 3
    · have hsl : (((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3) = 0 := by
        rw [h3]; norm_num
      simp [h3, hsl]
    · by_cases h4 : 4 ≤ d U
      · have := pred_two_le_of_ge_four (d U) h4
        simp [h3]
        linarith
      · have hd2 : (d U : ℤ) - 2 ≤ 0 := by
          have hle : (d U : ℤ) ≤ 2 := by exact_mod_cast (show d U ≤ 2 by omega)
          linarith
        have hsl0 : (0 : ℤ) ≤ (((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3) := by
          linarith [choose_two_ge (d U)]
        have hite : (if d U = 3 then (1 : ℤ)
            else 2 * ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3)))
            = 2 * ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3)) := by simp [h3]
        linarith
  have h1 : ∑ U ∈ sU, ((d U : ℤ) - 2) ≤
      ∑ U ∈ sU, (if d U = 3 then (1 : ℤ)
        else 2 * ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3))) :=
    Finset.sum_le_sum hterm
  have h2 : ∑ U ∈ sU, (if d U = 3 then (1 : ℤ)
        else 2 * ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3)))
      ≤ (∑ U ∈ sU, if d U = 3 then (1 : ℤ) else 0)
        + 2 * ∑ U ∈ sU, ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3)) := by
    calc _ ≤ ∑ U ∈ sU, ((if d U = 3 then (1 : ℤ) else 0)
          + 2 * ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3))) :=
        Finset.sum_le_sum (fun U _ => by
          have hsl : (0 : ℤ) ≤ (((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3) := by
            linarith [choose_two_ge (d U)]
          by_cases h : d U = 3
          · have h0 : (((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3) = 0 := by
              rw [h]; norm_num
            simp [h, h0]
          · simp [h] <;> omega)
    _ = (∑ U ∈ sU, if d U = 3 then (1 : ℤ) else 0)
          + 2 * ∑ U ∈ sU, ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ U ∈ sU, ((d U : ℤ) - 2) = 4 * Q - 2 * (sU.card : ℤ) :=
    sum_pred_two sU d Q hsum
  have h4 : ∑ U ∈ sU, ((((d U).choose 2 : ℕ) : ℤ) - (2 * (d U : ℤ) - 3))
      = W - (8 * Q - 3 * (sU.card : ℤ)) :=
    sum_slack sU d W Q hW hsum
  have h5 : (∑ U ∈ sU, if d U = 3 then (1 : ℤ) else 0)
      = ((sU.filter (fun U => d U = 3)).card : ℤ) := by
    rw [sum_ite_card_int sU (fun U => d U = 3) 1]
    simp
  have h6 : (4 * Q - 2 * (sU.card : ℤ))
      ≤ ((sU.filter (fun U => d U = 3)).card : ℤ)
        + 2 * (W - (8 * Q - 3 * (sU.card : ℤ))) := by
    linarith [h1, h2, h3, h4, h5]
  linarith

/-- Step 4a: affected degree-3 triples inject (witness-wise) into
five-set/degree-3-triple rel-pairs, bounded per five-set. -/
theorem affected_le {ιY ιU : Type*} (sY : Finset ιY) (sU : Finset ιU)
    (a : ιY → ℕ) (d : ιU → ℕ) (rel : ιY → ιU → Prop)
    (hRel3 : ∀ Y ∈ sY, ∀ U ∈ sU, rel Y U → d U = 3)
    (hRelPartial : ∀ Y ∈ sY, ∀ U, rel Y U → 2 ≤ a Y ∧ a Y ≤ 4)
    (hRelCard : ∀ Y ∈ sY, (sU.filter (rel Y)).card ≤ 330) :
    (sU.filter (fun U => d U = 3 ∧ ∃ Y ∈ sY, rel Y U)).card
      ≤ ∑ Y ∈ sY, (sU.filter (rel Y)).card := by
  calc (sU.filter (fun U => d U = 3 ∧ ∃ Y ∈ sY, rel Y U)).card
      = ∑ U ∈ sU, if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0 := by
        rw [sum_ite_card_mul_nat sU (fun U => d U = 3 ∧ ∃ Y ∈ sY, rel Y U) 1,
          Nat.mul_one]
    _ ≤ ∑ U ∈ sU, ∑ Y ∈ sY, if rel Y U then (1 : ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro U _
        by_cases h3 : d U = 3
        · by_cases hc : ∃ Y ∈ sY, rel Y U
          · have hleft : (if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0) = 1 :=
              if_pos ⟨h3, hc⟩
            obtain ⟨Y, hY, hrel⟩ := hc
            have hge : (1 : ℕ) ≤ ∑ Y' ∈ sY, if rel Y' U then 1 else 0 := by
              have := Finset.single_le_sum (f := fun Y' => if rel Y' U then 1 else 0)
                (fun _ _ => Nat.zero_le _) hY
              simpa [hrel] using this
            omega
          · have hleft : (if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0) = 0 :=
              if_neg fun hand => hc hand.2
            have hright : (0 : ℕ) ≤ ∑ Y' ∈ sY, if rel Y' U then 1 else 0 := Nat.zero_le _
            omega
        · have hleft : (if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0) = 0 :=
            if_neg fun hand => h3 hand.1
          omega
    _ = ∑ Y ∈ sY, ∑ U ∈ sU, if rel Y U then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ Y ∈ sY, (sU.filter (rel Y)).card :=
        Finset.sum_le_sum (fun Y _ => by
          rw [sum_ite_card_mul_nat sU (rel Y) 1, Nat.mul_one])

/-- Step 4b (boundary cap side): the rel-pair count is at most 330 per partial
five-set, hence ≤ 1650 once partials are capped at 5. -/
theorem rel_sum_le {ιY ιU : Type*} (sY : Finset ιY) (sU : Finset ιU)
    (a : ιY → ℕ) (d : ιU → ℕ) (rel : ιY → ιU → Prop)
    (hRelPartial : ∀ Y ∈ sY, ∀ U, rel Y U → 2 ≤ a Y ∧ a Y ≤ 4)
    (hRelCard : ∀ Y ∈ sY, (sU.filter (rel Y)).card ≤ 330)
    (hpartial : (sY.filter (fun Y => 2 ≤ a Y ∧ a Y ≤ 4)).card ≤ 5) :
    ∑ Y ∈ sY, (sU.filter (rel Y)).card ≤ 1650 := by
  have hYbound : ∀ Y ∈ sY, (sU.filter (rel Y)).card ≤
      if 2 ≤ a Y ∧ a Y ≤ 4 then 330 else 0 := by
    intro Y hY
    by_cases hp : 2 ≤ a Y ∧ a Y ≤ 4
    · simp [hp]
      exact hRelCard Y hY
    · have hempty : sU.filter (rel Y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro U hU
        exact hp (hRelPartial Y hY U (Finset.mem_filter.1 hU).2)
      simp [hp, hempty]
  calc ∑ Y ∈ sY, (sU.filter (rel Y)).card
      ≤ ∑ Y ∈ sY, (if 2 ≤ a Y ∧ a Y ≤ 4 then 330 else 0) :=
        Finset.sum_le_sum hYbound
    _ = (sY.filter (fun Y => 2 ≤ a Y ∧ a Y ≤ 4)).card * 330 :=
        sum_ite_card_mul_nat sY (fun Y => 2 ≤ a Y ∧ a Y ≤ 4) 330
    _ ≤ 5 * 330 := Nat.mul_le_mul_right 330 hpartial
    _ = 1650 := by norm_num

/-- MAIN: the D = 12468 boundary is excluded. Everything except the two
documented geometry interface slots (`rel` hygiene + `hForces`) is kernel
arithmetic; the slots are the md's triangle-free-radius-graph argument. -/
theorem exclude_12468
    (Q W P H T E S Delta : ℕ)
    (hMult : T = Q + P + 5 * H)
    (hDef : 2 * T + 12468 = 22644)
    (hClean : E + 33 * Q = 435897 + Delta)
    (hEnergy : 4 * T + 2 * E ≤ S)
    (hFan : S + 18 * 12468 ≤ 803862)
    (hSupp : 8 * Q ≤ W + 23310)
    (hTwoW : 2 * W ≤ 5 * Delta)
    (hP : 154 ≤ P)
    {ιY : Type*} (sY : Finset ιY) (a : ιY → ℕ)
    (hDelta : (Delta : ℤ) = ∑ Y ∈ sY, (((a Y - 1 : ℕ) : ℤ)))
    (hWY : (W : ℤ) = ∑ Y ∈ sY, ((((a Y).choose 2 : ℕ) : ℤ)))
    (haY : ∀ Y ∈ sY, a Y ≤ 5)
    {ιU : Type*} (sU : Finset ιU) (d : ιU → ℕ)
    (hWU : (W : ℤ) = ∑ U ∈ sU, ((((d U).choose 2 : ℕ) : ℤ)))
    (hsumU : ∑ U ∈ sU, (d U : ℤ) = 4 * (Q : ℤ))
    (hsU : (sU.card : ℤ) ≤ 7770)
    {rel : ιY → ιU → Prop}
    (hRel3 : ∀ Y ∈ sY, ∀ U ∈ sU, rel Y U → d U = 3)
    (hRelPartial : ∀ Y ∈ sY, ∀ U, rel Y U → 2 ≤ a Y ∧ a Y ≤ 4)
    (hRelCard : ∀ Y ∈ sY, (sU.filter (rel Y)).card ≤ 330)
    (nonclean : ℕ)
    (hCap : nonclean ≤ 3)
    (hForces : ∀ U ∈ sU, d U = 3 → (∀ Y ∈ sY, ¬ rel Y U) → 5 ≤ nonclean) :
    False := by
  -- Step 1: forced values (same omega derivation as Erdos827Cycles.tight_deficit_boundary)
  have hT : T = 5088 := by omega
  have hQ : Q = 4934 := by omega
  have hP154 : P = 154 := by omega
  have hH0 : H = 0 := by omega
  have hWlo : 16162 ≤ W := by omega
  have hWhi : W ≤ 16170 := by omega
  have h5D2W : 5 * Delta ≤ 2 * W + 16 := by omega
  -- Step 2: at most 5 partial five-sets
  have h5D2Wz : 5 * (Delta : ℤ) - 2 * (W : ℤ) ≤ 16 := by omega
  have hpartialZ : ((sY.filter (fun Y => 2 ≤ a Y ∧ a Y ≤ 4)).card : ℤ) ≤ 5 :=
    card_partial_le sY a (Delta : ℤ) (W : ℤ) hDelta hWY haY h5D2Wz
  have hpartial : (sY.filter (fun Y => 2 ≤ a Y ∧ a Y ≤ 4)).card ≤ 5 := by
    exact_mod_cast hpartialZ
  -- Step 3: at least 4180 degree-3 triples
  have hd3 : ((sU.filter (fun U => d U = 3)).card : ℤ) ≥ 4180 := by
    have hgen := card_degree_three_ge sU d (Q : ℤ) (W : ℤ) hWU hsumU hsU
    have hQz : (Q : ℤ) = 4934 := by exact_mod_cast hQ
    have hWhiZ : (W : ℤ) ≤ 16170 := by exact_mod_cast hWhi
    omega
  have hd3n : (sU.filter (fun U => d U = 3)).card ≥ 4180 := by exact_mod_cast hd3
  -- Step 4: affected ≤ 1650, so ≥ 2530 unaffected degree-3 triples exist
  have haff : (sU.filter (fun U => d U = 3 ∧ ∃ Y ∈ sY, rel Y U)).card ≤ 1650 := by
    have hA1 := affected_le sY sU a d rel hRel3 hRelPartial hRelCard
    have hA2 := rel_sum_le sY sU a d rel hRelPartial hRelCard hpartial
    omega
  have hunaff : (sU.filter (fun U => d U = 3 ∧ ∀ Y ∈ sY, ¬ rel Y U)).card ≥ 2530 := by
    have hsplit : (sU.filter (fun U => d U = 3)).card
        ≤ (sU.filter (fun U => d U = 3 ∧ ∃ Y ∈ sY, rel Y U)).card
          + (sU.filter (fun U => d U = 3 ∧ ∀ Y ∈ sY, ¬ rel Y U)).card := by
      calc (sU.filter (fun U => d U = 3)).card
          = ∑ U ∈ sU, if d U = 3 then (1 : ℕ) else 0 := by
            rw [sum_ite_card_mul_nat sU (fun U => d U = 3) 1, Nat.mul_one]
        _ ≤ ∑ U ∈ sU, ((if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0)
              + (if d U = 3 ∧ ∀ Y ∈ sY, ¬ rel Y U then (1 : ℕ) else 0)) :=
            Finset.sum_le_sum (fun U _ => by
              by_cases h : d U = 3
              · by_cases hc : ∃ Y ∈ sY, rel Y U
                · have h1 : (if d U = 3 then (1 : ℕ) else 0) = 1 := if_pos h
                  have h2 : (if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0) = 1 :=
                    if_pos ⟨h, hc⟩
                  omega
                · have h1 : (if d U = 3 then (1 : ℕ) else 0) = 1 := if_pos h
                  have h2 : (if d U = 3 ∧ ∃ Y ∈ sY, rel Y U then (1 : ℕ) else 0) = 0 :=
                    if_neg fun hand => hc hand.2
                  have huniv : ∀ Y ∈ sY, ¬ rel Y U := fun Y hY hrel => hc ⟨Y, hY, hrel⟩
                  have h3 : (if d U = 3 ∧ ∀ Y ∈ sY, ¬ rel Y U then (1 : ℕ) else 0) = 1 :=
                    if_pos ⟨h, huniv⟩
                  omega
              · have h1 : (if d U = 3 then (1 : ℕ) else 0) = 0 := if_neg h
                omega)
        _ = (sU.filter (fun U => d U = 3 ∧ ∃ Y ∈ sY, rel Y U)).card
            + (sU.filter (fun U => d U = 3 ∧ ∀ Y ∈ sY, ¬ rel Y U)).card := by
          rw [Finset.sum_add_distrib, sum_ite_card_mul_nat, sum_ite_card_mul_nat,
            Nat.mul_one, Nat.mul_one]
    omega
  -- Step 5: the forcing interface kills it against the cap of 3
  have hpos : 0 < (sU.filter (fun U => d U = 3 ∧ ∀ Y ∈ sY, ¬ rel Y U)).card := by omega
  obtain ⟨U, hU⟩ := Finset.card_pos.1 hpos
  have hUin : U ∈ sU := (Finset.mem_filter.1 hU).1
  have hU3 : d U = 3 := (Finset.mem_filter.1 hU).2.1
  have hunaffU : ∀ Y ∈ sY, ¬ rel Y U := (Finset.mem_filter.1 hU).2.2
  have h5le : 5 ≤ nonclean := hForces U hUin hU3 hunaffU
  omega

#print axioms Erdos827Boundary12468.choose_two_ge
#print axioms Erdos827Boundary12468.pred_two_le_of_ge_four
#print axioms Erdos827Boundary12468.card_partial_le
#print axioms Erdos827Boundary12468.card_degree_three_ge
#print axioms Erdos827Boundary12468.affected_le
#print axioms Erdos827Boundary12468.rel_sum_le
#print axioms Erdos827Boundary12468.exclude_12468

end Erdos827Boundary12468
