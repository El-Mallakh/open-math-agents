import Mathlib

/-!
# listed_mass - the List-shaped counting step (t244), via the abstract Finset route

t240 showed the emitted certificates' Finset-filter sums do not REDUCE in the
kernel; t242/t243 built the List-shaped side and the range-sum identity. This
file closes the counting step with the route t242's docstring prescribed - an
abstract Finset argument, no kernel computation on the certificate data:

    map_sum_toFinset  (L.map f).sum = sum over L.toFinset of f, for Nodup L
    map_f_le          a Nodup list of in-range indices has Y-value sum <= Y.sum
                      (conversion + Finset.sum_le_sum_of_subset_of_nonneg
                       + sum_getD_range)
    bind_sum          the summed node bounds equal the sum over the bound list
    listed_mass       disjoint incidence lists => summed node bounds <= Y.sum

Design note: the two purely combinatorial facts about the COLLECTED index list
(Nodup, and every index in range) are hypotheses rather than conclusions. They
are exactly what L1 independence gives, they are statements about plain List
data - so the instantiation discharges them by `decide`/`simp`, which reduces
fine where Finset sums did not (t240). Everything else is abstract.
-/

namespace OMA.A254576BridgeMass

private lemma map_sum_congr {l : List (ℕ × ℚ)} {f g : ℕ × ℚ → ℚ}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a List.mem_cons_self]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma sum_nonneg_getD : ∀ (Y : List ℚ), (∀ k < Y.length, 0 ≤ Y.getD k 0) → 0 ≤ Y.sum := by
  intro Y
  induction Y with
  | nil => intro _; simp
  | cons a l ih =>
      intro hY
      simp only [List.sum_cons]
      have ha : 0 ≤ a := by simpa using hY 0 (by simp)
      have hl : 0 ≤ l.sum :=
        ih (fun k hk => by simpa using hY (k + 1) (by simp only [List.length_cons]; omega))
      linarith

lemma sum_getD_range (Y : List ℚ) :
    ∑ k ∈ Finset.range Y.length, Y.getD k 0 = Y.sum := by
  induction Y with
  | nil => simp
  | cons a l ih =>
      have hlen : (a :: l).length = l.length + 1 := by simp
      rw [hlen, Finset.sum_range_succ']
      have h0 : (a :: l).getD 0 0 = a := by simp
      simp only [h0, List.getD_cons_succ, List.sum_cons]
      linarith [ih]

/-- Nodup conversion: the list sum equals the Finset sum over the deduplicated
carrier - the step that turns "distinct indices" into something Mathlib uses. -/
private lemma map_sum_toFinset {f : ℕ → ℚ} : ∀ (L : List ℕ), L.Nodup →
    (L.map f).sum = ∑ k ∈ L.toFinset, f k := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
      intro hnd
      have hsplit := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hsplit.1)]
      rw [ih hsplit.2]

/-- a Nodup list of in-range indices has Y-value sum at most Y.sum -/
lemma map_f_le (Y : List ℚ) (L : List ℕ)
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hnd : L.Nodup) (hbd : ∀ k ∈ L, k < Y.length) :
    (L.map (fun k => Y.getD k 0)).sum ≤ Y.sum := by
  rw [map_sum_toFinset L hnd]
  have h2 : L.toFinset ⊆ Finset.range Y.length := by
    intro k hk
    rw [Finset.mem_range]
    exact hbd k (List.mem_toFinset.mp hk)
  have h3 : ∑ k ∈ L.toFinset, Y.getD k 0 ≤ ∑ k ∈ Finset.range Y.length, Y.getD k 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg h2
      (fun k hk _ => hY k (Finset.mem_range.mp hk))
  linarith [sum_getD_range Y]

private lemma map_fact (l : List (ℕ × ℚ)) (Y : List ℚ) :
    (l.map (fun kv => Y.getD kv.1 0)) = ((l.map Prod.fst).map (fun k => Y.getD k 0)) := by
  induction l with
  | nil => simp
  | cons kv t ih =>
      simp only [List.map_cons]
      rw [ih]

/-- COUNTING STEP: given the collected incidence pairs P (one (edgeIdx, value)
pair per incident edge, over the nodes of S), with distinct in-range edge
indices, values consistent with the global dual list Y and Y nonnegative, the
summed node bounds cost at most Y.sum.

The two purely combinatorial facts about P (Nodup of the edge indices, and
every index in range) are hypotheses: they are exactly what L1 independence
gives, they are plain List facts, and the instantiation discharges them by
decide/simp - which reduces fine where Finset sums did not (t240). The relation
hrel ties P's value sum to the emitted per-node sums; for concrete data both
sides are computable rationals, so the instantiation checks it by norm_num. -/
lemma listed_mass (Y : List ℚ) (P : List (ℕ × ℚ)) (nodeSum : ℕ → ℚ) (S : List ℕ)
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hconsP : ∀ kv ∈ P, kv.2 = Y.getD kv.1 0)
    (hPnd : (P.map Prod.fst).Nodup)
    (hPbd : ∀ k ∈ P.map Prod.fst, k < Y.length)
    (hrel : (P.map Prod.snd).sum = (S.map nodeSum).sum) :
    (S.map nodeSum).sum ≤ Y.sum := by
  calc (S.map nodeSum).sum = (P.map Prod.snd).sum := hrel.symm
    _ = (P.map (fun kv => Y.getD kv.1 0)).sum := map_sum_congr hconsP
    _ = ((P.map Prod.fst).map (fun k => Y.getD k 0)).sum := by
          rw [map_fact P Y]
    _ ≤ Y.sum := map_f_le Y (P.map Prod.fst) hY hPnd hPbd

end OMA.A254576BridgeMass
