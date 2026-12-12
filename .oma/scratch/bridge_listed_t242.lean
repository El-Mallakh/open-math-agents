import Mathlib

/-!
# List-shaped weak duality (t242) - assembly + the pieces the instantiation needs

t240 established the obstacle precisely: `weak_duality_independent` states its
node hypothesis with a Finset-filter sum, and Finset sums over the emitted
certificate data do not reduce in the kernel. The emitters (ratInc / bigInc)
produce per-node LISTS of (edgeIdx, value) pairs, so this file is the List-shaped
side of the bridge.

PROVEN here:
  map_sum_congr      - pointwise-equal maps have equal sums (the consistency rewrite)
  sum_map_append     - the used-budget sum splits over append
  sum_nonneg_getD    - a list of rationals all of whose indexed entries are
                       nonnegative has nonnegative sum
  incSum_rewrite     - a node's emitted sum equals the sum of the global dual
                       values at its edge indices (this is what makes the
                       emitted certificate readable as "sum of Y at incidence")
  weak_duality_listed- the assembly: node certificate over the emitted lists +
                       the mass bound => the bound.

ATTEMPTED AND DIAGNOSED (not proven): the counting step `listed_mass`
(disjoint incidence lists => summed node bounds <= Y.sum) by induction on S
carrying the invariant  sum <= Y.sum - (values of the indices used so far).
It fails at the NIL case: there `used` is unconstrained, so the goal
`0 <= Y.sum - (used.map f).sum` is not derivable. Strengthening the invariant
with `(used.map f).sum <= Y.sum` is circular (that is the subset property being
proved). The right route is the abstract Finset one: the incidence indices form
pairwise-disjoint subsets of `Finset.range Y.length`, so
`sum_i sum_{k in K_i} f k <= sum_{k in range} f k = Y.sum` by
`Finset.sum_le_sum_of_subset_of_nonneg` plus `sum_{k < Y.length} Y.getD k 0 = Y.sum`
- no kernel computation, which is exactly what t240 showed is needed.
-/

namespace OMA.A254576BridgeListed

private lemma map_sum_congr {l : List (ℕ × ℚ)} {f g : ℕ × ℚ → ℚ}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a List.mem_cons_self]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma sum_map_append (Y : List ℚ) (l₁ l₂ : List ℕ) :
    ((l₁ ++ l₂).map (fun k => Y.getD k 0)).sum
      = (l₁.map (fun k => Y.getD k 0)).sum + (l₂.map (fun k => Y.getD k 0)).sum := by
  rw [List.map_append, List.sum_append]

/-- a list whose indexed entries are all nonnegative has nonnegative sum -/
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

/-- node sums rewritten as sums of the global dual values at the incidence
indices (the consistency step the instantiation needs) -/
lemma incSum_rewrite (inc : ℕ → List (ℕ × ℚ)) (Y : List ℚ) (S : List ℕ)
    (hcons : ∀ i ∈ S, ∀ kv ∈ inc i, kv.2 = Y.getD kv.1 0) :
    (S.map (fun i => ((inc i).map Prod.snd).sum)).sum
      = (S.map (fun i => ((inc i).map (fun kv => Y.getD kv.1 0)).sum)).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : ((inc i).map Prod.snd).sum
          = ((inc i).map (fun kv => Y.getD kv.1 0)).sum :=
        map_sum_congr (fun kv hkv => hcons i List.mem_cons_self kv hkv)
      rw [hi]
      rw [ih (fun j hj kv hkv => hcons j (List.mem_cons_of_mem i hj) kv hkv)]

private lemma map_sum_le (W z : ℕ → ℚ) (S : List ℕ) (inc : ℕ → List (ℕ × ℚ))
    (hnode : ∀ i ∈ S, W i ≤ ((inc i).map Prod.snd).sum + z i) :
    (S.map W).sum ≤ (S.map (fun i => ((inc i).map Prod.snd).sum + z i)).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : W i ≤ ((inc i).map Prod.snd).sum + z i := hnode i List.mem_cons_self
      have hrest : (S'.map W).sum
          ≤ (S'.map (fun j => ((inc j).map Prod.snd).sum + z j)).sum :=
        ih (fun j hj => hnode j (List.mem_cons_of_mem i hj))
      linarith

/-- LIST-SHAPED ASSEMBLY: node certificate over the emitted incidence lists plus
the mass bound gives the bound. The mass bound is the counting step (see the
module docstring for the route). -/
theorem weak_duality_listed (W z : ℕ → ℚ) (S : List ℕ) (inc : ℕ → List (ℕ × ℚ))
    (B : ℚ)
    (hnode : ∀ i ∈ S, W i ≤ ((inc i).map Prod.snd).sum + z i)
    (hmass : (S.map (fun i => ((inc i).map Prod.snd).sum + z i)).sum ≤ B) :
    (S.map W).sum ≤ B := by
  linarith [map_sum_le W z S inc hnode]

end OMA.A254576BridgeListed
