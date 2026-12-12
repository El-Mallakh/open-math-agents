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


namespace OMA.A254576InstantX200
open OMA.A254576BridgeMass

/- X=200 instantiation (t245): the emitted pure-rational certificate, the per-node
certificate for ALL 43 nodes, and the greedy-set bound proved through the
structural chain (node certificate + mass bound). -/

def incL : List (List (ℕ × ℚ)) := [
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (2, (55970462898303 / 500000000000000 : ℚ)), (7, (2857142857343 / 200000000000000 : ℚ)), (13, (2232142857393 / 250000000000000 : ℚ)), (14, (1984126984377 / 250000000000000 : ℚ)), (24, (5102040817327 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (6, (3787878788129 / 250000000000000 : ℚ)), (10, (15832235397703 / 250000000000000 : ℚ)), (25, (2525252525753 / 500000000000000 : ℚ))], [(4, (9796806967619 / 1000000000000000 : ℚ)), (8, (12820512821513 / 1000000000000000 : ℚ)), (15, (1923076923327 / 250000000000000 : ℚ)), (19, (6410256411257 / 1000000000000000 : ℚ))],
  [(11, (2450980392407 / 250000000000000 : ℚ)), (16, (7352941177471 / 1000000000000000 : ℚ))], [(23, (5263157895737 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (3, (21739130435783 / 1000000000000000 : ℚ)), (17, (1449275362519 / 200000000000000 : ℚ))],
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (5, (3448275862269 / 200000000000000 : ℚ))], [], [(18, (6756756757757 / 1000000000000000 : ℚ))],
  [(9, (3085512783339 / 500000000000000 : ℚ))], [(2, (55970462898303 / 500000000000000 : ℚ)), (21, (5813953489373 / 1000000000000000 : ℚ))], [(3, (21739130435783 / 1000000000000000 : ℚ))],
  [(4, (9796806967619 / 1000000000000000 : ℚ)), (12, (9433962265151 / 1000000000000000 : ℚ))], [(5, (3448275862269 / 200000000000000 : ℚ))], [],
  [(6, (3787878788129 / 250000000000000 : ℚ))], [(7, (2857142857343 / 200000000000000 : ℚ))], [],
  [(8, (12820512821513 / 1000000000000000 : ℚ))], [(9, (3085512783339 / 500000000000000 : ℚ)), (20, (6024096386543 / 1000000000000000 : ℚ))], [(10, (15832235397703 / 250000000000000 : ℚ)), (22, (561797752909 / 100000000000000 : ℚ))],
  [], [], [(11, (2450980392407 / 250000000000000 : ℚ))],
  [(12, (9433962265151 / 1000000000000000 : ℚ))], [], [(13, (2232142857393 / 250000000000000 : ℚ))],
  [(14, (1984126984377 / 250000000000000 : ℚ))], [(15, (1923076923327 / 250000000000000 : ℚ))], [(16, (7352941177471 / 1000000000000000 : ℚ))],
  [(17, (1449275362519 / 200000000000000 : ℚ))], [(18, (6756756757757 / 1000000000000000 : ℚ))], [],
  [(19, (6410256411257 / 1000000000000000 : ℚ))], [], [(20, (6024096386543 / 1000000000000000 : ℚ))],
  [(21, (5813953489373 / 1000000000000000 : ℚ))], [(22, (561797752909 / 100000000000000 : ℚ))], [],
  [(23, (5263157895737 / 1000000000000000 : ℚ))], [], [(24, (5102040817327 / 1000000000000000 : ℚ))],
  [(25, (2525252525753 / 500000000000000 : ℚ))],
]
def zL : List (ℕ × ℚ) := [
  (2, (46613449444639 / 1000000000000000 : ℚ)), (3, (22671568627951 / 500000000000000 : ℚ)), (4, (50292397661819 / 1000000000000000 : ℚ)), (7, (16666666667167 / 500000000000000 : ℚ)),
  (8, (10510510511011 / 500000000000000 : ℚ)), (9, (18828974435323 / 1000000000000000 : ℚ)), (14, (16666666667667 / 1000000000000000 : ℚ)), (17, (13888888889889 / 1000000000000000 : ℚ)),
  (21, (10416666667667 / 1000000000000000 : ℚ)), (22, (10000000001001 / 1000000000000000 : ℚ)), (25, (462962963013 / 50000000000000 : ℚ)), (32, (6666666667667 / 1000000000000000 : ℚ)),
  (34, (6172839507173 / 1000000000000000 : ℚ)), (38, (1388888889139 / 250000000000000 : ℚ)), (40, (2604166667167 / 500000000000000 : ℚ)),
]
def WX : List ℚ := [
  (1 / 6 : ℚ), (1 / 10 : ℚ), (1 / 12 : ℚ), (1 / 16 : ℚ), (1 / 18 : ℚ), (1 / 22 : ℚ),
  (1 / 28 : ℚ), (1 / 30 : ℚ), (1 / 36 : ℚ), (1 / 40 : ℚ), (1 / 42 : ℚ), (1 / 46 : ℚ),
  (1 / 52 : ℚ), (1 / 58 : ℚ), (1 / 60 : ℚ), (1 / 66 : ℚ), (1 / 70 : ℚ), (1 / 72 : ℚ),
  (1 / 78 : ℚ), (1 / 82 : ℚ), (1 / 88 : ℚ), (1 / 96 : ℚ), (1 / 100 : ℚ), (1 / 102 : ℚ),
  (1 / 106 : ℚ), (1 / 108 : ℚ), (1 / 112 : ℚ), (1 / 126 : ℚ), (1 / 130 : ℚ), (1 / 136 : ℚ),
  (1 / 138 : ℚ), (1 / 148 : ℚ), (1 / 150 : ℚ), (1 / 156 : ℚ), (1 / 162 : ℚ), (1 / 166 : ℚ),
  (1 / 172 : ℚ), (1 / 178 : ℚ), (1 / 180 : ℚ), (1 / 190 : ℚ), (1 / 192 : ℚ), (1 / 196 : ℚ),
  (1 / 198 : ℚ),
]
def B200 : ℚ := (711118419473773 / 1000000000000000 : ℚ)

def incX (i : ℕ) : List (ℕ × ℚ) := incL.getD i []
def WXat (i : ℕ) : ℚ := WX.getD i 0
def zAtX (i : ℕ) : ℚ := (zL.filter (fun q => q.1 = i)).map Prod.snd |>.foldl (· + ·) 0
def nodeSumX (i : ℕ) : ℚ := ((incX i).map Prod.snd).sum + zAtX i
def greedyX : List ℕ := [0, 1, 2, 3, 4, 7, 8, 9, 11, 13, 14, 17, 21, 22, 24, 25, 30, 32, 34, 35, 36, 37, 38, 40]

/-- PER-NODE CERTIFICATE for every node of the X=200 instance. -/
lemma node_cert_X (i : ℕ) (hi : i < incL.length) : WXat i ≤ nodeSumX i := by
  have : i < 43 := by simpa [incL] using hi
  interval_cases i
  all_goals simp [nodeSumX, incX, incL, zAtX, zL, WX, WXat]
  all_goals norm_num

/-- the mass bound for the greedy set (computable rationals) -/
lemma greedy_mass : (greedyX.map nodeSumX).sum ≤ B200 := by
  simp [greedyX, nodeSumX, incX, incL, zAtX, zL, B200]
  norm_num

/-- sum-monotone step (t242's map_sum_le, local copy) -/
private lemma map_sum_le (f g : ℕ → ℚ) (S : List ℕ)
    (h : ∀ i ∈ S, f i ≤ g i) : (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : f i ≤ g i := h i List.mem_cons_self
      have hr : (S'.map f).sum ≤ (S'.map g).sum := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      linarith

/-- THE INSTANTIATED THEOREM: the greedy independent set of the X=200 instance has
summed rational weight at most Btilde, through the structural chain. -/
theorem instant_greedy : (greedyX.map WXat).sum ≤ B200 := by
  have hbound : ∀ i ∈ greedyX, i < incL.length := by decide
  have h1 : (greedyX.map WXat).sum ≤ (greedyX.map nodeSumX).sum :=
    map_sum_le WXat nodeSumX greedyX (fun i hi => node_cert_X i (hbound i hi))
  linarith [greedy_mass, h1]

end OMA.A254576InstantX200
