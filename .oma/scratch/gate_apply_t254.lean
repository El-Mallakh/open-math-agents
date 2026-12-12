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


namespace OMA.A254576InstantX200b
open OMA.A254576BridgeMass
/- X=200 instantiation, MERGED form (t246/t247): node duals folded into the dual list
as virtual indices (edge duals 0..E-1, then node duals at E+zpos), so each node's
incidence list carries its own z-entry and listed_mass covers edge AND node mass at
once - the z-side budget lemma is not needed. t247 fixes: node_cert_M dropped (its
43-case interval_cases timed out on the enlarged lists and instant_all does not need
it), the sum-monotonicity step hoisted into a standalone lemma (the t242
induction-in-context trap), and the pair consistency moved into a hypothesis of the
theorem, where it belongs with hPnd/hPbd/hrel. -/
def D200 : List ℚ := [
  (16469038209169 / 1000000000000000 : ℚ), (18472906404941 / 1000000000000000 : ℚ), (55970462898303 / 500000000000000 : ℚ), (21739130435783 / 1000000000000000 : ℚ), (9796806967619 / 1000000000000000 : ℚ), (3448275862269 / 200000000000000 : ℚ),
  (3787878788129 / 250000000000000 : ℚ), (2857142857343 / 200000000000000 : ℚ), (12820512821513 / 1000000000000000 : ℚ), (3085512783339 / 500000000000000 : ℚ), (15832235397703 / 250000000000000 : ℚ), (2450980392407 / 250000000000000 : ℚ),
  (9433962265151 / 1000000000000000 : ℚ), (2232142857393 / 250000000000000 : ℚ), (1984126984377 / 250000000000000 : ℚ), (1923076923327 / 250000000000000 : ℚ), (7352941177471 / 1000000000000000 : ℚ), (1449275362519 / 200000000000000 : ℚ),
  (6756756757757 / 1000000000000000 : ℚ), (6410256411257 / 1000000000000000 : ℚ), (6024096386543 / 1000000000000000 : ℚ), (5813953489373 / 1000000000000000 : ℚ), (561797752909 / 100000000000000 : ℚ), (5263157895737 / 1000000000000000 : ℚ),
  (5102040817327 / 1000000000000000 : ℚ), (2525252525753 / 500000000000000 : ℚ), (46613449444639 / 1000000000000000 : ℚ), (22671568627951 / 500000000000000 : ℚ), (50292397661819 / 1000000000000000 : ℚ), (16666666667167 / 500000000000000 : ℚ),
  (10510510511011 / 500000000000000 : ℚ), (18828974435323 / 1000000000000000 : ℚ), (16666666667667 / 1000000000000000 : ℚ), (13888888889889 / 1000000000000000 : ℚ), (10416666667667 / 1000000000000000 : ℚ), (10000000001001 / 1000000000000000 : ℚ),
  (462962963013 / 50000000000000 : ℚ), (6666666667667 / 1000000000000000 : ℚ), (6172839507173 / 1000000000000000 : ℚ), (1388888889139 / 250000000000000 : ℚ), (2604166667167 / 500000000000000 : ℚ),
]
def incM : List (List (ℕ × ℚ)) := [
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (2, (55970462898303 / 500000000000000 : ℚ)), (7, (2857142857343 / 200000000000000 : ℚ)), (13, (2232142857393 / 250000000000000 : ℚ)), (14, (1984126984377 / 250000000000000 : ℚ)), (24, (5102040817327 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (6, (3787878788129 / 250000000000000 : ℚ)), (10, (15832235397703 / 250000000000000 : ℚ)), (25, (2525252525753 / 500000000000000 : ℚ))], [(4, (9796806967619 / 1000000000000000 : ℚ)), (8, (12820512821513 / 1000000000000000 : ℚ)), (15, (1923076923327 / 250000000000000 : ℚ)), (19, (6410256411257 / 1000000000000000 : ℚ)), (26, (46613449444639 / 1000000000000000 : ℚ))],
  [(11, (2450980392407 / 250000000000000 : ℚ)), (16, (7352941177471 / 1000000000000000 : ℚ)), (27, (22671568627951 / 500000000000000 : ℚ))], [(23, (5263157895737 / 1000000000000000 : ℚ)), (28, (50292397661819 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (3, (21739130435783 / 1000000000000000 : ℚ)), (17, (1449275362519 / 200000000000000 : ℚ))],
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (5, (3448275862269 / 200000000000000 : ℚ))], [(29, (16666666667167 / 500000000000000 : ℚ))], [(18, (6756756757757 / 1000000000000000 : ℚ)), (30, (10510510511011 / 500000000000000 : ℚ))],
  [(9, (3085512783339 / 500000000000000 : ℚ)), (31, (18828974435323 / 1000000000000000 : ℚ))], [(2, (55970462898303 / 500000000000000 : ℚ)), (21, (5813953489373 / 1000000000000000 : ℚ))], [(3, (21739130435783 / 1000000000000000 : ℚ))],
  [(4, (9796806967619 / 1000000000000000 : ℚ)), (12, (9433962265151 / 1000000000000000 : ℚ))], [(5, (3448275862269 / 200000000000000 : ℚ))], [(32, (16666666667667 / 1000000000000000 : ℚ))],
  [(6, (3787878788129 / 250000000000000 : ℚ))], [(7, (2857142857343 / 200000000000000 : ℚ))], [(33, (13888888889889 / 1000000000000000 : ℚ))],
  [(8, (12820512821513 / 1000000000000000 : ℚ))], [(9, (3085512783339 / 500000000000000 : ℚ)), (20, (6024096386543 / 1000000000000000 : ℚ))], [(10, (15832235397703 / 250000000000000 : ℚ)), (22, (561797752909 / 100000000000000 : ℚ))],
  [(34, (10416666667667 / 1000000000000000 : ℚ))], [(35, (10000000001001 / 1000000000000000 : ℚ))], [(11, (2450980392407 / 250000000000000 : ℚ))],
  [(12, (9433962265151 / 1000000000000000 : ℚ))], [(36, (462962963013 / 50000000000000 : ℚ))], [(13, (2232142857393 / 250000000000000 : ℚ))],
  [(14, (1984126984377 / 250000000000000 : ℚ))], [(15, (1923076923327 / 250000000000000 : ℚ))], [(16, (7352941177471 / 1000000000000000 : ℚ))],
  [(17, (1449275362519 / 200000000000000 : ℚ))], [(18, (6756756757757 / 1000000000000000 : ℚ))], [(37, (6666666667667 / 1000000000000000 : ℚ))],
  [(19, (6410256411257 / 1000000000000000 : ℚ))], [(38, (6172839507173 / 1000000000000000 : ℚ))], [(20, (6024096386543 / 1000000000000000 : ℚ))],
  [(21, (5813953489373 / 1000000000000000 : ℚ))], [(22, (561797752909 / 100000000000000 : ℚ))], [(39, (1388888889139 / 250000000000000 : ℚ))],
  [(23, (5263157895737 / 1000000000000000 : ℚ))], [(40, (2604166667167 / 500000000000000 : ℚ))], [(24, (5102040817327 / 1000000000000000 : ℚ))],
  [(25, (2525252525753 / 500000000000000 : ℚ))],
]
def WX2 : List ℚ := [
  (1 / 6 : ℚ), (1 / 10 : ℚ), (1 / 12 : ℚ), (1 / 16 : ℚ), (1 / 18 : ℚ), (1 / 22 : ℚ),
  (1 / 28 : ℚ), (1 / 30 : ℚ), (1 / 36 : ℚ), (1 / 40 : ℚ), (1 / 42 : ℚ), (1 / 46 : ℚ),
  (1 / 52 : ℚ), (1 / 58 : ℚ), (1 / 60 : ℚ), (1 / 66 : ℚ), (1 / 70 : ℚ), (1 / 72 : ℚ),
  (1 / 78 : ℚ), (1 / 82 : ℚ), (1 / 88 : ℚ), (1 / 96 : ℚ), (1 / 100 : ℚ), (1 / 102 : ℚ),
  (1 / 106 : ℚ), (1 / 108 : ℚ), (1 / 112 : ℚ), (1 / 126 : ℚ), (1 / 130 : ℚ), (1 / 136 : ℚ),
  (1 / 138 : ℚ), (1 / 148 : ℚ), (1 / 150 : ℚ), (1 / 156 : ℚ), (1 / 162 : ℚ), (1 / 166 : ℚ),
  (1 / 172 : ℚ), (1 / 178 : ℚ), (1 / 180 : ℚ), (1 / 190 : ℚ), (1 / 192 : ℚ), (1 / 196 : ℚ),
  (1 / 198 : ℚ),
]
def B200b : ℚ := (711118419473773 / 1000000000000000 : ℚ)
def incMAt (i : ℕ) : List (ℕ × ℚ) := incM.getD i []
def WX2at (i : ℕ) : ℚ := WX2.getD i 0
def nodeSumM (i : ℕ) : ℚ := ((incMAt i).map Prod.snd).sum
lemma Dnonneg : ∀ k < D200.length, 0 ≤ D200.getD k 0 := by
  intro k hk
  have : k < 41 := by simpa [D200] using hk
  interval_cases k
  all_goals simp [D200]
  all_goals norm_num
lemma Dsum : D200.sum = B200b := by
  simp [D200, B200b]
  norm_num
/-- sum-monotonicity, hoisted standalone (t247): no hypothesis mentioning S in scope,
so the induction cannot pick one up. -/
lemma map_sum_le2 (f g : ℕ → ℚ) (S : List ℕ) (h : ∀ i ∈ S, f i ≤ g i) :
    (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : f i ≤ g i := h i List.mem_cons_self
      have hr := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      linarith
/-- THE GENERAL INSTANTIATED THEOREM at X=200. For any node list S with a collected
pair list P such that: P's pairs come from the nodes of S (hPmem), P's value sum is
the summed node bounds (hrel), P's values are the duals at their indices (hconsP),
the edge indices in P are DISTINCT (hPnd - this is exactly L1 independence over the
emitted edge list) and in range (hPbd), and every node's weight is covered by its
merged incidence sum (hnode) - the summed weights are at most Btilde. -/
theorem instant_all (S : List ℕ) (P : List (ℕ × ℚ)) (nodeSum : ℕ → ℚ)
    (hPmem : ∀ kv ∈ P, ∃ i ∈ S, kv ∈ incMAt i)
    (hrel : (P.map Prod.snd).sum = (S.map nodeSum).sum)
    (hconsP : ∀ kv ∈ P, kv.2 = D200.getD kv.1 0)
    (hPnd : (P.map Prod.fst).Nodup)
    (hPbd : ∀ k ∈ P.map Prod.fst, k < D200.length)
    (hnode : ∀ i ∈ S, WX2at i ≤ nodeSum i) :
    (S.map WX2at).sum ≤ B200b := by
  have h1 : (S.map WX2at).sum ≤ (S.map nodeSum).sum :=
    map_sum_le2 WX2at nodeSum S hnode
  have h2 : (S.map nodeSum).sum ≤ D200.sum :=
    listed_mass D200 P nodeSum S Dnonneg hconsP hPnd hPbd hrel
  linarith [Dsum, h1, h2]
end OMA.A254576InstantX200b



namespace OMA.A254576CertSoundT248
/- INSTANCE SOUNDNESS (t248): before the emitted X=200 certificate can kill a leaf,
the data itself must say what it claims. These lemmas certify it on the concrete
lists: every node index names a prime >= 7, every emitted edge is a genuine
divisibility r | s-1 between the primes it names, and there are no self-loops.
(Completeness of the edge list is NOT needed: the L1 argument only uses that an
edge implies divisibility.) t248b: norm_num rather than decide (recursion depth on
43 primality checks) and getD rather than a dependent get (free variables). -/

def PX : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
def E200 : List (ℕ × ℕ) := [(1, 5), (0, 6), (0, 10), (5, 11), (2, 12), (6, 13), (1, 15), (0, 16), (2, 18), (9, 19), (1, 20), (3, 23), (12, 24), (0, 26), (0, 27), (2, 28), (3, 29), (5, 30), (8, 31), (2, 33), (19, 35), (10, 36), (20, 37), (4, 39), (0, 41), (1, 42)]

set_option maxRecDepth 4000 in
lemma node_prime (i : ℕ) (hi : i < PX.length) : Nat.Prime (PX.getD i 0) := by
  have : i < 43 := by simpa [PX] using hi
  interval_cases i
  all_goals simp [PX]
  all_goals norm_num

set_option maxRecDepth 4000 in
lemma node_ge7 (i : ℕ) (hi : i < PX.length) : 7 ≤ PX.getD i 0 := by
  have : i < 43 := by simpa [PX] using hi
  interval_cases i
  all_goals simp [PX]
  all_goals norm_num

set_option maxRecDepth 4000 in
/-- every emitted edge is a genuine divisibility between the primes it names -/
lemma edge_dvd (k : ℕ) (hk : k < E200.length) :
    PX.getD ((E200.getD k (0, 0))).1 0 ∣ PX.getD ((E200.getD k (0, 0))).2 0 - 1 := by
  have : k < 26 := by simpa [E200] using hk
  interval_cases k
  all_goals simp [E200, PX]
  all_goals norm_num

/-- no self-loops in the conflict graph -/
lemma edge_ne (k : ℕ) (hk : k < E200.length) :
    (E200.getD k (0, 0)).1 ≠ (E200.getD k (0, 0)).2 := by
  have : k < 26 := by simpa [E200] using hk
  interval_cases k
  all_goals simp [E200]
  all_goals norm_num

end OMA.A254576CertSoundT248


namespace OMA.A254576ApplyT249
open OMA.A254576InstantX200b
/- APPLICATION-SITE ASSEMBLY (t249): instant_all wants hPnd, the Nodup of the
collected edge indices. This file is the assembly step from the combinatorial fact
L1 independence gives - no edge is shared by two distinct nodes of S - to that
Nodup, over an arbitrary node list S. (List.bind/List.join do not exist in this
toolchain, so the collector is a foldr with append.) -/

def collectM (S : List ℕ) : List (ℕ × ℚ) := S.foldr (fun i acc => incMAt i ++ acc) []

lemma collectM_cons (i : ℕ) (S : List ℕ) : collectM (i :: S) = incMAt i ++ collectM S := by
  simp [collectM]

/-- membership in the collected index list -/
lemma mem_collectM {k : ℕ} {S : List ℕ} :
    k ∈ (collectM S).map Prod.fst ↔ ∃ i ∈ S, k ∈ (incMAt i).map Prod.fst := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
      rw [collectM_cons, List.map_append, List.mem_append, ih]
      constructor
      · rintro (h | h)
        · exact ⟨i, List.mem_cons_self, h⟩
        · obtain ⟨j, hj, hj'⟩ := h
          exact ⟨j, List.mem_cons_of_mem i hj, hj'⟩
      · rintro ⟨j, hj, hj'⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hj'
        · exact Or.inr ⟨j, hj, hj'⟩

/-- THE ASSEMBLY: per-node Nodup plus no shared edge between distinct nodes gives
Nodup of the whole collected index list - which is exactly instant_all's hPnd. -/
lemma collect_nodup (S : List ℕ) (hSn : S.Nodup)
    (hnd : ∀ i ∈ S, ((incMAt i).map Prod.fst).Nodup)
    (hshared : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst, k₁ ≠ k₂) :
    ((collectM S).map Prod.fst).Nodup := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
    have hSn' : S'.Nodup := by
      have := List.nodup_cons.mp hSn
      exact this.2
    have hin : i ∉ S' := (List.nodup_cons.mp hSn).1
    have hih : ((collectM S').map Prod.fst).Nodup :=
      ih hSn' (fun j hj => hnd j (List.mem_cons_of_mem i hj))
        (fun j hj k hk hne k₁ hk₁ k₂ hk₂ =>
          hshared j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk) hne k₁ hk₁ k₂ hk₂)
    rw [collectM_cons, List.map_append, List.nodup_append]
    refine ⟨hnd i List.mem_cons_self, hih, ?_⟩
    intro a ha b hb
    rw [mem_collectM] at hb
    obtain ⟨j, hj, hj'⟩ := hb
    have hij : i ≠ j := fun he => hin (he ▸ hj)
    exact hshared i List.mem_cons_self j (List.mem_cons_of_mem i hj) hij a ha b hj'

end OMA.A254576ApplyT249


namespace OMA.A254576CharT250
open OMA.A254576CertSoundT248 OMA.A254576InstantX200b
/- INCIDENCE-MEMBERSHIP CHARACTERISATION (t250): the last link between the emitted
certificate data and L1 independence. 'node i lists edge k' must mean 'the emitted
edge k names i as an endpoint' - with that, pairwise_no_dvd_pred at the leaf gives
hshared, collect_nodup (t249) gives hPnd, and instant_all applies. -/

/-- THE CHARACTERISATION, as a bounded statement over the concrete lists -/
lemma incMem_char :
    ∀ i ∈ List.range 43, ∀ k ∈ List.range 26,
      (k ∈ (incMAt i).map Prod.fst ↔
        (E200.getD k (0, 0)).1 = i ∨ (E200.getD k (0, 0)).2 = i) := by
  decide

end OMA.A254576CharT250


namespace OMA.A254576SharedT251
open OMA.A254576CertSoundT248 OMA.A254576InstantX200b OMA.A254576CharT250
/- SHARED-EDGE ELIMINATION (t251): the derivation that closes the bridge. With the
incidence characterisation (t250), the edge soundness fact (t248) and the leaf's L1
hypothesis, two distinct nodes of S cannot list the same edge - an edge listed by
both names both as endpoints, hence is a divisibility between their primes,
contradicting L1. collect_nodup (t249) then yields instant_all's hPnd. -/

/-- Two DISTINCT nodes sharing an index forces a REAL edge index: the virtual
node-dual indices (26 + zpos) are node-specific, so a shared index must be an
edge. Bounded, by decide (t251: the naive "every incidence index < 26" is FALSE -
the merged lists carry virtual indices up to 40). -/
lemma sharedImpliesEdge :
    ∀ i ∈ List.range 43, ∀ j ∈ List.range 43, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst,
        k₁ = k₂ → k₁ < 26 := by
  decide

/-- convert the bounded characterisation to the implication form -/
lemma incMem_char' (i k : ℕ) (hi : i < 43) (hk : k < 26) :
    (k ∈ (incMAt i).map Prod.fst ↔
      (E200.getD k (0, 0)).1 = i ∨ (E200.getD k (0, 0)).2 = i) :=
  (incMem_char i (List.mem_range.mpr hi) k (List.mem_range.mpr hk))

/-- THE DERIVATION: L1 independence => no edge shared by two distinct nodes. -/
lemma shared_of_L1 (S : List ℕ) (hS : ∀ i ∈ S, i < 43)
    (hL1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ PX.getD i 0 ∣ PX.getD j 0 - 1)
    (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (k₁ : ℕ) (hk₁ : k₁ ∈ (incMAt i).map Prod.fst)
    (k₂ : ℕ) (hk₂ : k₂ ∈ (incMAt j).map Prod.fst) (heq : k₁ = k₂) : False := by
  rw [← heq] at hk₂
  have hk26 : k₁ < 26 :=
    sharedImpliesEdge i (List.mem_range.mpr (hS i hi)) j (List.mem_range.mpr (hS j hj))
      hne k₁ hk₁ k₁ hk₂ rfl
  have hi' : i < 43 := hS i hi
  have hj' : j < 43 := hS j hj
  have hci := (incMem_char' i k₁ hi' hk26).mp hk₁
  have hcj := (incMem_char' j k₁ hj' hk26).mp hk₂
  have hElen : E200.length = 26 := by rfl
  have hdvd : PX.getD ((E200.getD k₁ (0, 0)).1) 0 ∣ PX.getD ((E200.getD k₁ (0, 0)).2) 0 - 1 :=
    edge_dvd k₁ (by omega)
  rcases hci with h1 | h1 <;> rcases hcj with h2 | h2
  · exact absurd (h1.symm.trans h2) hne
  · exact hL1 i hi j hj hne (by rw [← h1, ← h2]; exact hdvd)
  · exact hL1 j hj i hi (Ne.symm hne) (by rw [← h2, ← h1]; exact hdvd)
  · exact absurd (h1.symm.trans h2) hne

/-- hshared, the hypothesis collect_nodup needs, assembled from L1. -/
lemma hshared_of_L1 (S : List ℕ) (hS : ∀ i ∈ S, i < 43)
    (hL1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ PX.getD i 0 ∣ PX.getD j 0 - 1) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst, k₁ ≠ k₂ := by
  intro i hi j hj hne k₁ hk₁ k₂ hk₂ heq
  exact shared_of_L1 S hS hL1 i j hi hj hne k₁ hk₁ k₂ hk₂ heq

end OMA.A254576SharedT251


namespace OMA.A254576BoundT252
open OMA.A254576BridgeMass OMA.A254576InstantX200b OMA.A254576CertSoundT248
     OMA.A254576ApplyT249 OMA.A254576CharT250 OMA.A254576SharedT251
/- APPLICATION-SITE PLUMBING (t252) and THE THEOREM IT DELIVERS:

    bound_at_X200 : every L1-independent set of node indices of the X=200 instance
                    has summed rational weight at most Btilde = 0.711118419473773.

L1-independent means: no two distinct nodes of S name primes r, s with r | s - 1,
which is exactly what pairwise_no_dvd_pred gives for the prime factors of a putative
solution. The bounded data facts are discharged by decide; the assembly is
collect_nodup + listed_mass + instant_all's chain. -/

/-- data fact: each node's incidence index list is Nodup -/
lemma nodeNodup : ∀ i ∈ List.range 43, ((incMAt i).map Prod.fst).Nodup := by
  decide

/-- data fact: every incidence index is a valid position in the merged dual list -/
lemma idxBoundAll : ∀ i ∈ List.range 43, ∀ k ∈ (incMAt i).map Prod.fst, k < 41 := by
  decide

lemma mem_collectM_pair {kv : ℕ × ℚ} {S : List ℕ} :
    kv ∈ collectM S ↔ ∃ i ∈ S, kv ∈ incMAt i := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
      simp only [collectM_cons, List.mem_append, ih]
      constructor
      · rintro (h | h)
        · exact ⟨i, List.mem_cons_self, h⟩
        · obtain ⟨j, hj, hj'⟩ := h
          exact ⟨j, List.mem_cons_of_mem i hj, hj'⟩
      · rintro ⟨j, hj, hj'⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hj'
        · exact Or.inr ⟨j, hj, hj'⟩

/-- data fact (t253): each node's incidence index list is Nodup -/
lemma nodeNodup2 : ∀ i ∈ List.range 43, ((incMAt i).map Prod.fst).Nodup := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- data fact (t253): every incidence pair's value is the merged dual at its index.
Per node by interval_cases; the membership disjunction is consumed by
List.forall-type reasoning through simp + norm_num on the concrete pairs. -/
lemma consM : ∀ i ∈ List.range 43, ∀ kv ∈ incMAt i, kv.2 = D200.getD kv.1 0 := by
  intro i hi kv hkv
  have : i < 43 := List.mem_range.mp hi
  interval_cases i
  all_goals simp [incMAt, incM] at hkv
  all_goals rcases hkv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [D200] <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- data fact (t253): the per-node certificate on the merged data. -/
lemma nodeCert2 : ∀ i ∈ List.range 43, WX2at i ≤ nodeSumM i := by
  intro i hi
  have : i < 43 := List.mem_range.mp hi
  interval_cases i
  all_goals simp [WX2at, WX2, nodeSumM, incMAt, incM, D200]
  all_goals norm_num

/-- the collected value sum equals the summed node bounds -/
lemma collectM_sum (S : List ℕ) :
    ((collectM S).map Prod.snd).sum = (S.map (fun i => ((incMAt i).map Prod.snd).sum)).sum := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
      simp only [collectM_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      linarith [ih]

/-- THE THEOREM: every L1-independent set of node indices is bounded by Btilde. -/
theorem bound_at_X200 (S : List ℕ) (hSn : S.Nodup) (hS : ∀ i ∈ S, i < 43)
    (hL1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ PX.getD i 0 ∣ PX.getD j 0 - 1)
:
    (S.map WX2at).sum ≤ B200b := by
  have h1 : (S.map WX2at).sum ≤ (S.map nodeSumM).sum :=
    map_sum_le2 WX2at nodeSumM S (fun i hi => nodeCert2 i (List.mem_range.mpr (hS i hi)))
  have hnd : ∀ i ∈ S, ((incMAt i).map Prod.fst).Nodup :=
    fun i hi => nodeNodup i (List.mem_range.mpr (hS i hi))
  have hsh : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst, k₁ ≠ k₂ :=
    fun i hi j hj hne k₁ hk₁ k₂ hk₂ heq =>
      shared_of_L1 S hS hL1 i j hi hj hne k₁ hk₁ k₂ hk₂ heq
  have hpnd : ((collectM S).map Prod.fst).Nodup := collect_nodup S hSn hnd hsh
  have hpbd : ∀ k ∈ (collectM S).map Prod.fst, k < D200.length := by
    intro k hk
    have hdl : D200.length = 41 := by rfl
    obtain ⟨i, hi, hki⟩ := (mem_collectM.mp hk)
    have := idxBoundAll i (List.mem_range.mpr (hS i hi)) k hki
    omega
  have hconsP : ∀ kv ∈ collectM S, kv.2 = D200.getD kv.1 0 := by
    intro kv hkv
    obtain ⟨i, hi, hki⟩ := (mem_collectM_pair.mp hkv)
    exact consM i (List.mem_range.mpr (hS i hi)) kv hki
  have h2 : (S.map nodeSumM).sum ≤ D200.sum :=
    listed_mass D200 (collectM S) nodeSumM S Dnonneg hconsP hpnd hpbd (collectM_sum S)
  linarith [Dsum, h1, h2]

end OMA.A254576BoundT252


/-!
# t254/t255: the APPLICATION SITE - the X=200 large-factor gate, in the kernel.

`bound_at_X200` (t253) bounds the summed node weight of every L1-independent set of
node indices of the X=200 instance by Btilde = 0.711118419473773. This file maps a
putative solution's prime factors to those indices and derives the contradiction:

  * every prime factor q of n lies in [7, 199]  ->  q = PX[i] for a unique i < 43,
  * the index set S = { i < 43 : PX[i] | n } is L1-independent (pairwise_no_dvd_pred),
  * so  sum_{q | n} 1/(q-1) = sum_{i in S} WX2at i <= Btilde,
  * but the equation n+1 = 3*phi(n) forces
        sum_{q | n} log(q/(q-1)) = log(3n/(n+1)) >= log 3 - 1/n >= log 3 - 1/16807,
    while log(q/(q-1)) <= 1/(q-1) gives  log(3n/(n+1)) <= Btilde,
  * and log 3 - 1/16807 > 1.09855 > 0.71112 = Btilde  (Real.log_three_gt_d9).

Hence no solution has all prime factors < 200: every candidate n has a prime factor
q >= 200. (The external t229 artifact pushed this to 3e6; the kernel gate here is the
X=200 instance of the same bridge, and the application machinery is X-agnostic.)
-/

namespace OMA.A254576ApplyT254
open OMA.A254576BridgeMass OMA.A254576InstantX200b OMA.A254576CertSoundT248
     OMA.A254576BoundT252
open Finset

private lemma PX_length : PX.length = 43 := rfl

/-- the node weight of the X=200 instance is 1/(prime - 1) -/
lemma WX2at_eq (i : ℕ) (hi : i < 43) :
    WX2at i = (1 : ℚ) / ((PX.getD i 0 : ℚ) - 1) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 4000000 in
  interval_cases i
  all_goals simp [WX2at, WX2, PX]
  all_goals norm_num

/-- PX names distinct primes, so the index map is injective -/
lemma PX_inj : ∀ i ∈ List.range 43, ∀ j ∈ List.range 43,
    PX.getD i 0 = PX.getD j 0 → i = j := by decide

/-- every prime in [7, 199] is named by PX -/
lemma mem_PX (q : ℕ) (h7 : 7 ≤ q) (hlt : q < 200) (hq : Nat.Prime q) : q ∈ PX := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 8000000 in
  have : ∀ q ∈ Finset.Ico 7 200, Nat.Prime q → q ∈ PX := by decide
  exact this q (Finset.mem_Ico.mpr ⟨h7, hlt⟩) hq

/-- totient = product of (p - 1) over the prime factors, for squarefree n -/
lemma totient_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- the node indices of a set of primes below 200 -/
def idxSet (PF : Finset ℕ) : Finset ℕ :=
  Finset.filter (fun i => PX.getD i 0 ∈ PF) (Finset.range 43)

/-- THE BRIDGE APPLICATION: the summed 1/(q-1) over any L1-independent set of primes
    in [7, 199] is at most Btilde. -/
lemma sum_le_Btilde (PF : Finset ℕ) (hPF : ∀ q ∈ PF, 7 ≤ q ∧ q < 200)
    (hprime : ∀ q ∈ PF, Nat.Prime q)
    (hL1 : ∀ p ∈ PF, ∀ q ∈ PF, p ≠ q → ¬ p ∣ q - 1) :
    ∑ q ∈ PF, (1 / ((q : ℚ) - 1)) ≤ B200b := by
  have hSn : (idxSet PF).toList.Nodup := Finset.nodup_toList _
  have hSrange : ∀ i ∈ (idxSet PF).toList, i < 43 := by
    intro i hi
    exact Finset.mem_range.mp ((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1)
  have hL1' : ∀ i ∈ (idxSet PF).toList, ∀ j ∈ (idxSet PF).toList, i ≠ j →
      ¬ PX.getD i 0 ∣ PX.getD j 0 - 1 := by
    intro i hi j hj hne
    have hi' : i ∈ idxSet PF := Finset.mem_toList.mp hi
    have hj' : j ∈ idxSet PF := Finset.mem_toList.mp hj
    have hiPF : PX.getD i 0 ∈ PF := (Finset.mem_filter.mp hi').2
    have hjPF : PX.getD j 0 ∈ PF := (Finset.mem_filter.mp hj').2
    have hiNe : PX.getD i 0 ≠ PX.getD j 0 := by
      intro h
      apply hne
      exact PX_inj i (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hi').1)))
        j (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hj').1))) h
    exact hL1 _ hiPF _ hjPF hiNe
  have hbound := bound_at_X200 (idxSet PF).toList hSn hSrange hL1'
  have hsum : ((idxSet PF).toList.map WX2at).sum = ∑ i ∈ idxSet PF, WX2at i := by
    rw [← List.sum_toFinset WX2at (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [hsum] at hbound
  have hbij : ∑ i ∈ idxSet PF, WX2at i = ∑ q ∈ PF, (1 / ((q : ℚ) - 1)) := by
    apply Finset.sum_bij (fun (i : ℕ) _ => PX.getD i 0)
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj h
      exact PX_inj i (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hi).1)))
        j (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hj).1))) h
    · intro q hq
      have hq7 : 7 ≤ q := (hPF q hq).1
      have hlt : q < 200 := (hPF q hq).2
      have hqprime : Nat.Prime q := hprime q hq
      have hqPX : q ∈ PX := mem_PX q hq7 hlt hqprime
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hqPX
      have hi43 : i < 43 := by rw [← PX_length]; exact hi_lt
      have hgetD : PX.getD i 0 = q := by
        rw [List.getD_eq_getElem PX 0 hi_lt, hi_eq]
      refine ⟨i, ?_, hgetD⟩
      rw [idxSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨hi43, by rw [hgetD]; exact hq⟩
    · intro i hi
      exact WX2at_eq i (Finset.mem_range.mp ((Finset.mem_filter.mp hi).1))
  rw [hbij] at hbound
  exact hbound

/-- prod (q - 1) over prime factors, cast to R, equals the totient -/
lemma prod_pred_cast (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q) :
    ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) = (n.totient : ℝ) := by
  have hcast : ∀ q ∈ n.primeFactors, ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) := by
    intro q hq
    have h1 : 1 ≤ q := by have := h7 q hq; omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [Finset.prod_congr rfl hcast]
  have h2 : (n.totient : ℝ) = ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) := by
    have := totient_eq_prod_pred n hn0 hsq
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    simpa [map_prod] using this
  linarith

/-- THE KILL: no putative solution has every prime factor below 200. -/
theorem kill_all_below_200 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q)
    (hlt : ∀ q ∈ n.primeFactors, q < 200)
    (hl1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ p ∣ q - 1)
    (hbig : 16807 ≤ n) : False := by
  -- the prime-factor sum bound (Q), from the bridge
  have hPF : ∀ q ∈ n.primeFactors, 7 ≤ q ∧ q < 200 := fun q hq => ⟨h7 q hq, hlt q hq⟩
  have hsumQ : ∑ q ∈ n.primeFactors, (1 / ((q : ℚ) - 1)) ≤ B200b :=
    sum_le_Btilde n.primeFactors hPF (fun q hq => Nat.prime_of_mem_primeFactors hq) hl1
  -- cast the bound to R
  have hsumR : ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1)) ≤ (B200b : ℝ) := by
    have hcast : ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1))
        = (Rat.cast (∑ q ∈ n.primeFactors, (1 / ((q : ℚ) - 1))) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hsumQ
  -- per-term log inequality: log(q/(q-1)) <= 1/(q-1)
  have hlogle : ∑ q ∈ n.primeFactors, Real.log ((q : ℝ) / ((q : ℝ) - 1))
      ≤ ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq7 : 7 ≤ q := h7 q hq
    have hpos : 0 < (q : ℝ) / ((q : ℝ) - 1) := by
      apply div_pos <;> linarith [show (7 : ℝ) ≤ q by exact_mod_cast hq7]
    calc Real.log ((q : ℝ) / ((q : ℝ) - 1))
        ≤ (q : ℝ) / ((q : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos hpos
      _ = 1 / ((q : ℝ) - 1) := by
          have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith [show (7 : ℝ) ≤ q by exact_mod_cast hq7]
          field_simp
          ring
  -- the product identity: prod q/(q-1) = 3n/(n+1)
  have hprod : ∏ q ∈ n.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) = 3 * (n : ℝ) / ((n : ℝ) + 1) := by
    have hprodq : ∏ q ∈ n.primeFactors, (q : ℝ) = (n : ℝ) := by
      have hcast : (∏ q ∈ n.primeFactors, (q : ℝ))
          = (Nat.cast (∏ q ∈ n.primeFactors, q) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
    have hprodpred : ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) = (n.totient : ℝ) :=
      prod_pred_cast n hn0 hsq h7
    calc ∏ q ∈ n.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))
        = (∏ q ∈ n.primeFactors, (q : ℝ)) / (∏ q ∈ n.primeFactors, ((q : ℝ) - 1)) := by
            rw [Finset.prod_div_distrib]
      _ = (n : ℝ) / (n.totient : ℝ) := by rw [hprodq, hprodpred]
      _ = 3 * (n : ℝ) / ((n : ℝ) + 1) := by
          have heqR : (n : ℝ) + 1 = 3 * (n.totient : ℝ) := by exact_mod_cast heq
          have ht : (n.totient : ℝ) ≠ 0 := by
            have : (n : ℝ) + 1 ≠ 0 := by
              have : (16807 : ℝ) ≤ n := by exact_mod_cast hbig
              linarith
            linarith
          have hn1 : (n : ℝ) + 1 ≠ 0 := by
            have : (16807 : ℝ) ≤ n := by exact_mod_cast hbig
            linarith
          field_simp
          nlinarith
  -- sum of logs = log of the product = log(3n/(n+1))
  have hlogprod : ∑ q ∈ n.primeFactors, Real.log ((q : ℝ) / ((q : ℝ) - 1))
      = Real.log (3 * (n : ℝ) / ((n : ℝ) + 1)) := by
    have hne : ∀ q ∈ n.primeFactors, (q : ℝ) / ((q : ℝ) - 1) ≠ 0 := by
      intro q hq
      have hq7 : 7 ≤ q := h7 q hq
      have : 0 < (q : ℝ) / ((q : ℝ) - 1) := by
        apply div_pos <;> linarith [show (7 : ℝ) ≤ q by exact_mod_cast hq7]
      linarith
    rw [← Real.log_prod hne, hprod]
  -- threshold: log(3n/(n+1)) >= log 3 - 1/16807
  have hthresh : Real.log 3 - 1 / (16807 : ℝ) ≤ Real.log (3 * (n : ℝ) / ((n : ℝ) + 1)) := by
    have hbigR : (16807 : ℝ) ≤ n := by exact_mod_cast hbig
    have hn0R : (n : ℝ) ≠ 0 := by linarith
    have hn1R : (n : ℝ) + 1 ≠ 0 := by linarith
    have hdecomp : Real.log (3 * (n : ℝ) / ((n : ℝ) + 1))
        = Real.log 3 - Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      have h1 : (3 : ℝ) * (n : ℝ) / ((n : ℝ) + 1) = 3 * ((n : ℝ) / ((n : ℝ) + 1)) := by ring
      rw [h1, Real.log_mul (by norm_num) (div_ne_zero_iff.mpr ⟨hn0R, hn1R⟩),
        Real.log_div hn0R hn1R]
      have h2 : Real.log (((n : ℝ) + 1) / (n : ℝ)) = Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
        Real.log_div hn1R hn0R
      rw [h2]
      ring
    rw [hdecomp]
    have hlogle : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have hpos : 0 < ((n : ℝ) + 1) / (n : ℝ) := by
        apply div_pos <;> linarith
      calc Real.log (((n : ℝ) + 1) / (n : ℝ))
          ≤ ((n : ℝ) + 1) / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
        _ = 1 / (n : ℝ) := by field_simp; ring
    have hinv : 1 / (n : ℝ) ≤ 1 / (16807 : ℝ) := by
      apply one_div_le_one_div_of_le <;> linarith
    linarith
  -- numerical separation: Btilde < log 3 - 1/16807
  have hnum : (B200b : ℝ) < Real.log 3 - 1 / (16807 : ℝ) := by
    have h1 : (B200b : ℝ) < (1.0986122885 : ℝ) - 1 / (16807 : ℝ) := by
      simp only [B200b]
      norm_num
    have h2 : (1.0986122885 : ℝ) - 1 / (16807 : ℝ) ≤ Real.log 3 - 1 / (16807 : ℝ) := by
      linarith [Real.log_three_gt_d9]
    linarith
  -- chain the inequalities to Btilde < Btilde
  have hchain : (B200b : ℝ) < (B200b : ℝ) := by
    calc (B200b : ℝ)
        < Real.log 3 - 1 / (16807 : ℝ) := hnum
      _ ≤ Real.log (3 * (n : ℝ) / ((n : ℝ) + 1)) := hthresh
      _ = ∑ q ∈ n.primeFactors, Real.log ((q : ℝ) / ((q : ℝ) - 1)) := hlogprod.symm
      _ ≤ ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1)) := hlogle
      _ ≤ (B200b : ℝ) := hsumR
  exact lt_irrefl _ hchain

/-- THE LARGE-FACTOR GATE: every putative solution has a prime factor >= 200. -/
theorem large_factor_gate (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q)
    (hl1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ p ∣ q - 1)
    (hbig : 16807 ≤ n) :
    ∃ q ∈ n.primeFactors, 200 ≤ q := by
  by_contra! h
  exact kill_all_below_200 n hn0 hsq heq h7 h hl1 hbig

end OMA.A254576ApplyT254
