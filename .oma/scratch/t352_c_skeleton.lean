import Mathlib

/-!
# t352: (C) formalization skeleton - "BAD 5-set => >= 4 distinct radii"
(El-Mallakh lane, Erdos827...n_five_le...H4.R1.H3)

(C) = every 5-point GP configuration realizes >= 4 distinct circumradii among
its 10 triples (equivalently: no 3-class radius partition survives GP).

Status per t350/t351: SEARCH-CLOSED (the only partitions of 10 into <= 3 classes
of size <= 4 are 4+4+2 and 4+3+3; 4+4+2 self-kills via the shared-triple merge;
33,600 LS runs over all 14 partition templates found ZERO GP-valid solutions).
This file KERNELIZES the combinatorial skeleton and isolates exactly three
named analytic gaps as axioms, each with its evidence citation:

  A1 class_le_four   - GP => every radius class has <= 4 triples
                       (t350 extension-system search, best nontrivial residual 0.197)
  A2 no_442          - 4+4+2 partition => False under GP (t350/t351 merge analysis)
  A3 no_433          - 4+3+3 partition => False under GP (t351 mirror-anchored +
                       exhaustive 14-template sweep)

Everything else (GP restatement, witness extraction, fiber bounds, exact census,
case assembly) is proved here with no sorry. Replacing A1-A3 one at a time is
the t353+ queue; A2's merge argument is the most advanced (sketched in NOTES
Turn 350/351), A3 is pure real-algebraic geometry (resultant/Groebner target).

GP restatement: content-identical to the pinned InGeneralPosition
(RadiusProblemDefinitions.lean / 827.lean:36-52): no 3 collinear + no 4 concyclic,
written self-contained (no Cospherical dependency).

t353 VACUITY FIX (audit): the t352 GP omitted the distinctness guards that
Set.Triplewise carries (x ≠ y, y ≠ z, x ≠ z). With a = b = c = x the singleton
{x} is collinear, so the t352 first conjunct - and hence GP - was UNSATISFIABLE
for every nonempty X: every t352 theorem resting on GP was VACUOUS. Guards are
restored below and `oldGP_false` kernel-certifies the old conjunct's falsity.

The t353 A1 kernel layer adds real no-axiom theorems toward `class_le_four`:
no_four_on_circle, no_two_distinct_triples_on_circle, two_distances,
pair_radius_fiber (port of the leaf's Fiber827 kit), fiber_pair_multiplicity,
and fiber_card_le_six (double counting: every radius fiber has <= 6 triples).
The 6 -> 4 refinement is exactly the open A1 gap (geometric; t350 extension
search + t353 combinatorial-type study in NOTES).

t352 r1 error classes fixed in r2: (i) bad_witness needs the GP-free geometric
form (rad-transport needs circumradius UNIQUENESS - a t353 kit item);
(ii) fib rewrite direction (s = r via heq.symm.trans hrT); (iii) finsetDisjoint_iff
-> Finset.disjoint_left; (iv) push_neg deprecated -> simp only [not_le] + omega;
(v) card_le_antisymm -> plain omega chain; (vi) left/right on finset union needs
term-style mem_union.mpr (Or.inl/inr ...); (vii) case-2 calc proved 10 < 10 -
restructured to a direct omega contradiction; (viii) case-3 census needs the
EXACT fiber sum (disjointness via card_union_add_card_inter + inter = empty),
not just the covering inequality.

t354 fixes (round-2 of the t353 skeleton compile, r1 error audit):
(i) `open scoped Classical` - the leaf's missing ingredient (t333_fiber.lean:21):
the statement-level filter in pair_radius_fiber needs DecidablePred for the
non-decidable OnCircleOfRadius predicate;
(ii) case-3 of pair_radius_fiber was missing `(Ne.symm hzv)` (v != z) before
`(Ne.symm hzy)` (y != z) - now verbatim the leaf's case-3;
(iii) hBsub is a strict-implicit subset: apply as `hBsub h` /
`hBsub (show u in {u,v} by simp)`, never `hBsub u h`;
(iv) mem_erase.mpr pair order is (<x != v>, <inner erase proof>);
(v) eT hoisted above hxS, `rw [eT]` before mem_image_of_mem;
(vi) sum notation: this pin parses the sum binder only with the set-membership
glyph (the ASCII `in` form is dead - probes t353/t354_sum_probe); all sums
rewritten in the leaf's green spelling, constant sums via the leaf's
`rw [sum_const, smul_eq_mul]` (sum_const_nat also exists but takes h1 per leaf);
(vii) mem_union dropped from eT's simp list (unused-arg warning at r1 330:33).
-/

open Finset
open scoped Classical

namespace OMA.C827

/-- Euclidean plane, pinned spelling. -/
abbrev E : Type := EuclideanSpace ℝ (Fin 2)

/-- Pinned 827.lean:41-42, verbatim. -/
def OnCircleOfRadius (S : Finset E) (r : ℝ) : Prop :=
  ∃ c, ∀ p ∈ S, dist p c = r

/-- Pinned 827.lean:44-48, verbatim. -/
def HasDistinctCircumradii (S : Finset E) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- GP restatement (content of the pinned InGeneralPosition = NonTrilinear ∧
NoFourConcyclic): no 3 DISTINCT points collinear, no 4 concyclic.

t353 VACUITY FIX: the t352 version omitted the `a ≠ b → b ≠ c → a ≠ c` guards
that Set.Triplewise carries (RadiusProblemDefinitions.lean:11-14). With
a = b = c = x ∈ X the set {x, x, x} = {x} is collinear (collinear_singleton),
so the old first conjunct - and hence GP - was UNSATISFIABLE for every
nonempty X, making every t352 theorem resting on GP vacuous. Guards restored
here; `oldGP_false` kernel-certifies the falsity of the old conjunct. -/
def GP (X : Finset E) : Prop :=
  (∀ a b c : E, a ∈ X → b ∈ X → c ∈ X → a ≠ b → b ≠ c → a ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set E)) ∧
  (∀ T : Finset E, T ⊆ X → T.card = 4 → ¬ (∃ (o : E) (r : ℝ), ∀ p ∈ T, dist p o = r))

/-- The t352 (buggy) collinearity conjunct, kept solely for the vacuity
certificate below. -/
def oldGP1 (X : Finset E) : Prop :=
  ∀ a b c : E, a ∈ X → b ∈ X → c ∈ X → ¬ Collinear ℝ ({a, b, c} : Set E)

/-- KERNEL CERTIFICATE (t353): the old conjunct is refutable for every
nonempty X - the t352 GP was unsatisfiable, not merely strong. -/
theorem oldGP_false (X : Finset E) (hX : X.Nonempty) : oldGP1 X → False := by
  intro h
  obtain ⟨x, hx⟩ := hX
  have hc : Collinear ℝ ({x, x, x} : Set E) := by
    have e : ({x, x, x} : Set E) = ({x} : Set E) := by ext y; simp
    rw [e]
    exact collinear_singleton ℝ x
  exact h x x x hx hx hx hc

/-! ## Axiom bank (the three analytic gaps) -/

/-- **A1 (t350 evidence).** GP => every radius class of a 5-set has <= 4 triples. -/
axiom class_le_four {X : Finset E} (gp : GP X) (hX : X.card = 5) (r : ℝ)
    (F : Finset (Finset E)) (hF : F ⊆ X.powersetCard 3)
    (hr : ∀ T ∈ F, OnCircleOfRadius T r) : F.card ≤ 4

/-- **A2 (t350/t351 evidence).** The 4+4+2 partition self-kills under GP. -/
axiom no_442 {X : Finset E} (gp : GP X) (hX : X.card = 5) (r1 r2 : ℝ) (hne : r1 ≠ r2)
    (F1 F2 : Finset (Finset E))
    (hF1 : F1 ⊆ X.powersetCard 3) (hF2 : F2 ⊆ X.powersetCard 3)
    (hcard1 : F1.card = 4) (hcard2 : F2.card = 4)
    (hdisj : Disjoint F1 F2)
    (hr1 : ∀ T ∈ F1, OnCircleOfRadius T r1) (hr2 : ∀ T ∈ F2, OnCircleOfRadius T r2) : False

/-- **A3 (t351 evidence).** The 4+3+3 partition has no GP-valid realization. -/
axiom no_433 {X : Finset E} (gp : GP X) (hX : X.card = 5) (r1 r2 r3 : ℝ)
    (hne12 : r1 ≠ r2) (hne13 : r1 ≠ r3) (hne23 : r2 ≠ r3)
    (F1 F2 F3 : Finset (Finset E))
    (hF1 : F1 ⊆ X.powersetCard 3) (hF2 : F2 ⊆ X.powersetCard 3) (hF3 : F3 ⊆ X.powersetCard 3)
    (hcard1 : F1.card = 4) (hcard2 : F2.card = 3) (hcard3 : F3.card = 3)
    (hdisj12 : Disjoint F1 F2) (hdisj13 : Disjoint F1 F3) (hdisj23 : Disjoint F2 F3)
    (hr1 : ∀ T ∈ F1, OnCircleOfRadius T r1)
    (hr2 : ∀ T ∈ F2, OnCircleOfRadius T r2)
    (hr3 : ∀ T ∈ F3, OnCircleOfRadius T r3) : False

/-! ## Kernelized combinatorics -/

/-- Exact census (pure omega): sizes (a,b,c) with a+b+c = 10, each <= 4 are
exactly the six orderings of 4+4+2 and 4+3+3. -/
lemma census3 (a b c : ℕ) (h : a + b + c = 10) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    (a = 4 ∧ b = 4 ∧ c = 2) ∨ (a = 4 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨
    (a = 4 ∧ b = 3 ∧ c = 3) ∨ (a = 3 ∧ b = 4 ∧ c = 3) ∨ (a = 3 ∧ b = 3 ∧ c = 4) := by
  omega

/-- BAD witness extraction (GP-free geometric form; the rad-transport version
needs circumradius uniqueness, a t353 kit item). -/
theorem bad_witness {X : Finset E} (_hX : X.card = 5)
    (hbad : ¬ HasDistinctCircumradii X) :
    ∃ T U, T ⊆ X ∧ U ⊆ X ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r := by
  by_contra hnone
  apply hbad
  intro T hT U hU hT3 hU3 hne r hrT hrU
  exact hnone ⟨T, U, hT, hU, hT3, hU3, hne, r, hrT, hrU⟩

/-! ## A1 kernel layer (t353)

Real theorems toward the A1 axiom `class_le_four` (GP => every radius fiber has
at most 4 triples). Kernelized here, no new axioms:

1. `no_four_on_circle` - 4 distinct points of X on one circle contradict GP.2.
2. `no_two_distinct_triples_on_circle` - per-circle uniqueness (GP.2 only).
3. `two_distances` - Mathlib `eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`
   wrapper (points equidistant from two distinct anchors: at most two).
4. `pair_radius_fiber` - port of the leaf's Fiber827 kit: for u != v in X and
   radius rho, at most 2 points x outside {u,v} with circumradius({u,v,x}) = rho.
5. `fiber_pair_multiplicity` - each pair lies in at most 2 triples of a fiber.
6. `fiber_card_le_six` - double counting over the pair-incidence sigma finsets
   (card_sigma + swap card_bij'): 3 * F.card <= 2 * 10, i.e. F.card <= 6.

The residual gap 6 -> 4 (exactly A1) is geometric: t350's extension search and
the t353 combinatorial-type study (NOTES) show size-5 fibers are GP-infeasible;
no kernel proof yet. -/

lemma no_four_on_circle (X : Finset E) (gp : GP X) {p q s t : E}
    (hpX : p ∈ X) (hqX : q ∈ X) (hsX : s ∈ X) (htX : t ∈ X)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (c : E) (r : ℝ) (hc : ∀ w ∈ ({p, q, s, t} : Finset E), dist w c = r) : False := by
  have hcard : ({p, q, s, t} : Finset E).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · intro h; simp only [mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
  have hsub : ({p, q, s, t} : Finset E) ⊆ X := by
    intro w hw
    have hw' : w ∈ ({p, q, s, t} : Finset E) := hw
    simp only [mem_insert, mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> assumption
  exact gp.2 _ hsub hcard ⟨c, r, hc⟩

lemma no_two_distinct_triples_on_circle (X : Finset E) (gp : GP X) (c : E) (r : ℝ)
    (T1 T2 : Finset E) (hT1 : T1 ⊆ X) (hT2 : T2 ⊆ X)
    (h1 : T1.card = 3) (h2 : T2.card = 3) (hne : T1 ≠ T2)
    (hs1 : ∀ p ∈ T1, dist p c = r) (hs2 : ∀ p ∈ T2, dist p c = r) : False := by
  have hun : 4 ≤ (T1 ∪ T2).card := by
    have hu := card_union_add_card_inter T1 T2
    have hle : (T1 ∩ T2).card ≤ 2 := by
      by_contra hc
      have hc3 : 3 ≤ (T1 ∩ T2).card := by omega
      have e1 : T1 ∩ T2 = T1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : T1 ∩ T2 = T2 := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (e1.symm.trans e2)
    omega
  obtain ⟨W, hW, hW4⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (T1 ∪ T2).card)
  have hWX : W ⊆ X := hW.trans (union_subset hT1 hT2)
  exact gp.2 W hWX hW4 ⟨c, r, fun p hp => by
    rcases mem_union.mp (hW hp) with h | h
    · exact hs1 p h
    · exact hs2 p h⟩

lemma two_distances {a b cx cy cz : E} {r : ℝ}
    (hab : a ≠ b) (hcc : cx ≠ cy)
    (hux : dist cx a = r) (huy : dist cy a = r) (huz : dist cz a = r)
    (hvx : dist cx b = r) (hvy : dist cy b = r) (hvz : dist cz b = r) :
    cz = cx ∨ cz = cy :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcc
    hux huy huz hvx hvy hvz

/-- **pair_radius_fiber (port of the leaf's Fiber827 kit, t352 splice).** For
distinct u != v in X and radius rho, at most two points x outside {u,v} form a
triangle {u,v,x} of circumradius rho. -/
theorem pair_radius_fiber (X : Finset E) (gp : GP X)
    {u v : E} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) (ρ : ℝ) :
    (((X.erase u).erase v).filter
      (fun x => OnCircleOfRadius (insert x ({u, v} : Finset E)) ρ)).card ≤ 2 := by
  classical
  set S := ((X.erase u).erase v).filter
      (fun x => OnCircleOfRadius (insert x ({u, v} : Finset E)) ρ) with hSdef
  by_contra! h3
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hxe : 1 < (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
  obtain ⟨hyx', hyS⟩ := mem_erase.mp hy
  have hze : 0 < ((S.erase x).erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hze
  obtain ⟨hzy, hzyS⟩ := mem_erase.mp hz
  obtain ⟨hzx', hzS⟩ := mem_erase.mp hzyS
  obtain ⟨hxX, hxO⟩ := by rw [hSdef] at hx; exact mem_filter.mp hx
  obtain ⟨hxv, hxX1⟩ := mem_erase.mp hxX
  obtain ⟨hxu, hxX2⟩ := mem_erase.mp hxX1
  obtain ⟨hyX, hyO⟩ := by rw [hSdef] at hyS; exact mem_filter.mp hyS
  obtain ⟨hyv, hyX1⟩ := mem_erase.mp hyX
  obtain ⟨hyu, hyX2⟩ := mem_erase.mp hyX1
  obtain ⟨hzX, hzO⟩ := by rw [hSdef] at hzS; exact mem_filter.mp hzS
  obtain ⟨hzv, hzX1⟩ := mem_erase.mp hzX
  obtain ⟨hzu, hzX2⟩ := mem_erase.mp hzX1
  obtain ⟨cx, hcx⟩ := hxO
  obtain ⟨cy, hcy⟩ := hyO
  obtain ⟨cz, hcz⟩ := hzO
  have hux : dist cx u = ρ := by rw [dist_comm]; exact hcx u (by simp)
  have hvx : dist cx v = ρ := by rw [dist_comm]; exact hcx v (by simp)
  have huy : dist cy u = ρ := by rw [dist_comm]; exact hcy u (by simp)
  have hvy : dist cy v = ρ := by rw [dist_comm]; exact hcy v (by simp)
  have huz : dist cz u = ρ := by rw [dist_comm]; exact hcz u (by simp)
  have hvz : dist cz v = ρ := by rw [dist_comm]; exact hcz v (by simp)
  by_cases hcc : cx = cy
  · exact no_four_on_circle X gp hu hv hxX2 hyX2 huv
      (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hxv) (Ne.symm hyv) (Ne.symm hyx')
      cx ρ (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h | h
        · rw [h]; exact hcx u (by simp)
        · rw [h]; exact hcx v (by simp)
        · rw [h]; exact hcx x (by simp)
        · rw [h, hcc]; exact hcy y (by simp))
  · obtain hczz | hczz := two_distances huv hcc hux huy huz hvx hvy hvz
    · exact no_four_on_circle X gp hu hv hxX2 hzX2 huv
        (Ne.symm hxu) (Ne.symm hzu) (Ne.symm hxv) (Ne.symm hzv) (Ne.symm hzx')
        cx ρ (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h | h
          · rw [h]; exact hcx u (by simp)
          · rw [h]; exact hcx v (by simp)
          · rw [h]; exact hcx x (by simp)
          · rw [h, ← hczz]; exact hcz z (by simp))
    · exact no_four_on_circle X gp hu hv hyX2 hzX2 huv
        (Ne.symm hyu) (Ne.symm hzu) (Ne.symm hyv) (Ne.symm hzv) (Ne.symm hzy)
        cy ρ (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h | h
          · rw [h]; exact hcy u (by simp)
          · rw [h]; exact hcy v (by simp)
          · rw [h]; exact hcy y (by simp)
          · rw [h, ← hczz]; exact hcz z (by simp))

/-- Each pair {u,v} of X lies in at most 2 triples of any radius fiber F. -/
lemma fiber_pair_multiplicity (X : Finset E) (gp : GP X)
    (r : ℝ) (F : Finset (Finset E)) (hF : F ⊆ X.powersetCard 3)
    (hr : ∀ T ∈ F, OnCircleOfRadius T r)
    {u v : E} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) :
    (F.filter (fun T => ({u, v} : Finset E) ⊆ T)).card ≤ 2 := by
  classical
  set S := ((X.erase u).erase v).filter
      (fun x => OnCircleOfRadius (insert x ({u, v} : Finset E)) r) with hSdef
  have hfib : S.card ≤ 2 := pair_radius_fiber X gp hu hv huv r
  have hsub : F.filter (fun T => ({u, v} : Finset E) ⊆ T)
      ⊆ S.image (fun x => insert x ({u, v} : Finset E)) := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hTF, hB⟩ := hT
    have hT3 : T.card = 3 := (mem_powersetCard.mp (hF hTF)).2
    have hTX : T ⊆ X := (mem_powersetCard.mp (hF hTF)).1
    have hBsub : ({u, v} : Finset E) ⊆ T := hB
    have hB2 : ({u, v} : Finset E).card = 2 := by
      rw [card_insert_of_notMem, card_singleton]
      intro h; simp only [mem_singleton] at h; exact huv h
    have hsd : (T \ ({u, v} : Finset E)).card = 1 := by
      rw [card_sdiff]
      have hi : ({u, v} : Finset E) ∩ T = ({u, v} : Finset E) := by
        ext y
        simp only [mem_inter]
        constructor
        · rintro ⟨h, _⟩; exact h
        · intro h; exact ⟨h, hBsub h⟩
      rw [hi, hT3, hB2]
    obtain ⟨x, hx⟩ := card_eq_one.mp hsd
    have hxmem : x ∈ T \ ({u, v} : Finset E) := by
      rw [hx]; simp
    have hxT : x ∈ T := (mem_sdiff.mp hxmem).1
    have hxn : x ∉ ({u, v} : Finset E) := (mem_sdiff.mp hxmem).2
    have hxu : x ≠ u := by
      intro h
      have : x ∈ ({u, v} : Finset E) := by rw [h]; simp
      exact hxn this
    have hxv : x ≠ v := by
      intro h
      have : x ∈ ({u, v} : Finset E) := by rw [h]; simp
      exact hxn this
    have hxX : x ∈ X := hTX hxT
    have eT : T = insert x ({u, v} : Finset E) := by
      ext y
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hyT
        by_cases hyB : y ∈ ({u, v} : Finset E)
        · simp only [mem_insert, mem_singleton] at hyB
          rcases hyB with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · have hys : y ∈ T \ ({u, v} : Finset E) := mem_sdiff.mpr ⟨hyT, hyB⟩
          rw [hx] at hys
          have : y = x := by simpa using hys
          exact Or.inl this
      · intro hy
        rcases hy with h | h | h
        · rw [h]; exact hxT
        · rw [h]; exact hBsub (show u ∈ ({u, v} : Finset E) by simp)
        · rw [h]; exact hBsub (show v ∈ ({u, v} : Finset E) by simp)
    have hxS : x ∈ S := by
      rw [hSdef, mem_filter]
      constructor
      · exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxX⟩⟩
      · rw [← eT]
        exact hr T hTF
    rw [eT]
    exact mem_image_of_mem _ hxS
  calc (F.filter (fun T => ({u, v} : Finset E) ⊆ T)).card
      ≤ (S.image (fun x => insert x ({u, v} : Finset E))).card := card_le_card hsub
    _ ≤ S.card := card_image_le
    _ ≤ 2 := hfib

/-- **Kernel bound toward A1.** Any radius fiber F of a 5-point GP configuration
has at most 6 triples (pure double counting off `fiber_pair_multiplicity`). The
open A1 gap is the geometric refinement 6 -> 4. -/
theorem fiber_card_le_six (X : Finset E) (gp : GP X) (hX : X.card = 5)
    (r : ℝ) (F : Finset (Finset E)) (hF : F ⊆ X.powersetCard 3)
    (hr : ∀ T ∈ F, OnCircleOfRadius T r) : F.card ≤ 6 := by
  classical
  set V := F.sigma (fun T => T.powersetCard 2) with hVdef
  set W := (X.powersetCard 2).sigma (fun B => F.filter (fun T => B ⊆ T)) with hWdef
  -- swap bijection between the pair-incidence sigma finsets
  have hVW : V.card = W.card := by
    have hi : ∀ a (_ : a ∈ V), (⟨a.2, a.1⟩ : Σ (_ : Finset E), Finset E) ∈ W := by
      intro a ha
      simp only [hVdef, hWdef, mem_sigma, mem_powersetCard, mem_filter] at ha ⊢
      obtain ⟨hTF, hsub, hcard⟩ := ha
      have hTX : a.1 ⊆ X := (mem_powersetCard.mp (hF hTF)).1
      exact ⟨⟨hsub.trans hTX, hcard⟩, ⟨hTF, hsub⟩⟩
    have hj : ∀ a (_ : a ∈ W), (⟨a.2, a.1⟩ : Σ (_ : Finset E), Finset E) ∈ V := by
      intro a ha
      simp only [hVdef, hWdef, mem_sigma, mem_powersetCard, mem_filter] at ha ⊢
      obtain ⟨⟨hbX, hcard⟩, hTF, hsub⟩ := ha
      exact ⟨hTF, ⟨hsub, hcard⟩⟩
    refine Finset.card_bij' (fun a _ => ⟨a.2, a.1⟩) (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
    · exact hi
    · exact hj
    · intro a ha; rfl
    · intro a ha; rfl
  -- #V = F.card * 3 (each triple has exactly 3 pairs)
  have hV : V.card = F.card * 3 := by
    rw [hVdef, card_sigma]
    have e1 : ∑ T ∈ F, (T.powersetCard 2).card = ∑ T ∈ F, 3 := by
      refine Finset.sum_congr rfl ?_
      intro T hT
      rw [card_powersetCard, (mem_powersetCard.mp (hF hT)).2]
      decide
    rw [e1, sum_const, smul_eq_mul]
  -- #W <= 20 (10 pairs, multiplicity <= 2 each)
  have hW : W.card ≤ 20 := by
    rw [hWdef, card_sigma]
    calc ∑ B ∈ X.powersetCard 2, (F.filter (fun T => B ⊆ T)).card
        ≤ ∑ _B ∈ X.powersetCard 2, 2 := sum_le_sum (fun B hB => by
          obtain ⟨u, v, huv, hvB⟩ :=
            card_eq_two.mp (mem_powersetCard.mp hB).2
          have hBX : B ⊆ X := (mem_powersetCard.mp hB).1
          have hu : u ∈ X := hBX (by rw [hvB]; simp)
          have hv : v ∈ X := hBX (by rw [hvB]; simp)
          rw [hvB]
          exact fiber_pair_multiplicity X gp r F hF hr hu hv huv)
      _ = 20 := by
          rw [sum_const, smul_eq_mul]
          have h10 : (X.powersetCard 2).card = 10 := by rw [card_powersetCard, hX]; decide
          rw [h10]
  have hchain : F.card * 3 ≤ 20 := by
    have e4 : V.card = W.card := hVW
    have e5 : V.card = F.card * 3 := hV
    omega
  omega

/-! ## Main theorem -/

theorem four_distinct_radii {X : Finset E} (hX : X.card = 5) (gp : GP X)
    (rad : Finset E → ℝ)
    (hrad : ∀ T ∈ X.powersetCard 3, ∃ r, OnCircleOfRadius T r ∧ rad T = r) :
    4 ≤ ((X.powersetCard 3).image rad).card := by
  classical
  set P3 := X.powersetCard 3 with hP3def
  set V := P3.image rad with hVdef
  -- fiber facts from the geometry tie-in
  have fib : ∀ (r : ℝ), ∀ T ∈ P3.filter (fun T => rad T = r), OnCircleOfRadius T r := by
    intro r T hT
    rw [mem_filter] at hT
    obtain ⟨hT3, hrT⟩ := hT
    obtain ⟨s, hsr, heq⟩ := hrad T hT3
    have : s = r := heq.symm.trans hrT
    rw [← this]
    exact hsr
  have fibsub : ∀ r : ℝ, (P3.filter (fun T => rad T = r)) ⊆ P3 := fun r => filter_subset _ _
  have fibocr : ∀ r : ℝ, ∀ T ∈ P3.filter (fun T => rad T = r), OnCircleOfRadius T r := fib
  have fibdisj : ∀ {r1 r2 : ℝ}, r1 ≠ r2 →
      Disjoint (P3.filter (fun T => rad T = r1)) (P3.filter (fun T => rad T = r2)) := by
    intro r1 r2 hne
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [mem_filter] at hT1 hT2
    exact hne (hT1.2.symm.trans hT2.2)
  by_contra hle
  simp only [not_le] at hle
  have hP3card : P3.card = 10 := by
    rw [hP3def, card_powersetCard, hX]
    decide
  have hV1 : 1 ≤ V.card := by
    rw [hVdef]
    have hpos : 0 < P3.card := by omega
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    exact card_pos.mpr ⟨rad T, mem_image_of_mem rad hT⟩
  have hVle3 : V.card ≤ 3 := by omega
  have hcases : V.card = 1 ∨ V.card = 2 ∨ V.card = 3 := by omega
  rcases hcases with hV1c | hV2c | hV3c
  · -- V = {a}: one fiber covers all 10 triples, but a class has <= 4.
    obtain ⟨a, ha⟩ := card_eq_one.mp hV1c
    have hcov : P3 ⊆ P3.filter (fun T => rad T = a) := by
      intro T hT
      have hr : rad T = a := by
        have : rad T ∈ V := mem_image_of_mem rad hT
        rw [ha] at this
        exact mem_singleton.mp this
      exact mem_filter.mpr ⟨hT, hr⟩
    have h1 : P3.card ≤ (P3.filter (fun T => rad T = a)).card := card_le_card hcov
    have h2 := class_le_four gp hX a _ (fibsub a) (fibocr a)
    omega
  · -- V = {a, b}: two fibers cover all 10, but 4 + 4 < 10.
    obtain ⟨a, b, hab, ha⟩ := card_eq_two.mp hV2c
    have hcov : P3 ⊆ (P3.filter (fun T => rad T = a)) ∪ (P3.filter (fun T => rad T = b)) := by
      intro T hT
      have : rad T ∈ V := mem_image_of_mem rad hT
      rw [ha] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hT, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hT, h⟩))
    have h1 : P3.card ≤ ((P3.filter (fun T => rad T = a)) ∪ (P3.filter (fun T => rad T = b))).card :=
      card_le_card hcov
    have h2 : ((P3.filter (fun T => rad T = a)) ∪ (P3.filter (fun T => rad T = b))).card
        ≤ (P3.filter (fun T => rad T = a)).card + (P3.filter (fun T => rad T = b)).card :=
      card_union_le _ _
    have h3 := class_le_four gp hX a _ (fibsub a) (fibocr a)
    have h4 := class_le_four gp hX b _ (fibsub b) (fibocr b)
    omega
  · -- V = {a, b, c}: exact fiber sum = 10; census forces 4+4+2 or 4+3+3; axioms kill both.
    obtain ⟨a, b, c, hab, hac, hbc, hc⟩ := card_eq_three.mp hV3c
    set Fa := P3.filter (fun T => rad T = a)
    set Fb := P3.filter (fun T => rad T = b)
    set Fc := P3.filter (fun T => rad T = c)
    have hcov : P3 ⊆ Fa ∪ Fb ∪ Fc := by
      intro T hT
      have : rad T ∈ V := mem_image_of_mem rad hT
      rw [hc] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hT, h⟩))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hT, h⟩))))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hT, h⟩))
    have hsub : Fa ∪ Fb ∪ Fc ⊆ P3 :=
      union_subset (union_subset (fibsub a) (fibsub b)) (fibsub c)
    have u1 : (Fa ∪ Fb).card = Fa.card + Fb.card := by
      have hadd := card_union_add_card_inter Fa Fb
      have hi : Fa ∩ Fb = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (fibdisj hab)
      rw [hi, card_empty] at hadd
      omega
    have hd12 : Disjoint (Fa ∪ Fb) Fc := by
      rw [Finset.disjoint_left]
      intro T hT hT3
      rcases mem_union.mp hT with h | h
      · exact Finset.disjoint_left.mp (fibdisj hac) h hT3
      · exact Finset.disjoint_left.mp (fibdisj hbc) h hT3
    have u2 : (Fa ∪ Fb ∪ Fc).card = (Fa ∪ Fb).card + Fc.card := by
      have hadd := card_union_add_card_inter (Fa ∪ Fb) Fc
      have hi : (Fa ∪ Fb) ∩ Fc = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd12
      rw [hi, card_empty] at hadd
      omega
    have hge : P3.card ≤ (Fa ∪ Fb ∪ Fc).card := card_le_card hcov
    have hle : (Fa ∪ Fb ∪ Fc).card ≤ P3.card := card_le_card hsub
    have hsum : Fa.card + Fb.card + Fc.card = 10 := by omega
    have hle1 : Fa.card ≤ 4 := class_le_four gp hX a _ (fibsub a) (fibocr a)
    have hle2 : Fb.card ≤ 4 := class_le_four gp hX b _ (fibsub b) (fibocr b)
    have hle3 : Fc.card ≤ 4 := class_le_four gp hX c _ (fibsub c) (fibocr c)
    have hcen := census3 _ _ _ hsum hle1 hle2 hle3
    rcases hcen with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact no_442 gp hX a b hab Fa Fb (fibsub a) (fibsub b) h1 h2 (fibdisj hab) (fibocr a) (fibocr b)
    · exact no_442 gp hX a c hac Fa Fc (fibsub a) (fibsub c) h1 h3 (fibdisj hac) (fibocr a) (fibocr c)
    · exact no_442 gp hX b c hbc Fb Fc (fibsub b) (fibsub c) h2 h3 (fibdisj hbc) (fibocr b) (fibocr c)
    · exact no_433 gp hX a b c hab hac hbc Fa Fb Fc (fibsub a) (fibsub b) (fibsub c) h1 h2 h3
        (fibdisj hab) (fibdisj hac) (fibdisj hbc) (fibocr a) (fibocr b) (fibocr c)
    · exact no_433 gp hX b a c hab.symm hbc hac Fb Fa Fc (fibsub b) (fibsub a) (fibsub c) h2 h1 h3
        (fibdisj hab.symm) (fibdisj hbc) (fibdisj hac) (fibocr b) (fibocr a) (fibocr c)
    · exact no_433 gp hX c a b hac.symm hbc.symm hab Fc Fa Fb (fibsub c) (fibsub a) (fibsub b) h3 h1 h2
        (fibdisj hac.symm) (fibdisj hbc.symm) (fibdisj hab) (fibocr c) (fibocr a) (fibocr b)

/-- The (C) statement in campaign shape: a BAD 5-set still has >= 4 distinct radii. -/
theorem c_bad_shape {X : Finset E} (hX : X.card = 5) (gp : GP X) (rad : Finset E → ℝ)
    (hrad : ∀ T ∈ X.powersetCard 3, ∃ r, OnCircleOfRadius T r ∧ rad T = r)
    (_hbad : ¬ HasDistinctCircumradii X) :
    4 ≤ ((X.powersetCard 3).image rad).card :=
  four_distinct_radii hX gp rad hrad

#print axioms OMA.C827.four_distinct_radii
#print axioms OMA.C827.bad_witness
#print axioms OMA.C827.census3
#print axioms OMA.C827.c_bad_shape
#print axioms OMA.C827.oldGP_false
#print axioms OMA.C827.no_four_on_circle
#print axioms OMA.C827.no_two_distinct_triples_on_circle
#print axioms OMA.C827.pair_radius_fiber
#print axioms OMA.C827.fiber_pair_multiplicity
#print axioms OMA.C827.fiber_card_le_six

end OMA.C827
