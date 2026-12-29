import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-!
# t382: OMA.PairPencil827 - the pair-pencil cap for the Erdos827 n_five_le window

Reduction module for the leaf
`Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.R1.H1`
(the existence core `saturationKernel`), executing t336 follow-up (2):
"hunt a finitary obstruction to 16 design-radii on one 37-set (incidence count
on the circles through a fixed pair)".

STRUCTURE: Part 0 is the parent Fiber827 block (t333/t337 lineage) spliced
verbatim with credit. Parts 1-3 are NEW this turn:

1. `radius_unique` - RADIUS FUNCTIONALITY (lineage copy from the R2 module,
   via `two_distances_dz`): a 3-point set carries at most one radius. Hence
   `fiber_disjoint`: the two pair-fibers of a pair {a,b} at distinct radii are
   disjoint, and `fullFibers_radius_unique`: each full fiber carries a unique
   radius.

2. `fullFibers_card_le_17` - THE PAIR-PENCIL CAP: the full fibers of a pair
   (2-element subsets {c,c'} of X-{a,b} completing {a,b} at a common radius)
   are pairwise DISJOINT (`fullFibers_disjoint`: functionality +
   `pair_radius_fiber` - three completers of one pair at one radius = four
   concyclic points), so they pack into 35 points two-at-a-time: at most 17
   per pair (the t336 follow-up (2) incidence count, kernelled).

3. `defCount_le_34` + `census_identity` + `def'_le_22644` - the root
   constant 34 in the Def'-term is EXACTLY the GP cap 2*17: each Def'-term
   count (ordered distinct pairs of X-triples sharing a pair and a radius)
   injects (via third points, `fiberOf`) into full fibers with one ordering
   slot each, so it is <= 2 * |fullFibers| <= 34; the Nat subtraction
   `34 - count` in the root statement NEVER TRUNCATES under GP, the census
   identity holds exactly (sum of counts + sum of Def'-terms = 666*34 =
   22644), and Def' <= 22644 unconditionally.

STATUS / WHAT IS STILL OPEN: the per-pair cap (17) vs the t336 census demand
(>= 16 near-extremal radii, each essentially a full 2-(37,3,2) design) leaves
a NARROW consistent window (16, 17) - the cap alone does not close the core.
Remaining pieces, unchanged: (a) upgrade "near-extremal" to "full fiber at
every pair" via the EX-budget convexity-slack arithmetic (per-radius cap
31968 already kernelled as parent t338); (b) a CROSS-PAIR obstruction forcing
an 18th fiber-2 radius (the per-pair budget is exhausted at 17*2 = 34 of 35
points); (c) the hull/conic budget interplay (hd). `saturationKernel` remains
the single documented sorry of the leaf.

Credit for the spliced block: @DavidZag (`two_distances_dz`, a Mathlib
one-liner), parent step proofs/...H4.R1.H3.lean namespace OMA.Fiber827
(`no_four_on_circle`, `pair_radius_fiber`, t333; GP primitives, kernel-checked).
-/

open Finset EuclideanGeometry Erdos827
open scoped Classical Real InnerProductSpace

namespace OMA.PairPencil827

noncomputable section

-- ============================================================================
-- Part 0 (SPLICE, verbatim parent Fiber827 block, t333/t337 lineage).
-- ============================================================================

/-- Two points equidistant (r, s) from two distinct points: at most two positions.
@DavidZag lineage (reductions/...H3.R1.lean, also copied in OMA.Free396). -/
lemma two_distances_dz {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

/-- Four distinct points of X on one circle contradict NoFourConcyclic. -/
lemma no_four_on_circle (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    {p q s t : ℝ²} (hpX : p ∈ X) (hqX : q ∈ X) (hsX : s ∈ X) (htX : t ∈ X)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (c : ℝ²) (r : ℝ) (hc : ∀ w ∈ ({p, q, s, t} : Finset ℝ²), dist w c = r) : False := by
  have hcard : ({p, q, s, t} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · intro h; simp only [mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
  have hsub : (({p, q, s, t} : Finset ℝ²) : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro w hw
    have hw' : w ∈ ({p, q, s, t} : Finset ℝ²) := hw
    simp only [mem_insert, mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> assumption
  have hnc : (({p, q, s, t} : Finset ℝ²) : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset, hcard]
  exact gp.2 _ hsub hnc (cospherical_def _ |>.mpr ⟨c, r, hc⟩)

/-- **Route A ingredient (kernel-checked).** For distinct u != v in X and radius rho,
at most two points x outside {u,v} form a triangle {u,v,x} of circumradius rho. -/
theorem pair_radius_fiber {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) (ρ : ℝ) :
    (((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)).card ≤ 2 := by
  set S := ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) with hSdef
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
  · obtain hczz | hczz := two_distances_dz huv hcc hux huy huz hvx hvy hvz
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


-- ============================================================================
-- Part 1: radius functionality (lineage: private theorems of
-- R_Erdos827_erdos_827_variants_n_five_le_R2.lean, copied with credit).
-- ============================================================================

/-- A 2-point set plus one point off it: the radius of a circle through the
three points is unique. (Lineage: `radius_unique_at_insert`,
`R_Erdos827_erdos_827_variants_n_five_le_R2.lean`.) -/
private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances_dz he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

/-- **Radius functionality.** A 3-point set of the plane carries at most one
radius. (Lineage: `radius_unique`, same source.) -/
private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

-- ============================================================================
-- Part 2: the pair-pencil cap (full fibers pack two-at-a-time into 35 points)
-- ============================================================================

/-- The second component of a dependent pair (constant family). -/
def fiberSnd : (Sigma fun _ : Finset ℝ² => ℝ²) → ℝ²
  | Sigma.mk _ x => x

/-- The full fibers of the pair {a,b}: the 2-element subsets {c,c'} of
X \ {a,b} completing {a,b} at one common radius. -/
def fullFibers (X : Finset ℝ²) (a b : ℝ²) : Finset (Finset ℝ²) :=
  (((X.erase a).erase b).powersetCard 2).filter
    (fun s => ∃ r, ∀ x ∈ s, OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) r)

section
variable {X : Finset ℝ²} (hX37 : X.card = 37)
variable (gp : InGeneralPosition (X : Set ℝ²))
variable {a b : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)

include hab
lemma insert_card_three {x : ℝ²} (hx : x ∉ ({a, b} : Finset ℝ²)) :
    (insert x ({a, b} : Finset ℝ²)).card = 3 := by
  rw [Finset.card_insert_of_notMem hx, Finset.card_pair hab]

omit hab
lemma mem_P {x : ℝ²} (hX : x ∈ X) (hxa : x ≠ a) (hxb : x ≠ b) :
    x ∈ (X.erase a).erase b :=
  Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hX⟩⟩

lemma notMem_pair {x : ℝ²} (hx : x ∈ (X.erase a).erase b) :
    x ∉ ({a, b} : Finset ℝ²) := by
  obtain ⟨hxb, hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨hxa, _⟩ := Finset.mem_erase.mp hx'
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h)
  · exact hxa h
  · exact hxb h

include hX37 ha hb hab
theorem card_P : ((X.erase a).erase b).card = 35 := by
  have h1 : (X.erase a).card = 36 := by
    rw [Finset.card_erase_of_mem ha, hX37]
  have h2 : ((X.erase a).erase b).card = (X.erase a).card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩)
  omega

omit hX37 ha hb hab
/-- Two points of a 2-element set: the other one. -/
lemma exists_other {s : Finset ℝ²} (hs : s.card = 2) {z : ℝ²} (hz : z ∈ s) :
    ∃ w, w ∈ s ∧ w ≠ z ∧ s = ({z, w} : Finset ℝ²) := by
  obtain ⟨p, q, hpq, hseq⟩ := Finset.card_eq_two.mp hs
  have hz' : z = p ∨ z = q := by
    rw [hseq] at hz
    simpa using hz
  rcases hz' with rfl | rfl
  · exact ⟨q, by rw [hseq]; simp, Ne.symm hpq, hseq⟩
  · exact ⟨p, by rw [hseq]; simp, hpq, by rw [hseq]; simp [Finset.pair_comm]⟩

lemma fullFibers_card {s : Finset ℝ²} (hs : s ∈ fullFibers X a b) : s.card = 2 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2

lemma fullFibers_subset {s : Finset ℝ²} (hs : s ∈ fullFibers X a b) :
    s ⊆ (X.erase a).erase b :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1

include hab
/-- **Pair-fibers at distinct radii are disjoint** (radius functionality). -/
theorem fiber_disjoint {r s : ℝ} (hrs : r ≠ s) :
    Disjoint (((X.erase a).erase b).filter
        (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) r))
      (((X.erase a).erase b).filter
        (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) s)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨hxP, hxr⟩ := Finset.mem_filter.mp hx1
  obtain ⟨_, hxs⟩ := Finset.mem_filter.mp hx2
  exact hrs (radius_unique (insert_card_three hab (notMem_pair hxP)) hxr hxs)

include hab
/-- Each full fiber carries a UNIQUE radius. -/
lemma fullFibers_radius_unique {s : Finset ℝ²} (hs : s ∈ fullFibers X a b) {r r' : ℝ}
    (hr : ∀ x ∈ s, OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) r)
    (hr' : ∀ x ∈ s, OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) r') : r = r' := by
  have hsc : s.card = 2 := fullFibers_card hs
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact radius_unique (insert_card_three hab (notMem_pair (fullFibers_subset hs hx)))
    (hr x hx) (hr' x hx)

include gp ha hb hab
/-- **Full fibers of one pair are pairwise disjoint.** Two distinct full
fibers sharing a point z would give three distinct completers z,w,w' of
{a,b} at one radius - four concyclic points, against NoFourConcyclic. -/
theorem fullFibers_disjoint {s t : Finset ℝ²} (hs : s ∈ fullFibers X a b)
    (ht : t ∈ fullFibers X a b) (hst : s ≠ t) : Disjoint s t := by
  simp only [fullFibers, Finset.mem_filter] at hs ht
  obtain ⟨hsP, r, hr⟩ := hs
  obtain ⟨htP, r', hr'⟩ := ht
  have hsc : s.card = 2 := (Finset.mem_powersetCard.mp hsP).2
  have htc : t.card = 2 := (Finset.mem_powersetCard.mp htP).2
  have hssub : s ⊆ (X.erase a).erase b := (Finset.mem_powersetCard.mp hsP).1
  have htsub : t ⊆ (X.erase a).erase b := (Finset.mem_powersetCard.mp htP).1
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have hzP : z ∈ (X.erase a).erase b := hssub hz1
  have hne : z ∉ ({a, b} : Finset ℝ²) := notMem_pair hzP
  have hrr : r = r' :=
    radius_unique (insert_card_three hab hne) (hr z hz1) (hr' z hz2)
  rw [← hrr] at hr'
  obtain ⟨w, hw1, hw2, hsw⟩ := exists_other hsc hz1
  obtain ⟨w', hw'1, hw'2, htw⟩ := exists_other htc hz2
  have hww' : w ≠ w' := by
    intro h
    apply hst
    rw [hsw, htw, h]
  have hle := pair_radius_fiber gp ha hb hab r
  have hsub : ({z, w, w'} : Finset ℝ²) ⊆
      ((X.erase a).erase b).filter
        (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) r) := by
    rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨hzP, hr z hz1⟩
    · exact Finset.mem_filter.2 ⟨hssub hw1, hr w hw1⟩
    · exact Finset.mem_filter.2 ⟨htsub hw'1, hr' w' hw'1⟩
  have hcard3 : ({z, w, w'} : Finset ℝ²).card = 3 := by
    have h1 : z ∉ ({w, w'} : Finset ℝ²) := by
      intro h
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hw2 h.symm
      · exact hw'2 h.symm
    have h2 : w ∉ ({w'} : Finset ℝ²) := by
      intro h
      have : w = w' := by simpa using h
      exact hww' this
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have := Finset.card_le_card hsub
  rw [hcard3] at this
  omega

include hX37
/-- **THE PAIR-PENCIL CAP.** The full fibers of one pair pack two-at-a-time
into the 35 remaining points: at most 17 per pair. -/
theorem fullFibers_card_le_17 : (fullFibers X a b).card ≤ 17 := by
  have hcardP : ((X.erase a).erase b).card = 35 := card_P hX37 ha hb hab
  have hsub : ((fullFibers X a b).sigma (fun s => s)).image fiberSnd ⊆ (X.erase a).erase b := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨s, y⟩, hz, hzx⟩ := hx
    rw [Finset.mem_sigma] at hz
    obtain ⟨hs, hxy⟩ := hz
    have hxs : y ∈ s := hxy
    have hyy : y ∈ (X.erase a).erase b := fullFibers_subset hs hxs
    have hyx : y = x := hzx
    rw [← hyx]
    exact hyy
  have hinj : Set.InjOn fiberSnd ((fullFibers X a b).sigma (fun s => s)) := by
    intro p hp q hq heq
    obtain ⟨s, x⟩ := p
    obtain ⟨s', y⟩ := q
    rw [Finset.mem_coe] at hp hq
    rw [Finset.mem_sigma] at hp hq
    obtain ⟨hs, hxs⟩ := hp
    obtain ⟨hs', hys⟩ := hq
    have hxy : x = y := heq
    by_cases hss : s = s'
    · subst hss
      rw [hxy]
    · exfalso
      have hd := fullFibers_disjoint gp ha hb hab hs hs' hss
      rw [Finset.disjoint_left] at hd
      have hx' : x ∈ s := hxs
      have hy' : y ∈ s' := hys
      have hxy' : x ∈ s' := by rw [hxy]; exact hy'
      exact hd hx' hxy'
  have hsigma : ((fullFibers X a b).sigma (fun s => s)).card
      = (((fullFibers X a b).sigma (fun s => s)).image fiberSnd).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hle2 : (((fullFibers X a b).sigma (fun s => s)).image fiberSnd).card ≤ 35 := by
    rw [← hcardP]
    exact Finset.card_le_card hsub
  have hsum : ∑ s ∈ fullFibers X a b, s.card = (fullFibers X a b).card * 2 := by
    have hstep : ∑ s ∈ fullFibers X a b, s.card = ∑ _s ∈ fullFibers X a b, 2 :=
      Finset.sum_congr rfl (fun s hs => fullFibers_card hs)
    rw [hstep, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hcs : ((fullFibers X a b).sigma (fun s => s)).card = ∑ s ∈ fullFibers X a b, s.card :=
    Finset.card_sigma _ _
  omega

end

-- ============================================================================
-- Part 3: the Def'-term never truncates; census identity; Def' ≤ 22644
-- ============================================================================

/-- The third point of a 3-point set T over a 2-point base B (well defined:
T \ B is a singleton). -/
noncomputable def thirdPoint (B T : Finset ℝ²) : ℝ² :=
  if h : ∃! x, x ∈ T \ B then h.choose else Classical.arbitrary ℝ²

/-- The Def'-term count of the root statement, as a function of the pair B. -/
noncomputable def defCount (X : Finset ℝ²) (B : Finset ℝ²) : ℕ :=
  (Finset.filter (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
    ((X.powersetCard 3).filter (B ⊆ ·) ×ˢ (X.powersetCard 3).filter (B ⊆ ·))).card

/-- The fiber of a counted ordered pair: its unordered pair of third points
(= the full fiber) plus the third point of the second triangle (the ordering
slot). -/
noncomputable def fiberOf (a b : ℝ²) (p : Finset ℝ² × Finset ℝ²) :
    Sigma fun _ : Finset ℝ² => ℝ² :=
  Sigma.mk ({thirdPoint {a, b} p.1, thirdPoint {a, b} p.2} : Finset ℝ²)
    (thirdPoint {a, b} p.2)

def fiberFst : (Sigma fun _ : Finset ℝ² => ℝ²) → Finset ℝ²
  | Sigma.mk s _ => s

lemma thirdPoint_existsUnique {B T : Finset ℝ²} (hB : B ⊆ T) (hT : T.card = 3)
    (hB2 : B.card = 2) : ∃! x, x ∈ T \ B := by
  have hcard : (T \ B).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB, hT, hB2]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (T \ B).card)
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases Finset.card_eq_one.mp hcard with ⟨z, hz⟩
  have hx' : x ∈ ({z} : Finset ℝ²) := hz ▸ hx
  have hy' : y ∈ ({z} : Finset ℝ²) := hz ▸ hy
  simp at hx' hy'
  exact hy'.trans hx'.symm

lemma thirdPoint_mem {B T : Finset ℝ²} (hB : B ⊆ T) (hT : T.card = 3) (hB2 : B.card = 2) :
    thirdPoint B T ∈ T \ B := by
  have h := thirdPoint_existsUnique hB hT hB2
  have hd : thirdPoint B T = h.choose := dif_pos h
  rw [hd]
  exact h.choose_spec.1

lemma thirdPoint_unique {B T : Finset ℝ²} (hB : B ⊆ T) (hT : T.card = 3) (hB2 : B.card = 2)
    {x : ℝ²} (hx : x ∈ T \ B) : x = thirdPoint B T := by
  have h := thirdPoint_existsUnique hB hT hB2
  have hd : thirdPoint B T = h.choose := dif_pos h
  rw [hd]
  exact h.unique hx h.choose_spec.1

lemma eq_insert_thirdPoint {B T : Finset ℝ²} (hB : B ⊆ T) (hT : T.card = 3) (hB2 : B.card = 2) :
    T = insert (thirdPoint B T) B := by
  have hx := thirdPoint_mem hB hT hB2
  have hsd : T \ B = {thirdPoint B T} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy => thirdPoint_unique hB hT hB2 hy⟩
  calc T = T \ B ∪ B := (Finset.sdiff_union_of_subset hB).symm
    _ = {thirdPoint B T} ∪ B := by rw [hsd]
    _ = insert (thirdPoint B T) B := by ext w; simp

/-- **The Def'-term never truncates under general position:** each count is
at most 34 = 2 * 17, the pair-pencil cap. -/
theorem defCount_le_34 (X : Finset ℝ²) (hX37 : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (B : Finset ℝ²) (hB : B ∈ X.powersetCard 2) :
    defCount X B ≤ 34 := by
  obtain ⟨a, b, hab, hBab⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hB).2
  subst hBab
  have hB2 : ({a, b} : Finset ℝ²).card = 2 := Finset.card_pair hab
  have hsubX : ({a, b} : Finset ℝ²) ⊆ X := (Finset.mem_powersetCard.mp hB).1
  have haX : a ∈ X := hsubX (by simp)
  have hbX : b ∈ X := hsubX (by simp)
  set S := (X.powersetCard 3).filter (({a, b} : Finset ℝ²) ⊆ ·) with hSdef
  set K := (S ×ˢ S).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r) with hKdef
  have hgoal : defCount X {a, b} = K.card := rfl
  -- the third-point pair of any counted ordered pair is a full fiber
  have key : ∀ (T U : Finset ℝ²), T ∈ S → U ∈ S → T ≠ U →
      (∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) →
      fiberOf a b (T, U) ∈ (fullFibers X a b).sigma (fun s => s) := by
    intro T U hT hU hne hex
    obtain ⟨hT3, hTB⟩ := Finset.mem_filter.mp hT
    obtain ⟨hU3, hUB⟩ := Finset.mem_filter.mp hU
    obtain ⟨r, hrT, hrU⟩ := hex
    have hT3c : T.card = 3 := (Finset.mem_powersetCard.mp hT3).2
    have hU3c : U.card = 3 := (Finset.mem_powersetCard.mp hU3).2
    have hTX : T ⊆ X := (Finset.mem_powersetCard.mp hT3).1
    have hUX : U ⊆ X := (Finset.mem_powersetCard.mp hU3).1
    obtain ⟨hxT1, hxT2⟩ := Finset.mem_sdiff.mp (thirdPoint_mem hTB hT3c hB2)
    obtain ⟨hxU1, hxU2⟩ := Finset.mem_sdiff.mp (thirdPoint_mem hUB hU3c hB2)
    have eT : T = insert (thirdPoint {a, b} T) {a, b} :=
      eq_insert_thirdPoint hTB hT3c hB2
    have eU : U = insert (thirdPoint {a, b} U) {a, b} :=
      eq_insert_thirdPoint hUB hU3c hB2
    have hne' : thirdPoint {a, b} T ≠ thirdPoint {a, b} U := by
      intro h; apply hne; rw [eT, eU, h]
    have pxT : thirdPoint {a, b} T ∈ (X.erase a).erase b := by
      have h1 : thirdPoint {a, b} T ∈ X := hTX hxT1
      have h2 : thirdPoint {a, b} T ∉ ({a, b} : Finset ℝ²) := hxT2
      have h3 : thirdPoint {a, b} T ≠ a := fun h => h2 (by rw [h]; simp)
      have h4 : thirdPoint {a, b} T ≠ b := fun h => h2 (by rw [h]; simp)
      exact mem_P h1 h3 h4
    have pxU : thirdPoint {a, b} U ∈ (X.erase a).erase b := by
      have h1 : thirdPoint {a, b} U ∈ X := hUX hxU1
      have h2 : thirdPoint {a, b} U ∉ ({a, b} : Finset ℝ²) := hxU2
      have h3 : thirdPoint {a, b} U ≠ a := fun h => h2 (by rw [h]; simp)
      have h4 : thirdPoint {a, b} U ≠ b := fun h => h2 (by rw [h]; simp)
      exact mem_P h1 h3 h4
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?sub, ?card⟩, ⟨r, ?pred⟩⟩, ?snd⟩
    · show ({thirdPoint {a, b} T, thirdPoint {a, b} U} : Finset ℝ²) ⊆ (X.erase a).erase b
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨pxT, pxU⟩
    · exact Finset.card_pair hne'
    · show ∀ y ∈ ({thirdPoint {a, b} T, thirdPoint {a, b} U} : Finset ℝ²),
        OnCircleOfRadius (insert y ({a, b} : Finset ℝ²)) r
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · show OnCircleOfRadius (insert (thirdPoint {a, b} T) ({a, b} : Finset ℝ²)) r
        rw [← eT]; exact hrT
      · show OnCircleOfRadius (insert (thirdPoint {a, b} U) ({a, b} : Finset ℝ²)) r
        rw [← eU]; exact hrU
    · show thirdPoint {a, b} U ∈ ({thirdPoint {a, b} T, thirdPoint {a, b} U} : Finset ℝ²)
      simp
  -- injectivity of the fiber map on counted pairs
  have hinj : Set.InjOn (fiberOf a b) (K : Set (Finset ℝ² × Finset ℝ²)) := by
    intro p hp q hq heq
    have hpF := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hqF := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpF.1
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqF.1
    obtain ⟨hp1c, hp1B⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2c, hp2B⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hq1c, hq1B⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2c, hq2B⟩ := Finset.mem_filter.mp hq2
    have hpne : p.2 ≠ p.1 := hpF.2.1
    have pc1 : p.1.card = 3 := (Finset.mem_powersetCard.mp hp1c).2
    have pc2 : p.2.card = 3 := (Finset.mem_powersetCard.mp hp2c).2
    have qc1 : q.1.card = 3 := (Finset.mem_powersetCard.mp hq1c).2
    have qc2 : q.2.card = 3 := (Finset.mem_powersetCard.mp hq2c).2
    have e1 : p.1 = insert (thirdPoint {a, b} p.1) {a, b} :=
      eq_insert_thirdPoint hp1B pc1 hB2
    have e2 : p.2 = insert (thirdPoint {a, b} p.2) {a, b} :=
      eq_insert_thirdPoint hp2B pc2 hB2
    have e1' : q.1 = insert (thirdPoint {a, b} q.1) {a, b} :=
      eq_insert_thirdPoint hq1B qc1 hB2
    have e2' : q.2 = insert (thirdPoint {a, b} q.2) {a, b} :=
      eq_insert_thirdPoint hq2B qc2 hB2
    have hfst : ({thirdPoint {a, b} p.1, thirdPoint {a, b} p.2} : Finset ℝ²)
        = {thirdPoint {a, b} q.1, thirdPoint {a, b} q.2} := congrArg fiberFst heq
    have hsnd : thirdPoint {a, b} p.2 = thirdPoint {a, b} q.2 := congrArg fiberSnd heq
    have hq2' : q.2 = p.2 := by rw [e2', ← hsnd, ← e2]
    have hp1' : p.1 = q.1 := by
      have hmem : thirdPoint {a, b} p.1 ∈ ({thirdPoint {a, b} q.1, thirdPoint {a, b} q.2} : Finset ℝ²) := by
        rw [← hfst]
        simp
      rw [← hsnd] at hmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rw [e1, e1', h]
      · exfalso
        apply hpne
        rw [e1, h, ← e2]
    exact Prod.ext hp1' hq2'.symm
  have himg : K.card = (K.image (fiberOf a b)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hsub : K.image (fiberOf a b) ⊆ (fullFibers X a b).sigma (fun s => s) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    subst hpx
    have hpF := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpF.1
    obtain ⟨hp1c, hp1B⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2c, hp2B⟩ := Finset.mem_filter.mp hp2
    exact key p.1 p.2 (Finset.mem_filter.mpr ⟨hp1c, hp1B⟩)
      (Finset.mem_filter.mpr ⟨hp2c, hp2B⟩) (Ne.symm hpF.2.1) hpF.2.2
  have h17 := fullFibers_card_le_17 hX37 gp haX hbX hab
  calc defCount X {a, b}
      = K.card := hgoal
    _ = (K.image (fiberOf a b)).card := himg
    _ ≤ ((fullFibers X a b).sigma (fun s => s)).card := Finset.card_le_card hsub
    _ = ∑ s ∈ fullFibers X a b, s.card := Finset.card_sigma _ _
    _ = (fullFibers X a b).card * 2 := by
        rw [Finset.sum_congr rfl (fun s hs => fullFibers_card hs), Finset.sum_const, nsmul_eq_mul,
          Nat.cast_id]
    _ ≤ 17 * 2 := by omega
    _ = 34 := by norm_num

theorem card_powersetCard_666 {X : Finset ℝ²} (hX37 : X.card = 37) :
    (X.powersetCard 2).card = 666 := by
  rw [Finset.card_powersetCard, hX37]
  decide

theorem def'_le_22644 {X : Finset ℝ²} (hX37 : X.card = 37)
    (_gp : InGeneralPosition (X : Set ℝ²)) :
    (∑ B ∈ X.powersetCard 2, (34 - defCount X B)) ≤ 22644 := by
  calc (∑ B ∈ X.powersetCard 2, (34 - defCount X B))
      ≤ ∑ _B ∈ X.powersetCard 2, 34 :=
        Finset.sum_le_sum (fun B _ => Nat.sub_le 34 (defCount X B))
    _ = (X.powersetCard 2).card * 34 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = 666 * 34 := by rw [card_powersetCard_666 hX37]
    _ = 22644 := by norm_num

theorem census_identity {X : Finset ℝ²} (hX37 : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) :
    (∑ B ∈ X.powersetCard 2, defCount X B) +
        (∑ B ∈ X.powersetCard 2, (34 - defCount X B)) = 666 * 34 := by
  calc (∑ B ∈ X.powersetCard 2, defCount X B) + (∑ B ∈ X.powersetCard 2, (34 - defCount X B))
      = ∑ B ∈ X.powersetCard 2, (defCount X B + (34 - defCount X B)) := Finset.sum_add_distrib.symm
    _ = ∑ B ∈ X.powersetCard 2, 34 :=
        Finset.sum_congr rfl (fun B hB => by
          have := defCount_le_34 X hX37 gp B hB
          omega)
    _ = (X.powersetCard 2).card * 34 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = 666 * 34 := by rw [card_powersetCard_666 hX37]

end

end OMA.PairPencil827
