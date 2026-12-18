import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t334 scratch: twin rigidity (Route A collision taxonomy).

Fiber827 block copied verbatim from the leaf; the new Rigidity827 block
layers the fiber-saturation consequences on top.
-/

namespace OMA.Fiber827

open Finset EuclideanGeometry Erdos827
open scoped Classical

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

/-- **Aggregate form - the "12 affected per radius" bound.** For a mono-K4 candidate
Q in X and radius rho: at most 12 points outside Q are rho-poisoned through Q-edges
(6 edges x 2, by pair_radius_fiber). The Y-restriction to the three edges of one
face gives <= 6 by the identical argument on a 3-edge subfamily. -/
theorem poisoned_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) (ρ : ℝ) :
    ((X \ Q).filter (fun x => ∃ B ∈ Q.powersetCard 2,
        OnCircleOfRadius (insert x B) ρ)).card ≤ 12 := by
  have fib (B : Finset ℝ²) (hB : B ∈ Q.powersetCard 2) :
      (((X \ Q).filter (fun x => OnCircleOfRadius (insert x B) ρ))).card ≤ 2 := by
    obtain ⟨hBQ, hBc⟩ := mem_powersetCard.mp hB
    obtain ⟨u, v, huv, hBuv⟩ := Finset.card_eq_two.mp hBc
    subst hBuv
    have huX : u ∈ X := hQX (hBQ (by simp))
    have hvX : v ∈ X := hQX (hBQ (by simp))
    have hle := pair_radius_fiber gp huX hvX huv ρ
    have hsub : ((X \ Q).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)) ⊆
        ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      obtain ⟨hxX, hxQ⟩ := mem_sdiff.mp hx1
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hxX⟩⟩, hx2⟩
      · intro he; subst he; exact hxQ (hBQ (by simp))
      · intro he; subst he; exact hxQ (hBQ (by simp))
    exact (card_le_card hsub).trans hle

  calc ((X \ Q).filter (fun x => ∃ B ∈ Q.powersetCard 2,
          OnCircleOfRadius (insert x B) ρ)).card
      ≤ ((Q.powersetCard 2).biUnion
          (fun B => (X \ Q).filter (fun x => OnCircleOfRadius (insert x B) ρ))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxXQ, hrest⟩ := mem_filter.mp hx
        obtain ⟨B, hB, hO⟩ := hrest
        exact mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hxXQ, hO⟩⟩
    _ ≤ ∑ B ∈ Q.powersetCard 2,
          (((X \ Q).filter (fun x => OnCircleOfRadius (insert x B) ρ))).card := card_biUnion_le
    _ ≤ ∑ _B ∈ Q.powersetCard 2, 2 := sum_le_sum (fun B hB => fib B hB)
    _ = 12 := by
        rw [sum_const, smul_eq_mul]
        have h6 : (Q.powersetCard 2).card = 6 := by rw [card_powersetCard, hQ4]; decide
        rw [h6]

end OMA.Fiber827

namespace OMA.Rigidity827

open Finset EuclideanGeometry Erdos827
open scoped Classical

-- t334: twin rigidity. Every Route A collision is a FIBER-SATURATING twin event:
-- two points completing one pair at one radius exhaust the (<= 2) fiber of that
-- pair at that radius (pair_radius_fiber). Consequences kernelled here:
--  (1) triple_completion_exclusion - three distinct points never complete a
--      common pair at a common radius. The clause's `hno3` hypothesis is thus a
--      THEOREM of general position (face_triple_no_common_radius).
--  (2) twin_fiber_pinned - an edge-collision pins the fiber exactly (no third).
--  (3) structured_radii_ne - the two structured radii c1, c2 of a 249-filter
--      pair are necessarily distinct (B1, B2 disjoint would give 3 completers).

/-- **Twin rigidity.** Three distinct points of X never complete a common pair
{u, v} of X at a common radius: the rho-fiber of {u,v} (points x with {u,v,x} of
circumradius rho) has at most 2 elements (pair_radius_fiber), so three completers
are impossible. -/
theorem triple_completion_exclusion {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v z0 z1 z2 : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hz0 : z0 ∈ X) (hz1 : z1 ∈ X) (hz2 : z2 ∈ X)
    (h0u : z0 ≠ u) (h0v : z0 ≠ v) (h1u : z1 ≠ u) (h1v : z1 ≠ v)
    (h2u : z2 ≠ u) (h2v : z2 ≠ v)
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) (ρ : ℝ) :
    ¬ (OnCircleOfRadius (insert z0 ({u, v} : Finset ℝ²)) ρ
      ∧ OnCircleOfRadius (insert z1 ({u, v} : Finset ℝ²)) ρ
      ∧ OnCircleOfRadius (insert z2 ({u, v} : Finset ℝ²)) ρ) := by
  intro h
  obtain ⟨h0, h1, h2⟩ := h
  have hle := OMA.Fiber827.pair_radius_fiber gp hu hv huv ρ
  have m0 : z0 ∈ ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h0v, mem_erase.mpr ⟨h0u, hz0⟩⟩, h0⟩
  have m1 : z1 ∈ ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h1v, mem_erase.mpr ⟨h1u, hz1⟩⟩, h1⟩
  have m2 : z2 ∈ ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2v, mem_erase.mpr ⟨h2u, hz2⟩⟩, h2⟩
  have hsub : ({z0, z1, z2} : Finset ℝ²) ⊆
      ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
  have hcard : ({z0, z1, z2} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem (by
          intro hm
          simp at hm
          tauto),
        card_insert_of_notMem (by
          intro hm
          simp at hm
          tauto),
        card_singleton]
  have h3 : 3 ≤ 2 := by
    rw [← hcard]
    exact (card_le_card hsub).trans hle
  exact absurd h3 (by decide)

/-- **The `hno3` clause hypothesis is automatic.** For any distinct q0, q1, q2 of X
and any pair x != y of X, the three face triples {q0,x,y}, {q1,x,y}, {q2,x,y} never
share a radius (twin rigidity). The 561-family counting may use it freely. -/
theorem face_triple_no_common_radius {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {q0 q1 q2 x y : ℝ²} (hq0 : q0 ∈ X) (hq1 : q1 ∈ X) (hq2 : q2 ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h12 : q1 ≠ q2)
    (h0x : q0 ≠ x) (h0y : q0 ≠ y) (h1x : q1 ≠ x) (h1y : q1 ≠ y) (h2x : q2 ≠ x) (h2y : q2 ≠ y) :
    ∀ c : ℝ, ¬ (OnCircleOfRadius {q0, x, y} c ∧ OnCircleOfRadius {q1, x, y} c
      ∧ OnCircleOfRadius {q2, x, y} c) := by
  intro c hc
  exact triple_completion_exclusion gp hx hy hxy hq0 hq1 hq2 h0x h0y h1x h1y h2x h2y h01 h02 h12 c hc

/-- **Edge-collision pinning.** If x != y both complete the pair {u,v} at radius
rho, then no third point z completes {u,v} at rho: the collision exhausts the
fiber (size <= 2). Route A E-type collisions are exactly these saturating events. -/
theorem twin_fiber_pinned {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v x y z : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ρ : ℝ)
    (hcx : OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)
    (hcy : OnCircleOfRadius (insert y ({u, v} : Finset ℝ²)) ρ) :
    ¬ OnCircleOfRadius (insert z ({u, v} : Finset ℝ²)) ρ := by
  intro hcz
  exact triple_completion_exclusion gp hu hv huv hx hy hz hxu hxv hyu hyv hzu hzv hxy hxz hyz ρ
    ⟨hcx, hcy, hcz⟩

/-- **Structured radii are distinct.** For a 249-filter pair {x,y} with disjoint
Q-edge completer sets B1 (radius c1) and B2 (radius c2), necessarily c1 != c2:
otherwise two completers from B1 plus one from B2 (disjointness gives distinctness)
are three points completing {x,y} at one radius - twin rigidity. -/
theorem structured_radii_ne {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) {B1 B2 : Finset ℝ²}
    (hB1 : B1 ∈ Q.powersetCard 2) (hB2 : B2 ∈ Q.powersetCard 2)
    (hdisj : Disjoint B1 B2) {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hcx : x ∉ Q) (hcy : y ∉ Q) (c1 c2 : ℝ)
    (hf1 : ∀ u ∈ B1, OnCircleOfRadius {u, x, y} c1)
    (hf2 : ∀ v ∈ B2, OnCircleOfRadius {v, x, y} c2) :
    c1 ≠ c2 := by
  intro heq
  obtain ⟨hB1Q, hB1c⟩ := mem_powersetCard.mp hB1
  obtain ⟨hB2Q, hB2c⟩ := mem_powersetCard.mp hB2
  obtain ⟨u0, u1, hu01, rfl⟩ := Finset.card_eq_two.mp hB1c
  obtain ⟨v0, v1, hv01, rfl⟩ := Finset.card_eq_two.mp hB2c
  have hu0Q : u0 ∈ Q := hB1Q (show u0 ∈ ({u0, u1} : Finset ℝ²) by simp)
  have hu1Q : u1 ∈ Q := hB1Q (show u1 ∈ ({u0, u1} : Finset ℝ²) by simp)
  have hv0Q : v0 ∈ Q := hB2Q (show v0 ∈ ({v0, v1} : Finset ℝ²) by simp)
  have hu0X : u0 ∈ X := hQX hu0Q
  have hu1X : u1 ∈ X := hQX hu1Q
  have hv0X : v0 ∈ X := hQX hv0Q
  have hu0x : u0 ≠ x := fun h => hcx (h ▸ hu0Q)
  have hu0y : u0 ≠ y := fun h => hcy (h ▸ hu0Q)
  have hu1x : u1 ≠ x := fun h => hcx (h ▸ hu1Q)
  have hu1y : u1 ≠ y := fun h => hcy (h ▸ hu1Q)
  have hv0x : v0 ≠ x := fun h => hcx (h ▸ hv0Q)
  have hv0y : v0 ≠ y := fun h => hcy (h ▸ hv0Q)
  have hu0v0 : u0 ≠ v0 := by
    intro h
    have hmv : u0 ∈ ({v0, v1} : Finset ℝ²) := by rw [h]; simp
    exact Finset.disjoint_left.mp hdisj (show u0 ∈ ({u0, u1} : Finset ℝ²) by simp) hmv
  have hu1v0 : u1 ≠ v0 := by
    intro h
    have hmv : u1 ∈ ({v0, v1} : Finset ℝ²) := by rw [h]; simp
    exact Finset.disjoint_left.mp hdisj (show u1 ∈ ({u0, u1} : Finset ℝ²) by simp) hmv
  have h0 : OnCircleOfRadius (insert u0 ({x, y} : Finset ℝ²)) c1 := hf1 u0 (by simp)
  have h1 : OnCircleOfRadius (insert u1 ({x, y} : Finset ℝ²)) c1 := hf1 u1 (by simp)
  have h2 : OnCircleOfRadius (insert v0 ({x, y} : Finset ℝ²)) c2 := hf2 v0 (by simp)
  rw [← heq] at h2
  exact triple_completion_exclusion gp hx hy hxy hu0X hu1X hv0X
    hu0x hu0y hu1x hu1y hv0x hv0y hu01 hu0v0 hu1v0 c1 ⟨h0, h1, h2⟩

end OMA.Rigidity827

#print axioms OMA.Rigidity827.triple_completion_exclusion
#print axioms OMA.Rigidity827.face_triple_no_common_radius
#print axioms OMA.Rigidity827.twin_fiber_pinned
#print axioms OMA.Rigidity827.structured_radii_ne
