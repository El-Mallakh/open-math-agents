import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t337 scratch: kernelization of the pair-slot bound `d_a(rho) <= 36`

Census quantity from the t336 budget analysis: for a point a in X and radius rho,
`d_a(rho)` = number of triples of X of circumradius rho through a. The bound
(pure counting on top of the split-fiber bound):

  each triple T = {a, b, c} counted by d_a(rho) consumes TWO pair-slots {a,b}
  and {a,c}; by `pair_radius_fiber` (t333), for fixed b there are at most TWO
  points c with OnCircleOfRadius {a,b,c} rho (<= 2 radius-rho circles through
  {a,b}, each holding <= 1 further point of X under GP). Double counting:
  sum_{b in X \ a} #{T : a,b in T, rad T = rho} = 2 d_a(rho) <= 2 (|X| - 1)
  = 72, hence d_a(rho) <= 36 for |X| = 37 (in general |X| - 1).

Structure: `fiber_card_le` (per-b bound <= 2 via inclusion into the image of
the split-fiber set under c |-> insert c {a,b}), `two_mul_da` (the double-
counting identity on the filtered product (X\a) x F), `da_le` (assembly with
card X = 37). The helpers `two_distances_dz` / `no_four_on_circle` /
`pair_radius_fiber` are VERBATIM copies from `OMA.Fiber827` (t333) to keep
this file standalone for scratch compilation; the leaf splice reuses the
leaf's existing copies (no duplication there).
-/

namespace OMA.Da36_827

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Two points equidistant (r, s) from two distinct points: at most two positions.
@DavidZag lineage. -/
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

/-- For distinct u != v in X and radius rho, at most two points x outside {u,v}
form a triangle {u,v,x} of circumradius rho. -/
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

/-- `d_a(rho)`: number of circumradius-rho triples of X through `a` (t336 census).
(Noncomputable: the radius predicate is classically decidable only.) -/
noncomputable def da (X : Finset ℝ²) (a : ℝ²) (ρ : ℝ) : ℕ :=
  ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card

/-- **Per-pair fiber bound (census).** At most two radius-rho triples through BOTH
a and b: the third point c of any such triple T = {a,b,c} lies in the split-fiber
set through {a,b}, and T is in the image of that set under c |-> insert c {a,b}. -/
lemma fiber_card_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (ρ : ℝ) :
    ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card ≤ 2 := by
  have hkey := pair_radius_fiber gp ha hb hab ρ
  have hcard2 : ({a, b} : Finset ℝ²).card = 2 := by
    rw [show ({a, b} : Finset ℝ²) = insert a ({b} : Finset ℝ²) from rfl,
        card_insert_of_notMem (by simpa using hab), card_singleton]
  have hsub : ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)) ⊆
      ((((X.erase a).erase b).filter
          (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ)).image
        (fun c => insert c ({a, b} : Finset ℝ²))) := by
    intro T hT
    obtain ⟨hF, hbT⟩ := mem_filter.mp hT
    obtain ⟨hT3, haT, hOT⟩ := mem_filter.mp hF
    obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
    have hsubab : ({a, b} : Finset ℝ²) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact haT
      · exact hbT
    have hsd : (T \ ({a, b} : Finset ℝ²)).card = 1 := by
      rw [card_sdiff, Finset.inter_eq_left.mpr hsubab, hTc, hcard2]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsd
    obtain ⟨hcT, hcn⟩ := mem_sdiff.mp (by rw [hc]; exact mem_singleton_self c)
    have hca : c ≠ a := by
      intro h; rw [h] at hcn; exact hcn (by simp)
    have hcb : c ≠ b := by
      intro h; rw [h] at hcn; exact hcn (by simp)
    have hTeq : T = insert c ({a, b} : Finset ℝ²) := by
      ext x
      constructor
      · intro hxT
        by_cases hxab : x ∈ ({a, b} : Finset ℝ²)
        · simp only [mem_insert, mem_singleton] at hxab ⊢
          rcases hxab with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · have hxd : x ∈ T \ ({a, b} : Finset ℝ²) := mem_sdiff.mpr ⟨hxT, hxab⟩
          rw [hc] at hxd
          simp only [mem_singleton] at hxd
          simp only [mem_insert, mem_singleton]
          exact Or.inl hxd
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hcT
        · exact haT
        · exact hbT
    have hcS : c ∈ ((X.erase a).erase b).filter
        (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ) := by
      refine mem_filter.mpr ⟨?_, ?_⟩
      · refine mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hTX hcT⟩⟩
      · rw [← hTeq]
        exact hOT
    exact mem_image.mpr ⟨c, hcS, hTeq.symm⟩
  calc ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card
      ≤ ((((X.erase a).erase b).filter
          (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ)).image
        (fun c => insert c ({a, b} : Finset ℝ²))).card := card_le_card hsub
    _ ≤ (((X.erase a).erase b).filter
          (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ)).card := card_image_le
    _ ≤ 2 := hkey

/-- **Double counting.** The sum over b in X \ {a} of the per-b fiber counts
equals 2 d_a(rho): each radius-rho triple through a is counted once per one of
its two other points. -/
lemma two_mul_da {X : Finset ℝ²} {a : ℝ²} (ρ : ℝ) :
    ∑ b ∈ X.erase a, ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card
      = 2 * ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card := by
  set F := (X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)
  set P := ((X.erase a) ×ˢ F).filter (fun q => q.1 ∈ q.2) with hPdef
  have hP1 : P.card = ∑ b ∈ X.erase a, ((F.filter (fun T => b ∈ T)).card) := by
    have hbi : P = (X.erase a).biUnion (fun b => ({b} : Finset ℝ²) ×ˢ (F.filter (fun T => b ∈ T))) := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq' : q ∈ (X.erase a ×ˢ F).filter (fun r => r.1 ∈ r.2) := by
          rw [← hPdef]; exact hq
        obtain ⟨hqP, hqx⟩ := mem_filter.mp hq'
        obtain ⟨hqX, hqF⟩ := mem_product.mp hqP
        exact mem_biUnion.mpr ⟨q.1, hqX,
          mem_product.mpr ⟨mem_singleton.mpr rfl, mem_filter.mpr ⟨hqF, hqx⟩⟩⟩
      · intro hq
        obtain ⟨b, hb, hqb⟩ := mem_biUnion.mp hq
        obtain ⟨hb1, hb2⟩ := mem_product.mp hqb
        have hxb : q.1 = b := mem_singleton.mp hb1
        obtain ⟨hbF, hbx⟩ := mem_filter.mp hb2
        rw [hPdef]
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨by rw [hxb]; exact hb, hbF⟩, by rw [hxb]; exact hbx⟩
    rw [hbi, card_biUnion]
    · refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [card_product, card_singleton, one_mul]
    · intro b₁ hb₁ b₂ hb₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq₁ hq₂
      have h1 : q.1 = b₁ := mem_singleton.mp (mem_product.mp hq₁).1
      have h2 : q.1 = b₂ := mem_singleton.mp (mem_product.mp hq₂).1
      exact hne (h1.symm.trans h2)
  have hP2 : P.card = ∑ T ∈ F, ((X.erase a).filter (fun b => b ∈ T)).card := by
    have hbi2 : P = F.biUnion (fun T =>
        ((X.erase a).filter (fun b => b ∈ T)) ×ˢ ({T} : Finset (Finset ℝ²))) := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq' : q ∈ (X.erase a ×ˢ F).filter (fun r => r.1 ∈ r.2) := by
          rw [← hPdef]; exact hq
        obtain ⟨hqP, hqx⟩ := mem_filter.mp hq'
        obtain ⟨hqX, hqF⟩ := mem_product.mp hqP
        exact mem_biUnion.mpr ⟨q.2, hqF,
          mem_product.mpr ⟨mem_filter.mpr ⟨hqX, hqx⟩, mem_singleton.mpr rfl⟩⟩
      · intro hq
        obtain ⟨U, hU, hqU⟩ := mem_biUnion.mp hq
        obtain ⟨hqU1, hqU2⟩ := mem_product.mp hqU
        have hUq : q.2 = U := mem_singleton.mp hqU2
        obtain ⟨hqX, hqU⟩ := mem_filter.mp hqU1
        rw [hPdef]
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨hqX, by rw [hUq]; exact hU⟩, by rw [hUq]; exact hqU⟩
    rw [hbi2, card_biUnion]
    · refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [card_product, card_singleton, mul_one]
    · intro T₁ hT₁ T₂ hT₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq₁ hq₂
      have h1 : q.2 = T₁ := mem_singleton.mp (mem_product.mp hq₁).2
      have h2 : q.2 = T₂ := mem_singleton.mp (mem_product.mp hq₂).2
      exact hne (h1.symm.trans h2)
  have h3 : ∀ T ∈ F, ((X.erase a).filter (fun b => b ∈ T)).card = 2 := by
    intro T hT
    obtain ⟨hT3, haT, _⟩ := mem_filter.mp hT
    obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
    have hfeq : (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
      ext x
      constructor
      · intro hx
        have hx1 : x ∈ X.erase a := (mem_filter.mp hx).1
        have hx2 : x ∈ T := (mem_filter.mp hx).2
        exact mem_erase.mpr ⟨(mem_erase.mp hx1).1, hx2⟩
      · intro hx
        have hne : x ≠ a := (mem_erase.mp hx).1
        have hxT : x ∈ T := (mem_erase.mp hx).2
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hTX hxT⟩, hxT⟩
    rw [hfeq, card_erase_of_mem haT, hTc]
  calc ∑ b ∈ X.erase a, ((F.filter (fun T => b ∈ T)).card)
      = P.card := hP1.symm
    _ = ∑ T ∈ F, ((X.erase a).filter (fun b => b ∈ T)).card := hP2
    _ = ∑ _T ∈ F, 2 := Finset.sum_congr rfl h3
    _ = 2 * F.card := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- **The pair-slot bound (kernel form of the t336 census item).** For a 37-point
GP set X, each point a and radius rho: at most 36 = |X| - 1 radius-rho triples
of X pass through a. -/
theorem da_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a : ℝ²} (ha : a ∈ X)
    (hX : X.card = 37) (ρ : ℝ) :
    ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card ≤ 36 := by
  have h1 := @two_mul_da X a ρ
  have h2 : ∑ b ∈ X.erase a, ((((X.powersetCard 3).filter
        (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card ≤ ∑ _b ∈ X.erase a, 2 :=
    Finset.sum_le_sum (fun b hb =>
      fiber_card_le gp ha (mem_erase.mp hb).2 (Ne.symm (mem_erase.mp hb).1) ρ)
  have h3 : ∑ _b ∈ X.erase a, (2 : ℕ) = 72 := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem ha, hX]
    norm_num
  omega

theorem da_le' {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a : ℝ²} (ha : a ∈ X)
    (hX : X.card = 37) (ρ : ℝ) : da X a ρ ≤ 36 :=
  da_le gp ha hX ρ

#print axioms OMA.Da36_827.fiber_card_le
#print axioms OMA.Da36_827.two_mul_da
#print axioms OMA.Da36_827.da_le

end OMA.Da36_827
