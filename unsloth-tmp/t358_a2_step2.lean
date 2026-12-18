import Mathlib

/-!
# t358: A2 merge-argument STEP 2 - the parallelogram closing and the
# complete-type impossibility (El-Mallakh lane, Erdos827...n_five_le...H4.R1.H3)

## The two theorems (numerically verified this turn, t358_starcycle_numerics.py)

**Theorem 1 (`star_cycle_parallelogram`).** The e-star + 4-cycle fiber forces
the 4-cycle points into a PARALLELOGRAM. F2 = {{e,v1,v2},{e,v2,v3},{e,v3,v4},
{e,v4,v1}} all on radius-R circles: consecutive triples share a pair {e,vi};
the center dichotomy (t357 `center_eq_or_eq_add_sub`) + no-4-concyclic force
each next center to be the POINT REFLECTION of the previous one across the
midpoint of {e,vi} (equal centers would make 4 points concyclic). Around the
cycle the reflections compose to a translation by (v1 - v2 + v3 - v4), so the
closing step forces v1 + v3 = v2 + v4: the diagonals of the 4-cycle bisect
each other. NUMERICS (b): 2000/2000 chain-sampled star-cycle fibers satisfy
the identity exactly.

**Theorem 2 (`no_complete_on_parallelogram`).** A COMPLETE-type fiber (all
four triples of a 4-set at a common radius) on a parallelogram is IMPOSSIBLE
under no-4-concyclic. The center graph of a complete type is K4 (every pair
of S1 lies in exactly 2 members, centers related by mirrors); the 3-cycle
o123 -o124- o134- o123 (mirrors across {v1,v2}, {v1,v4}, {v1,v3}) forces
2*o123 = v1+v2+v3-v4, and the parallelogram identity v1+v3 = v2+v4 collapses
this to o123 = v2 - but v2 is a VERTEX of the triple T123 = {v1,v2,v3}, so
R = dist(v2, o123) = 0 = dist(v1, v2), contradicting v1 != v2.
NUMERICS (c): 3000 random parallelograms - the 4 triple circumradii are never
all equal; the explicit rectangle controls give all-equal + concyclic (the
boundary is sharp: equal radii <=> rectangle <=> concyclic, and no-4-concyclic
exactly excludes it).

## Why this closes A2's F1 = orbit-6 case (map correction vs t357)

t357's residual said "kill the orbit-4 star-cycle class". NUMERICS (a)
corrects the map: the star-cycle class is REALIZABLE STANDALONE - {0,u,v,w}
concyclic on circle(c,r2) (|c| = r2), X = {0,u,v,u-w,v-w}, F2 =
{{0,u,v},{0,v,v-w},{0,u-w,v-w},{0,u,u-w}} all at radius r2 (centers chained
by mirrors c, v-c, c-w, u-c); 2000/2000 GP-valid X, and no complete-type
4-subset and no r1 != r2 4-family among the other 6 triples (0 hits).
The kill is instead the F1 x F2 INTERACTION, exactly as t358 proves:
  F1 = complete type on S1  =>  F2 = {e} u 4-cycle on S1 (t357 forced
  complement, exhaustively verified)  =>  S1 parallelogram (Theorem 1)
  =>  complete type on a parallelogram (Theorem 2)  =>  FALSE.
So the (C)-skeleton axiom `no_442` loses its hardest case; the residual is
now only the spread classes (orbits 2/3 realizability, t350 mirror-maximality)
and the orbit-4 x spread mixed cases.

## Toolkit

Verbatim copy of the t357 probe's self-contained toolkit (Pt, sqdist,
NoConcyclic4, eq_smul_perp_of_inner_zero, sq_zero, center_eq_or_eq_add_sub) -
the t357 r1/r2 error classes are respected: sqdist unfolded at TOP level only;
no `pow_eq_zero`/`sq_eq_sq_iff` (unknown in this pin); trans-direction
disciplined; division identities via field_simp/ring.
-/ 

namespace OMA.T358

/-- A point of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared distance. -/
def sqdist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- No four points on one circle (sqdist form; content-identical to the
(C)-skeleton GP second clause via dist p o = r <-> sqdist o p = r^2). -/
def NoConcyclic4 (a b c d : Pt) : Prop :=
  ¬ ∃ (o : Pt) (R : ℝ), sqdist o a = R ∧ sqdist o b = R ∧ sqdist o c = R ∧ sqdist o d = R

/-- A vector orthogonal to a nonzero direction in R^2 is a multiple of its
perpendicular. -/
lemma eq_smul_perp_of_inner_zero {c1 c2 d1 d2 : ℝ} (hd : d1 ≠ 0 ∨ d2 ≠ 0)
    (h : c1 * d1 + c2 * d2 = 0) :
    ∃ t : ℝ, c1 = t * (-d2) ∧ c2 = t * d1 := by
  rcases eq_or_ne d2 0 with h0 | h0
  · -- d2 = 0: then d1 != 0 and c1 = 0; take t = c2 / d1
    have hd1 : d1 ≠ 0 := by
      rcases hd with h1 | h1
      · exact h1
      · exact absurd h0 h1
    have hc1 : c1 = 0 := by
      have hcd : c1 * d1 = 0 := by linear_combination h - c2 * h0
      exact (mul_eq_zero.mp hcd).resolve_right hd1
    refine ⟨c2 / d1, ?_, ?_⟩
    · rw [hc1, h0]; ring
    · field_simp
  · -- d2 != 0: take t = -c1 / d2
    refine ⟨-c1 / d2, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h

/-- x^2 = 0 => x = 0, via pow_two + mul_eq_zero (`pow_eq_zero` is NOT in
scope in this Mathlib pin - unknown identifier; leaf-proven pattern). -/
private theorem sq_zero {x : ℝ} (hx : x ^ 2 = 0) : x = 0 :=
  (mul_eq_zero.mp (by rw [← pow_two]; exact hx)).elim id id

/-- **Center dichotomy.** Two centers of equal-radius (R) circles through
{a, b} (a != b) are equal or point reflections of each other across the
midpoint: o2 = a + b - o1. (t357, verbatim.) -/
theorem center_eq_or_eq_add_sub {a b o1 o2 : Pt} {R : ℝ} (hab : a ≠ b)
    (ho1 : sqdist o1 a = R ∧ sqdist o1 b = R)
    (ho2 : sqdist o2 a = R ∧ sqdist o2 b = R) :
    o1 = o2 ∨ o2 = (a.1 + b.1 - o1.1, a.2 + b.2 - o1.2) := by
  have hd : (b.1 - a.1) ≠ 0 ∨ (b.2 - a.2) ≠ 0 := by
    by_contra h
    have h1 : b.1 - a.1 = 0 := by
      by_contra h1
      exact h (Or.inl h1)
    have h2 : b.2 - a.2 = 0 := by
      by_contra h2
      exact h (Or.inr h2)
    exact hab (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
  -- unfold sqdist at TOP level: an `at`-modification inside a nested have
  -- block does NOT persist outward (t357 r1 error class)
  simp only [sqdist] at ho1 ho2
  -- perpendicular-bisector linearizations
  have hlin1 : (o1.1 - (a.1 + b.1) / 2) * (b.1 - a.1)
      + (o1.2 - (a.2 + b.2) / 2) * (b.2 - a.2) = 0 := by
    linear_combination (ho1.1 - ho1.2) / 2
  have hlin2 : (o2.1 - (a.1 + b.1) / 2) * (b.1 - a.1)
      + (o2.2 - (a.2 + b.2) / 2) * (b.2 - a.2) = 0 := by
    linear_combination (ho2.1 - ho2.2) / 2
  obtain ⟨t1, ht1a, ht1b⟩ := eq_smul_perp_of_inner_zero hd hlin1
  obtain ⟨t2, ht2a, ht2b⟩ := eq_smul_perp_of_inner_zero hd hlin2
  have hp1 : o1.1 = (a.1 + b.1) / 2 + t1 * (-(b.2 - a.2)) := by linarith [ht1a]
  have hp2 : o1.2 = (a.2 + b.2) / 2 + t1 * (b.1 - a.1) := by linarith [ht1b]
  have hp3 : o2.1 = (a.1 + b.1) / 2 + t2 * (-(b.2 - a.2)) := by linarith [ht2a]
  have hp4 : o2.2 = (a.2 + b.2) / 2 + t2 * (b.1 - a.1) := by linarith [ht2b]
  -- radius identities: R = |d|^2/4 + t^2 |d|^2 for both centers
  have hR1 : R = ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) / 4
      + t1 ^ 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
    have h := ho1.1
    rw [hp1, hp2] at h
    rw [← h]
    field_simp
    ring
  have hR2 : R = ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) / 4
      + t2 ^ 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
    have h := ho2.1
    rw [hp3, hp4] at h
    rw [← h]
    field_simp
    ring
  have hU : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
    intro hz
    have h1 : (b.1 - a.1) ^ 2 = 0 := by
      linarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : (b.2 - a.2) ^ 2 = 0 := by
      linarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    rcases hd with h' | h'
    · exact h' (sq_zero h1)
    · exact h' (sq_zero h2)
  have ht : t1 ^ 2 = t2 ^ 2 := by
    have heq : ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) / 4
        + t1 ^ 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)
        = ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) / 4
        + t2 ^ 2 * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := hR1.symm.trans hR2
    have hmul : (t1 ^ 2 - t2 ^ 2) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hU)
  -- t1^2 = t2^2 => t1 = +/- t2, by factoring (`sq_eq_sq_iff` is NOT in this
  -- pin - unknown identifier)
  have hsign : t1 = t2 ∨ t1 = -t2 := by
    have hfac : (t1 - t2) * (t1 + t2) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp hfac with hf | hf
    · exact Or.inl (sub_eq_zero.mp hf)
    · exact Or.inr (by linarith)
  rcases hsign with ht' | ht'
  · refine Or.inl (Prod.ext ?_ ?_)
    · rw [hp1, hp3, ht']
    · rw [hp2, hp4, ht']
  · have ht2 : t2 = -t1 := by linarith [ht']
    refine Or.inr (Prod.ext ?_ ?_)
    · rw [hp3, ht2, hp1]; field_simp; ring
    · rw [hp4, ht2, hp2]; field_simp; ring

/-! ## Theorem 1: the star-cycle closing forces a parallelogram -/

/-- **Theorem 1 (parallelogram closing).** If the four star triples
{e,v1,v2}, {e,v2,v3}, {e,v3,v4}, {e,v4,v1} all lie on radius-R circles and
no four of the five points {e,v1,v2,v3,v4} (in the four cycle faces) are
concyclic, then the 4-cycle points form a parallelogram: v1 + v3 = v2 + v4
(componentwise; equivalently the diagonals v1v3 and v2v4 share a midpoint).

Proof: consecutive triples share a pair {e,vi}; equal centers would put the
four face points on one circle (excluded), so the center dichotomy gives the
point reflection c_{i+1} = e + vi - c_i at each of the four steps; the
closing step around the cycle forces v1 + v3 = v2 + v4. The distinctness
guards e != vi are exactly the dichotomy's a != b; the v-distinctness is NOT
needed here (it holds in the A2 wiring from `Finset.card = 5`). -/
theorem star_cycle_parallelogram {e v1 v2 v3 v4 : Pt} {R : ℝ}
    (he1 : e ≠ v1) (he2 : e ≠ v2) (he3 : e ≠ v3) (he4 : e ≠ v4)
    (hc1 : ∃ o, sqdist o e = R ∧ sqdist o v1 = R ∧ sqdist o v2 = R)
    (hc2 : ∃ o, sqdist o e = R ∧ sqdist o v2 = R ∧ sqdist o v3 = R)
    (hc3 : ∃ o, sqdist o e = R ∧ sqdist o v3 = R ∧ sqdist o v4 = R)
    (hc4 : ∃ o, sqdist o e = R ∧ sqdist o v4 = R ∧ sqdist o v1 = R)
    (gnc1 : NoConcyclic4 e v1 v2 v3)
    (gnc2 : NoConcyclic4 e v2 v3 v4)
    (gnc3 : NoConcyclic4 e v3 v4 v1)
    (gnc4 : NoConcyclic4 e v4 v1 v2) :
    v1.1 + v3.1 = v2.1 + v4.1 ∧ v1.2 + v3.2 = v2.2 + v4.2 := by
  obtain ⟨c1, c1e, c11, c12⟩ := hc1
  obtain ⟨c2, c2e, c22, c23⟩ := hc2
  obtain ⟨c3, c3e, c33, c34⟩ := hc3
  obtain ⟨c4, c4e, c44, c41⟩ := hc4
  -- step 1, pair {e,v2}: centers differ (else {e,v1,v2,v3} concyclic)
  have hne12 : c1 ≠ c2 := by
    intro h
    exact gnc1 ⟨c1, R, c1e, c11, c12, by rw [h]; exact c23⟩
  rcases center_eq_or_eq_add_sub he2 ⟨c1e, c12⟩ ⟨c2e, c22⟩ with hm | hm
  · exact absurd hm hne12
  have hm1 : c2.1 = e.1 + v2.1 - c1.1 := congrArg Prod.fst hm
  have hm2 : c2.2 = e.2 + v2.2 - c1.2 := congrArg Prod.snd hm
  -- step 2, pair {e,v3}
  have hne23 : c2 ≠ c3 := by
    intro h
    exact gnc2 ⟨c2, R, c2e, c22, c23, by rw [h]; exact c34⟩
  rcases center_eq_or_eq_add_sub he3 ⟨c2e, c23⟩ ⟨c3e, c33⟩ with hn | hn
  · exact absurd hn hne23
  have hn1 : c3.1 = e.1 + v3.1 - c2.1 := congrArg Prod.fst hn
  have hn2 : c3.2 = e.2 + v3.2 - c2.2 := congrArg Prod.snd hn
  -- step 3, pair {e,v4}
  have hne34 : c3 ≠ c4 := by
    intro h
    exact gnc3 ⟨c3, R, c3e, c33, c34, by rw [h]; exact c41⟩
  rcases center_eq_or_eq_add_sub he4 ⟨c3e, c34⟩ ⟨c4e, c44⟩ with ho | ho
  · exact absurd ho hne34
  have ho1 : c4.1 = e.1 + v4.1 - c3.1 := congrArg Prod.fst ho
  have ho2 : c4.2 = e.2 + v4.2 - c3.2 := congrArg Prod.snd ho
  -- closing step, pair {e,v1}: the four reflections must compose to the identity
  have hne41 : c4 ≠ c1 := by
    intro h
    exact gnc4 ⟨c4, R, c4e, c44, c41, by rw [h]; exact c12⟩
  rcases center_eq_or_eq_add_sub he1 ⟨c4e, c41⟩ ⟨c1e, c11⟩ with hp | hp
  · exact absurd hp hne41
  have hp1 : c1.1 = e.1 + v1.1 - c4.1 := congrArg Prod.fst hp
  have hp2 : c1.2 = e.2 + v1.2 - c4.2 := congrArg Prod.snd hp
  -- the chain composes to a translation by (v1 - v2 + v3 - v4): closing forces it to vanish
  exact ⟨by linarith [hp1, ho1, hn1, hm1], by linarith [hp2, ho2, hn2, hm2]⟩

/-! ## Theorem 2: complete type on a parallelogram is impossible -/

/-- **Theorem 2 (no complete type on a parallelogram).** Let v1,v2,v3,v4 be a
parallelogram (v1 + v3 = v2 + v4, componentwise) and suppose the three
v1-containing triples {v1,v2,v3}, {v1,v2,v4}, {v1,v3,v4} all lie on
radius-R circles with no-4-concyclic on {v1,v2,v3,v4} and v1 != v2, v1 != v3,
v1 != v4. Then False.

Proof: the center graph restricted to the three v1-triples is the triangle
o123 -o124- o134- o123 with mirrors across {v1,v2}, {v1,v4}, {v1,v3}
(each "equal centers" alternative makes {v1,v2,v3,v4} concyclic). The
composition forces 2*o123 = v1+v2+v3-v4; the parallelogram identity collapses
this to o123 = v2. But v2 is a vertex of T123 = {v1,v2,v3}, whose circle has
radius R = dist(v2, o123) = dist(v2, v2) = 0, while also R = dist(v1, o123)
= dist(v1, v2) - so v1 = v2, contradiction. (The v1-distinctness guards are
the dichotomy's a != b; in the A2 wiring they come from `Finset.card = 5`.) -/
theorem no_complete_on_parallelogram {v1 v2 v3 v4 : Pt} {R : ℝ}
    (hpar1 : v1.1 + v3.1 = v2.1 + v4.1) (hpar2 : v1.2 + v3.2 = v2.2 + v4.2)
    (hv12 : v1 ≠ v2) (hv13 : v1 ≠ v3) (hv14 : v1 ≠ v4)
    (h123 : ∃ o, sqdist o v1 = R ∧ sqdist o v2 = R ∧ sqdist o v3 = R)
    (h124 : ∃ o, sqdist o v1 = R ∧ sqdist o v2 = R ∧ sqdist o v4 = R)
    (h134 : ∃ o, sqdist o v1 = R ∧ sqdist o v3 = R ∧ sqdist o v4 = R)
    (gnc : NoConcyclic4 v1 v2 v3 v4) : False := by
  obtain ⟨o1, a1, a2, a3⟩ := h123
  obtain ⟨o2, b1, b2, b4⟩ := h124
  obtain ⟨o3, d1, d3, d4⟩ := h134
  -- edge {v1,v2}: o1 != o2 (else {v1,v2,v3,v4} concyclic), mirror
  have hne12 : o1 ≠ o2 := by
    intro h
    exact gnc ⟨o1, R, a1, a2, a3, by rw [h]; exact b4⟩
  rcases center_eq_or_eq_add_sub hv12 ⟨a1, a2⟩ ⟨b1, b2⟩ with hm | hm
  · exact hne12 hm
  have hm1 : o2.1 = v1.1 + v2.1 - o1.1 := congrArg Prod.fst hm
  have hm2 : o2.2 = v1.2 + v2.2 - o1.2 := congrArg Prod.snd hm
  -- edge {v1,v4}: o2 != o3 (else concyclic), mirror
  have hne23 : o2 ≠ o3 := by
    intro h
    exact gnc ⟨o2, R, b1, b2, by rw [h]; exact d3, by rw [h]; exact d4⟩
  rcases center_eq_or_eq_add_sub hv14 ⟨b1, b4⟩ ⟨d1, d4⟩ with hn | hn
  · exact hne23 hn
  have hn1 : o3.1 = v1.1 + v4.1 - o2.1 := congrArg Prod.fst hn
  have hn2 : o3.2 = v1.2 + v4.2 - o2.2 := congrArg Prod.snd hn
  -- closing edge {v1,v3}: o3 != o1 (else concyclic), mirror
  have hne31 : o3 ≠ o1 := by
    intro h
    exact gnc ⟨o3, R, d1, by rw [h]; exact a2, d3, d4⟩
  rcases center_eq_or_eq_add_sub hv13 ⟨d1, d3⟩ ⟨a1, a3⟩ with hp | hp
  · exact hne31 hp
  have hp1 : o1.1 = v1.1 + v3.1 - o3.1 := congrArg Prod.fst hp
  have hp2 : o1.2 = v1.2 + v3.2 - o3.2 := congrArg Prod.snd hp
  -- the triangle closing forces 2*o1 = v1+v2+v3-v4 = 2*v2 (parallelogram)
  have hc1 : o1.1 = v2.1 := by linarith [hm1, hn1, hp1, hpar1]
  have hc2 : o1.2 = v2.2 := by linarith [hm2, hn2, hp2, hpar2]
  have hov : o1 = v2 := Prod.ext hc1 hc2
  -- R = dist(v2, o1)^2 = 0, and R = dist(v1, o1)^2 = dist(v1, v2)^2
  have hR0 : R = 0 := by
    have h := a2  -- sqdist o1 v2 = R
    rw [hov] at h
    have hz : sqdist v2 v2 = 0 := by simp [sqdist]
    linarith
  have hsq : (v2.1 - v1.1) ^ 2 + (v2.2 - v1.2) ^ 2 = 0 := by
    have h := a1  -- sqdist o1 v1 = R
    rw [hov, hR0] at h
    simp only [sqdist] at h
    linarith
  have hz1 : (v2.1 - v1.1) ^ 2 = 0 := by
    linarith [sq_nonneg (v2.1 - v1.1), sq_nonneg (v2.2 - v1.2)]
  have hz2 : (v2.2 - v1.2) ^ 2 = 0 := by
    linarith [sq_nonneg (v2.1 - v1.1), sq_nonneg (v2.2 - v1.2)]
  have e1 : v1.1 = v2.1 := by
    have := sq_zero hz1
    linarith
  have e2 : v1.2 = v2.2 := by
    have := sq_zero hz2
    linarith
  exact hv12 (Prod.ext e1 e2)

end OMA.T358

#print axioms OMA.T358.star_cycle_parallelogram
#print axioms OMA.T358.no_complete_on_parallelogram
