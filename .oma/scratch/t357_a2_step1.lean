import Mathlib

/-!
# t357: A2 merge-argument STEP 1 - pair-star exclusion under GP
(El-Mallakh lane, Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3)

## What this file proves

`no_pair_star` (Lemma A): three triples through a COMMON pair {a, b} cannot
share a common circumradius under no-4-concyclic general position. The radius-R
circles through {a, b} have at most TWO centers (o and the point reflection
a + b - o across the midpoint of {a, b}) - `center_eq_or_eq_add_sub` - so three
centers o_x, o_y, o_z force two of them to coincide, putting two third-points
on one circle: a concyclic quadruple, contradicting GP. The proof needs only
the three specific no-4-concyclic instances (a,b,x,y), (a,b,x,z), (a,b,y,z);
no collinearity hypothesis is used.

## Why it matters for A2 (`no_442`, the (C)-skeleton's hardest axiom)

EXACT orbit classification of 4-element families of 3-subsets of a 5-set
(brute-forced, S5-canonicalized; 210 families, 6 orbits, sizes 60/60/60/15/10/5):

  orbit 1 (60): pair-STAR {012,013,014,023} - pair {0,1} in 3 members   KILLED by Lemma A
  orbit 2 (60): {012,013,023,124} - chain, max pair-mult 2              residual
  orbit 3 (60): {012,013,024,134} - chain, max pair-mult 2              residual
  orbit 4 (15): point-star {012,013,024,034} - pairs through 0 in 2 each residual
  orbit 5 (10): pair-STAR {012,013,014,234} - pair {0,1} in 3 members   KILLED by Lemma A
  orbit 6 (5) : COMPLETE type = all 4 triples of a 4-subset (the mirror
                construction of t350 - the only REALIZABLE size-4 class, by
                the t350 mirror-maximality analysis)                     residual (the good one)

A2 reduction map (all steps brute-force verified this turn, exact):
* Lemma A kills orbits 1 and 5 as radius classes (a pair in 3 members = the
  full star {abx,aby,abz}).
* Case F1 = orbit 6 (complete type on a 4-subset S1): F2 is disjoint, so its
  4 triples are among the 6 e-triples {e} u pairs(S1) (e = the unique point
  outside S1). A pair-star through e (3 members sharing pair {e,p}) is killed
  by Lemma A, so the chosen 4 pairs on S1 have max point-degree <= 2; four
  edges on four vertices with max degree 2 form exactly a 4-CYCLE - the 3
  surviving F2 candidates are exactly the 4-cycles (verified exhaustively:
  {01,02,13,24}-type pair sets). So F2 = orbit 4 type, star at e.
  RESIDUAL A2 GAP (now precise): kill the orbit-4 star-cycle class - four
  triples {e,p,q} around a 4-cycle on S1 at a common radius r2. Consecutive
  triples share the pair {e,p}: the mirror-center chain o -> M_ep(o) -> ...
  must CLOSE consistently around the cycle; the 4-mirror closing condition is
  the remaining geometric content.
* Case F1 in orbits 2/3/4 (spread classes): realizability is the t350
  mirror-maximality question ("radius classes propagate ONLY through
  concyclic circles"); if spread 4-classes are unrealizable, only orbit 6
  survives and A2 is the 3-line combinatorial kill (two 4-subsets of a 5-set
  share 3 points; the shared triple lies in both classes).

3-family side (A3, 4+3+3): 4 orbits of 3-families (sizes 60/30/20/10); the
size-10 orbit {012,013,014} IS the full pair-star - killed by Lemma A too.
The 60/30/20 orbits are the A3 residual after the same mirror-chain analysis.

## Wiring status (this turn)

This is the STANDALONE probe (scratch). Next: the fiber-level corollary
(`fiber_pair_star_le_two`: a radius fiber contains at most 2 triples through
any fixed pair - Lemma A + Finset extraction of 3 distinct members) and the
splice into the leaf/skeleton once the orbit-4 closing analysis lands.

Proof toolkit notes: `NoConcyclic4` is the sqdist-form restatement of the
skeleton GP clause (dist p o = r <-> sqdist o p = r^2, r >= 0; content-identical).
The center dichotomy avoids the leaf's full mirror machinery (Vvec/gvec/mirrorPt):
the perpendicular-bisector linearization + the R^2-identity in the
perpendicular parametrization give t1^2 = t2^2 directly (no square roots).
-/

namespace OMA.A2Step827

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
midpoint: o2 = a + b - o1. (Perp-bisector linearization + the R^2-identity
t^2 * |d|^2 + |d|^2/4 = R pins t up to sign; no square roots needed.) -/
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

/-- **Pair-star exclusion (Lemma A).** Under no-4-concyclic, three triples
through a common pair {a, b} never share a common squared radius: the two
centers of the radius-R circles through {a, b} cannot carry three
pair-completions. -/
theorem no_pair_star {a b x y z : Pt} {R : ℝ}
    (hx : ∃ o, sqdist o a = R ∧ sqdist o b = R ∧ sqdist o x = R)
    (hy : ∃ o, sqdist o a = R ∧ sqdist o b = R ∧ sqdist o y = R)
    (hz : ∃ o, sqdist o a = R ∧ sqdist o b = R ∧ sqdist o z = R)
    (hab : a ≠ b)
    (gpxy : NoConcyclic4 a b x y) (gpxz : NoConcyclic4 a b x z)
    (gpyz : NoConcyclic4 a b y z) : False := by
  obtain ⟨ox, hxa, hxb, hxx⟩ := hx
  obtain ⟨oy, hya, hyb, hyx⟩ := hy
  obtain ⟨oz, hza, hzb, hzz⟩ := hz
  rcases center_eq_or_eq_add_sub hab ⟨hxa, hxb⟩ ⟨hya, hyb⟩ with hoxoy | hoxoy
  · exact gpxy ⟨ox, R, hxa, hxb, hxx, by rw [hoxoy]; exact hyx⟩
  · rcases center_eq_or_eq_add_sub hab ⟨hxa, hxb⟩ ⟨hza, hzb⟩ with hoxoz | hoxoz
    · exact gpxz ⟨ox, R, hxa, hxb, hxx, by rw [hoxoz]; exact hzz⟩
    · have hyoz : oy = oz := hoxoy.trans hoxoz.symm
      exact gpyz ⟨oy, R, hya, hyb, hyx, by rw [hyoz]; exact hzz⟩

end OMA.A2Step827

#print axioms OMA.A2Step827.eq_smul_perp_of_inner_zero
#print axioms OMA.A2Step827.center_eq_or_eq_add_sub
#print axioms OMA.A2Step827.no_pair_star
