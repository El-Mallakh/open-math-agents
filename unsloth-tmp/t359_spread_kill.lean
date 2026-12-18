import Mathlib

/-!
# t359: A2 merge-argument STEP 3 - the SPREAD-A kill (El-Mallakh lane,
# Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3)

## The theorem

**`no_spread_A_fiber`.** The 4-family {p0p1p2, p0p1p3, p0p2p3, p1p2p4}
(the "spread-A" orbit representative, the size-60 S5-orbit of the t359 exact
enumeration) at a common radius R forces p1, p2, p3, p4 onto ONE circle.
Under no-4-concyclic (the three instances below) such a fiber is IMPOSSIBLE.

## The exact chain analysis behind it (t359_orbit_chain.py, Fractions)

Every pair of fiber members sharing a pair {a,b} gives, under GP, the center
reflection c_j = a + b - c_i (equal centers would concyclic-ify the 4-point
union - the t357 dichotomy). Solving that linear system EXACTLY per orbit:
- pairstar orbits (60+10): star centers forced equal (Lemma A territory) and
  a forced point coincidence - consistent with t357's no_pair_star kill.
- orbit4 (point-star + 4-cycle, size 15): forces p1+p4 = p2+p3 - the
  parallelogram identity of t358 Theorem 1, INDEPENDENTLY re-derived.
- complete (size 5): consistent - realizable (t350 mirror construction).
- spread-A {012,013,023,124}: forces p3 = p0+p1+p2-2*c0 (the {p0,p3} edge of
  {013}/{023}) and c3 = p1+p2-c0; then |c3-p3| = |c0-p0| = R while
  |c3-p1| = |c0-p2| = R and |c3-p2| = |c0-p1| = R automatically: p1, p2, p3,
  p4 ALL lie on circle(c3,R) - a forced concyclicity. THIS theorem.
- spread-B {012,013,024,134}: a TREE of reflections - linearly consistent and
  REALIZABLE: exact parametric family, 3000/3000 GP-valid this turn
  (t359_spread_numerics.py). Its fiber is the UNIQUE radius class >= 2 on
  every witness (census of all 210 quadruples: profile (4,1,1,1,1,1,1));
  0 A2-falsification hits on 60 witnesses.

## Numerics for THIS theorem (t359_spreadA_diag.py)

- parametric family: 3000/3000 fibers exact at machine precision;
  {p1,p2,p3,p4} concyclic in EVERY sample (margin 0.0; 399/400 configs below
  1e-12); 0 collinear failures, 0 distance failures.
- parameterization-free least_squares multistart (600 starts): 92 converged
  to the radius system, 0 GP-valid - no missed branch.

## Toolkit

Verbatim copy of the t357/t358 self-contained toolkit (Pt, sqdist,
NoConcyclic4, eq_smul_perp_of_inner_zero, sq_zero, center_eq_or_eq_add_sub);
t357/t358 error-class discipline respected (sqdist unfolded at TOP level;
rw-direction per goal shape; no pow_eq_zero / sq_eq_sq_iff).
-/

namespace OMA.T359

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

/-! ## The spread-A kill: the fiber {012,013,023,124} forces {1,2,3,4} concyclic -/

/-- **Theorem (spread-A kill).** The 4-family {p0p1p2, p0p1p3, p0p2p3, p1p2p4}
at a common radius R, with the four shared-pair no-4-concyclic instances
{p0p1p2p3}, {p0p1p2p4}, {p1p2p3p4}, is impossible. Chain (each step: t357
center dichotomy + the equal-center branch concyclic-ified by GP):
(1) {p0p1p2}/{p1p2p4} share {p1,p2} => c3 = p1+p2-c0;
(2) {p0p1p2}/{p0p1p3} share {p0,p1} => c1 = p0+p1-c0;
(3) {p0p1p2}/{p0p2p3} share {p0,p2} => c2 = p0+p2-c0;
(4) {p0p1p3}/{p0p2p3} share {p0,p3} => p3 = c1+c2-p0 = p0+p1+p2-2*c0.
Then c3-p3 = c0-p0, so sqdist c3 p3 = sqdist c0 p0 = R; with
sqdist c3 p1 = sqdist c0 p2 = R and sqdist c3 p2 = sqdist c0 p1 = R
automatic, and sqdist c3 p4 = R from the fiber: p1,p2,p3,p4 all lie on
circle(c3,R), contradicting g1234. Distinctness guards: only the four
dichotomy pairs (p0!=p1, p0!=p2, p0!=p3, p1!=p2) are needed - the final
contradiction is a bare circle-existence, no distinctness required.
In the A2 wiring these come from `Finset.card = 5` (all five points distinct)
and the GP second clause instantiated at the three 4-subsets. -/
theorem no_spread_A_fiber {p0 p1 p2 p3 p4 c0 c1 c2 c3 : Pt} {R : ℝ}
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h12 : p1 ≠ p2)
    (hT0 : sqdist c0 p0 = R ∧ sqdist c0 p1 = R ∧ sqdist c0 p2 = R)
    (hT1 : sqdist c1 p0 = R ∧ sqdist c1 p1 = R ∧ sqdist c1 p3 = R)
    (hT2 : sqdist c2 p0 = R ∧ sqdist c2 p2 = R ∧ sqdist c2 p3 = R)
    (hT3 : sqdist c3 p1 = R ∧ sqdist c3 p2 = R ∧ sqdist c3 p4 = R)
    (g0123 : NoConcyclic4 p0 p1 p2 p3)
    (g0124 : NoConcyclic4 p0 p1 p2 p4)
    (g1234 : NoConcyclic4 p1 p2 p3 p4) : False := by
  -- (1) pair {p1,p2}: equal centers => {p0,p1,p2,p4} concyclic => c3 = p1+p2-c0
  have hne03 : c0 ≠ c3 := by
    intro h
    exact g0124 ⟨c0, R, hT0.1, hT0.2.1, hT0.2.2, by rw [h]; exact hT3.2.2⟩
  rcases center_eq_or_eq_add_sub h12 ⟨hT0.2.1, hT0.2.2⟩ ⟨hT3.1, hT3.2.1⟩ with hc3 | hc3
  · exact absurd hc3 hne03
  have hc3x : c3.1 = p1.1 + p2.1 - c0.1 := congrArg Prod.fst hc3
  have hc3y : c3.2 = p1.2 + p2.2 - c0.2 := congrArg Prod.snd hc3
  -- (2) pair {p0,p1}: equal centers => {p0,p1,p2,p3} concyclic => c1 = p0+p1-c0
  have hne01 : c0 ≠ c1 := by
    intro h
    exact g0123 ⟨c0, R, hT0.1, hT0.2.1, hT0.2.2, by rw [h]; exact hT1.2.2⟩
  rcases center_eq_or_eq_add_sub h01 ⟨hT0.1, hT0.2.1⟩ ⟨hT1.1, hT1.2.1⟩ with hc1 | hc1
  · exact absurd hc1 hne01
  have hc1x : c1.1 = p0.1 + p1.1 - c0.1 := congrArg Prod.fst hc1
  have hc1y : c1.2 = p0.2 + p1.2 - c0.2 := congrArg Prod.snd hc1
  -- (3) pair {p0,p2}: equal centers => {p0,p1,p2,p3} concyclic => c2 = p0+p2-c0
  have hne02 : c0 ≠ c2 := by
    intro h
    exact g0123 ⟨c0, R, hT0.1, hT0.2.1, hT0.2.2, by rw [h]; exact hT2.2.2⟩
  rcases center_eq_or_eq_add_sub h02 ⟨hT0.1, hT0.2.2⟩ ⟨hT2.1, hT2.2.1⟩ with hc2 | hc2
  · exact absurd hc2 hne02
  have hc2x : c2.1 = p0.1 + p2.1 - c0.1 := congrArg Prod.fst hc2
  have hc2y : c2.2 = p0.2 + p2.2 - c0.2 := congrArg Prod.snd hc2
  -- (4) pair {p0,p3}: equal centers => {p0,p1,p2,p3} concyclic => p3 = p0+p1+p2-2*c0
  have hne12 : c1 ≠ c2 := by
    intro h
    exact g0123 ⟨c1, R, hT1.1, hT1.2.1, by rw [h]; exact hT2.2.1, hT1.2.2⟩
  rcases center_eq_or_eq_add_sub h03 ⟨hT1.1, hT1.2.2⟩ ⟨hT2.1, hT2.2.2⟩ with heq | hre
  · exact absurd heq hne12
  have hp3x : p3.1 = p0.1 + p1.1 + p2.1 - 2 * c0.1 := by
    have e1 : c2.1 = p0.1 + p3.1 - c1.1 := congrArg Prod.fst hre
    rw [hc2x, hc1x] at e1
    linarith
  have hp3y : p3.2 = p0.2 + p1.2 + p2.2 - 2 * c0.2 := by
    have e2 : c2.2 = p0.2 + p3.2 - c1.2 := congrArg Prod.snd hre
    rw [hc2y, hc1y] at e2
    linarith
  -- the forced concyclicity: c3 - p3 = c0 - p0, so sqdist c3 p3 = sqdist c0 p0 = R
  have hkey_x : c3.1 - p3.1 = c0.1 - p0.1 := by rw [hc3x, hp3x]; ring
  have hkey_y : c3.2 - p3.2 = c0.2 - p0.2 := by rw [hc3y, hp3y]; ring
  have hsq3 : sqdist c3 p3 = R := by
    have h0 : sqdist c0 p0 = R := hT0.1
    simp only [sqdist] at h0 ⊢
    rw [hkey_x, hkey_y]
    exact h0
  exact g1234 ⟨c3, R, hT3.1, hT3.2.1, hsq3, hT3.2.2⟩

end OMA.T359

#print axioms OMA.T359.no_spread_A_fiber
