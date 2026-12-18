import Mathlib

-- t348 scratch: T1 KERNELIZATION PROBE (t347 queue item 2).
-- T1 (verified exactly 198/198 rational circles in t347 P1, and on every one
-- of the 111 real v=4 margin solutions to 9e-13 in t348b): inversion at a
-- with power R^2 maps a radius-R circle through a (center o) onto the line
-- tangent to C(a, R/2) at the foot m = mid(a, o). Coordinate spine:
--   (1) dictionary_inner: sqdist o p = sqdist o a  =>
--       <o-a, p-a> = sqdist p a / 2   (perp-bisector identity; the exact
--       identity the t348 crux probe verified numerically to 1e-14);
--   (2) tangent_foot_dist: sqdist m a = sqdist o a / 4  (|m - a| = R/2);
--   (3) inv_on_tangent_line: the inverted point a + (sqdist o a / sqdist p a)*(p-a)
--       minus the foot m is ORTHOGONAL to (o - a) - i.e. on the tangent line.
-- Proof pattern: unfold sqdist, field_simp the one division (hpa), then a
-- single linear_combination (the dictionary identity, scaled). Self-contained
-- (Mathlib only, std axioms); shim defs copied from the leaf's OrthoClass kit.
-- Precheck: t348_crux_precheck.py + t348b_crux_full.py (ALL_CHECKS_PASS).

namespace T348T1

abbrev Pt := ℝ × ℝ

def sqdist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Dictionary identity (perp bisector): o equidistant from a and p means
<o-a, p-a> = |p-a|^2 / 2. This is the identity that pins the center-direction
tau = (o-a)/R from the companion points (t348 crux probe, C2). -/
theorem dictionary_inner (a o p : Pt) (h : sqdist o p = sqdist o a) :
    (o.1 - a.1) * (p.1 - a.1) + (o.2 - a.2) * (p.2 - a.2) = sqdist p a / 2 := by
  simp only [sqdist] at h ⊢
  linear_combination (-h) / 2

/-- The tangent foot m = mid(a, o) sits at squared distance R^2/4 from a
(the tangency point of C(a, R/2) on the inverted circle's image line). -/
theorem tangent_foot_dist (a o : Pt) :
    sqdist (a.1 + (o.1 - a.1) / 2, a.2 + (o.2 - a.2) / 2) a = sqdist o a / 4 := by
  simp only [sqdist]
  ring

/-- T1 (scaled form, division-free): s is the inversion scale with
s * sqdist p a = sqdist o a (power R^2 = sqdist o a); then the inverted
point a + s*(p-a) minus the foot m = mid(a,o) is orthogonal to (o - a),
i.e. it lies on the tangent line to C(a, R/2) at m. -/
theorem inv_on_tangent_line_scaled (a o p : Pt) (s : ℝ)
    (hs : s * sqdist p a = sqdist o a) (h : sqdist o p = sqdist o a) :
    (a.1 + s * (p.1 - a.1) - (a.1 + (o.1 - a.1) / 2)) * (o.1 - a.1)
      + (a.2 + s * (p.2 - a.2) - (a.2 + (o.2 - a.2) / 2)) * (o.2 - a.2)
    = 0 := by
  have hd := dictionary_inner a o p h
  -- unfold sqdist so ring sees polynomials (sqdist is a def, opaque to ring)
  simp only [sqdist] at hd hs
  -- residual: s*<o-a,p-a> - S/2 = s*(<o-a,p-a> - D/2) + (1/2)*(s*D - S)
  linear_combination s * hd + (1 / 2) * hs

/-- T1 (division form): instantiate s := sqdist o a / sqdist p a. -/
theorem inv_on_tangent_line (a o p : Pt) (hpa : sqdist p a ≠ 0)
    (h : sqdist o p = sqdist o a) :
    (a.1 + (sqdist o a / sqdist p a) * (p.1 - a.1) - (a.1 + (o.1 - a.1) / 2)) * (o.1 - a.1)
      + (a.2 + (sqdist o a / sqdist p a) * (p.2 - a.2) - (a.2 + (o.2 - a.2) / 2)) * (o.2 - a.2)
    = 0 := by
  refine inv_on_tangent_line_scaled a o p (sqdist o a / sqdist p a) ?_ h
  field_simp

-- Smoke: a=(0,0), o=(2,0) (R=2), p=(2,2): inv(p) = (1,1), foot = (1,0),
-- (1,1)-(1,0) = (0,1) orthogonal to (2,0). norm_num closes it directly.
example : (0 + (sqdist (2, 0) (0, 0) / sqdist (2, 2) (0, 0)) * (2 - 0)
      - (0 + (2 - 0) / 2)) * (2 - 0)
    + (0 + (sqdist (2, 0) (0, 0) / sqdist (2, 2) (0, 0)) * (2 - 0)
      - (0 + (0 - 0) / 2)) * (0 - 0) = 0 := by
  norm_num [sqdist]

end T348T1
#print axioms T348T1.dictionary_inner
#print axioms T348T1.tangent_foot_dist
#print axioms T348T1.inv_on_tangent_line_scaled
#print axioms T348T1.inv_on_tangent_line
