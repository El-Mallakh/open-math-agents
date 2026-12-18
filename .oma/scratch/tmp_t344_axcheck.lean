import Mathlib

-- t344 scratch: MIRROR-GEOMETRY STEP (t343 queue item (i)) kernelized.
-- Geometry: the two radius-r circles through a pair {a, b} have centers
-- symmetric about the line ab: if o is a center, the other is
-- o2 = a + b - o (point reflection through the midpoint of ab; since both
-- centers lie on the perpendicular bisector, this IS the reflection about
-- the line ab). mirrorPt a b c = reflection of c about the line through a, b
-- (standard formula a + 2((c-a).d/|d|^2)d - (c-a), denominator-cleared).
-- THEOREM (mirror_second_circle): sqdist o a = sqdist o b = sqdist o c = r,
-- a != b  =>  sqdist (a + b - o) (mirror of c about line ab) = r.
-- Algebraic core (mirror_core_identity): with d = b - a, u = o - a, ca = c - a,
-- k = ca.d, dd = |d|^2, g = u - d - ca, V = dd*g + 2k*d:
--   equidistance <=> h1 : 2(u.d) = dd, h2 : 2(ca.u) = |ca|^2
--   then |V|^2 = dd^2 * |u|^2, via the chain
--   |g|^2 = |u|^2 + 2k,  2(g.d) = -dd - 2k,
--   |V|^2 = dd^2|g|^2 + 4k*dd*(g.d) + 4k^2*|d|^2.
-- Precheck: t344_mirror_precheck.py, 200/200 exact-integer trials PASS.

namespace OMA.Mirror827

def Pt := ℝ × ℝ

def sqdist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The other center through {a, b}: point reflection of o through the
midpoint of ab (= reflection about the line ab for centers on the
perpendicular bisector). -/
def secondCenter (a b o : Pt) : Pt := (a.1 + b.1 - o.1, a.2 + b.2 - o.2)

def denomAB (a b : Pt) : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

def reflNum1 (a b c : Pt) : ℝ :=
  2 * ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) * (b.1 - a.1)
    - denomAB a b * (c.1 - a.1)

def reflNum2 (a b c : Pt) : ℝ :=
  2 * ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) * (b.2 - a.2)
    - denomAB a b * (c.2 - a.2)

/-- Reflection of c about the line through a and b. -/
noncomputable def mirrorPt (a b c : Pt) : Pt :=
  (a.1 + reflNum1 a b c / denomAB a b, a.2 + reflNum2 a b c / denomAB a b)

def gvec (u d ca : Pt) : Pt := (u.1 - d.1 - ca.1, u.2 - d.2 - ca.2)

def Vvec (dd k : ℝ) (g d : Pt) : Pt :=
  (dd * g.1 + 2 * k * d.1, dd * g.2 + 2 * k * d.2)

theorem second_center_is_center (a b o : Pt) :
    sqdist (secondCenter a b o) a = sqdist o b ∧
    sqdist (secondCenter a b o) b = sqdist o a := by
  constructor <;> simp only [secondCenter, sqdist] <;> ring

/-- Algebraic core of the mirror step: denominator-cleared identity. -/
theorem mirror_core_identity (d u ca : Pt) (dd k : ℝ)
    (hdd : dd = d.1 ^ 2 + d.2 ^ 2)
    (h1 : 2 * (u.1 * d.1 + u.2 * d.2) = dd)
    (h2 : 2 * (ca.1 * u.1 + ca.2 * u.2) = ca.1 ^ 2 + ca.2 ^ 2)
    (hk : k = ca.1 * d.1 + ca.2 * d.2) :
    (Vvec dd k (gvec u d ca) d).1 ^ 2 + (Vvec dd k (gvec u d ca) d).2 ^ 2
      = dd ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
  have hg : (u.1 - d.1 - ca.1) ^ 2 + (u.2 - d.2 - ca.2) ^ 2
      = u.1 ^ 2 + u.2 ^ 2 + 2 * k
      := by
    linear_combination -h1 - h2 - hdd - 2 * hk
  have hgd : 2 * ((u.1 - d.1 - ca.1) * d.1 + (u.2 - d.2 - ca.2) * d.2)
      = -dd - 2 * k := by
    linear_combination h1 + 2 * hdd + 2 * hk
  simp only [Vvec, gvec]
  linear_combination dd ^ 2 * hg + 2 * k * dd * hgd - 4 * k ^ 2 * hdd

/-- The mirror step: c on the radius-r circle centered o through {a, b}
(a != b) => its reflection about the line ab lies on the OTHER radius-r
circle through {a, b}, centered a + b - o. -/
theorem mirror_second_circle {a b o c : Pt} {r : ℝ}
    (hab : sqdist a b ≠ 0)
    (ha : sqdist o a = r) (hb : sqdist o b = r) (hc : sqdist o c = r) :
    sqdist (secondCenter a b o) (mirrorPt a b c) = r := by
  have hab0 := hab
  simp only [sqdist] at ha hb hc hab
  have hab' : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
    have hne : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≠ 0 := by
      have hdef : sqdist a b = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := rfl
      rw [← hdef]; exact hab0
    intro h
    apply hne
    linear_combination h
  have hdd : sqdist a b = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    simp only [sqdist]; ring
  have h1 : 2 * ((o.1 - a.1) * (b.1 - a.1) + (o.2 - a.2) * (b.2 - a.2))
      = sqdist a b := by
    simp only [sqdist] at ha hb ⊢
    linear_combination ha - hb
  have h2 : 2 * ((c.1 - a.1) * (o.1 - a.1) + (c.2 - a.2) * (o.2 - a.2))
      = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 := by
    linear_combination ha - hc
  have key := mirror_core_identity
    (d := ((b.1 - a.1, b.2 - a.2) : Pt))
    (u := ((o.1 - a.1, o.2 - a.2) : Pt))
    (ca := ((c.1 - a.1, c.2 - a.2) : Pt))
    (dd := sqdist a b)
    (k := (c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2))
    hdd h1 h2 rfl
  have hV1 : (Vvec (sqdist a b)
        ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2))
        (gvec ((o.1 - a.1, o.2 - a.2) : Pt) ((b.1 - a.1, b.2 - a.2) : Pt)
          ((c.1 - a.1, c.2 - a.2) : Pt))
        ((b.1 - a.1, b.2 - a.2) : Pt)).1
      = sqdist a b * ((mirrorPt a b c).1 - (secondCenter a b o).1) := by
    simp only [Vvec, gvec, mirrorPt, reflNum1, reflNum2, secondCenter,
      denomAB, sqdist]
    field_simp [hab']
    ring
  have hV2 : (Vvec (sqdist a b)
        ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2))
        (gvec ((o.1 - a.1, o.2 - a.2) : Pt) ((b.1 - a.1, b.2 - a.2) : Pt)
          ((c.1 - a.1, c.2 - a.2) : Pt))
        ((b.1 - a.1, b.2 - a.2) : Pt)).2
      = sqdist a b * ((mirrorPt a b c).2 - (secondCenter a b o).2) := by
    simp only [Vvec, gvec, mirrorPt, reflNum1, reflNum2, secondCenter,
      denomAB, sqdist]
    field_simp [hab']
    ring
  have hV : (sqdist a b * ((mirrorPt a b c).1 - (secondCenter a b o).1)) ^ 2
      + (sqdist a b * ((mirrorPt a b c).2 - (secondCenter a b o).2)) ^ 2
      = (sqdist a b) ^ 2 * r := by
    rw [← hV1, ← hV2, key]
    rw [ha]
  have hsq : (sqdist a b) ^ 2 * sqdist (secondCenter a b o) (mirrorPt a b c)
      = (sqdist a b) ^ 2 * r := by
    have hmul : (sqdist a b) ^ 2 * sqdist (secondCenter a b o) (mirrorPt a b c)
        = (sqdist a b * ((mirrorPt a b c).1 - (secondCenter a b o).1)) ^ 2
          + (sqdist a b * ((mirrorPt a b c).2 - (secondCenter a b o).2)) ^ 2 := by
      simp only [sqdist]; ring
    rw [hmul, hV]
  exact mul_left_cancel₀ (pow_ne_zero 2 hab0) hsq

end OMA.Mirror827

#print axioms OMA.Mirror827.second_center_is_center
#print axioms OMA.Mirror827.mirror_core_identity
#print axioms OMA.Mirror827.mirror_second_circle
