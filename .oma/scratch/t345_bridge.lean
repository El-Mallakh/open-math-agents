import Mathlib

-- t345 scratch: BLOCK-LEVEL REFLECTION-PAIRING BRIDGE (t344 queue item 1).
-- Two equal-radius circles through a pair {u, v} (u != v) have centers that
-- are EQUAL or related by the midpoint point-reflection o' = u + v - o
-- (equal_radius_center_dichotomy): both centers lie on the perpendicular
-- bisector; the only freedom is which side of the pair line.
-- Proof is purely polynomial: a = o-u, b = o'-u, d = v-u, dd = |d|^2 != 0,
-- e = a+b-d, w = a-b. Equidistance linearizes to 2(e.d) = 2(w.d) = 0 and
-- 2(e.w) = 2|a|^2 - 2|b|^2 - 2a.d + 2b.d = 0; cross(e,w) = 0 via the
-- component identity cross.d1 = w2(e.d) - e2(w.d) (both perp to nonzero d);
-- Lagrange (e.w)^2 + cross^2 = |e|^2|w|^2 forces e = 0 or w = 0.
-- Census consequence (block_pair_same_or_mirrored): two blocks {u,v,x},
-- {u,v,y} at one radius either share a circle or are reflection-linked
-- across the pair line (y and mirror of x both on the reflected circle).
-- Precheck: t345_bridge_precheck.py, 1317/1317 exact-Fraction trials PASS.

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


/-- x^2 = 0 => x = 0, via pow_two + mul_eq_zero (`pow_eq_zero` is NOT in
scope in this Mathlib pin - unknown identifier). -/
private theorem sq_zero {x : ℝ} (hx : x ^ 2 = 0) : x = 0 :=
  (mul_eq_zero.mp (by rw [← pow_two]; exact hx)).elim id id

/-- A vector whose coordinate-wise products with a nonzero direction both
vanish is zero (Lagrange: c^2*|d|^2 = (c*d1)^2 + (c*d2)^2). -/
theorem eq_zero_of_mul_dir {c d1 d2 : ℝ} (hd : d1 ^ 2 + d2 ^ 2 ≠ 0)
    (h1 : c * d1 = 0) (h2 : c * d2 = 0) : c = 0 := by
  have hz : c ^ 2 * (d1 ^ 2 + d2 ^ 2) = 0 := by
    have hid : c ^ 2 * (d1 ^ 2 + d2 ^ 2) = (c * d1) ^ 2 + (c * d2) ^ 2 := by ring
    rw [hid, h1, h2]
    ring
  rcases mul_eq_zero.mp hz with h | h
  · exact sq_zero h
  · exact absurd h hd

/-- sqdist separates distinct points. -/
theorem sqdist_ne_zero {p q : Pt} (h : p ≠ q) : sqdist p q ≠ 0 := by
  intro hz
  apply h
  have hd : sqdist p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := rfl
  rw [hd] at hz
  have hx : (p.1 - q.1) ^ 2 = 0 := by
    linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hy : (p.2 - q.2) ^ 2 = 0 := by
    linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact Prod.ext (sub_eq_zero.mp (sq_zero hx)) (sub_eq_zero.mp (sq_zero hy))

/-- **Equal-radius center dichotomy.** Two points o, o' both equidistant
(sqdist = r) from u and v with u != v: either o' = o or o' is the midpoint
point-reflection secondCenter u v o. The perpendicular bisector meets the
radius constraint in exactly two mirror points. -/
theorem equal_radius_center_dichotomy {u v o o' : Pt} {r : ℝ}
    (huo : sqdist o u = r) (hvo : sqdist o v = r)
    (huo' : sqdist o' u = r) (hvo' : sqdist o' v = r) (huv : u ≠ v) :
    o' = o ∨ o' = secondCenter u v o := by
  simp only [sqdist] at huo hvo huo' hvo'
  -- equidistance linearized: 2((o-u).d) = dd with d = v-u, dd = |d|^2
  have h1 : 2 * ((o.1 - u.1) * (v.1 - u.1) + (o.2 - u.2) * (v.2 - u.2))
      = (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    linear_combination huo - hvo
  have h2 : 2 * ((o'.1 - u.1) * (v.1 - u.1) + (o'.2 - u.2) * (v.2 - u.2))
      = (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    linear_combination huo' - hvo'
  have hdd0 : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≠ 0 := by
    intro hz
    apply huv
    have hx : (v.1 - u.1) ^ 2 = 0 := by
      linarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    have hy : (v.2 - u.2) ^ 2 = 0 := by
      linarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_zero hx)).symm
      (sub_eq_zero.mp (sq_zero hy)).symm
  have hw2 : 2 * ((o.1 - o'.1) * (v.1 - u.1) + (o.2 - o'.2) * (v.2 - u.2)) = 0 := by
    linear_combination h1 - h2
  have he2 : 2 * ((o.1 + o'.1 - u.1 - v.1) * (v.1 - u.1)
      + (o.2 + o'.2 - u.2 - v.2) * (v.2 - u.2)) = 0 := by
    linear_combination h1 + h2
  have hed : (o.1 + o'.1 - u.1 - v.1) * (v.1 - u.1)
      + (o.2 + o'.2 - u.2 - v.2) * (v.2 - u.2) = 0 := by linarith
  have hwd : (o.1 - o'.1) * (v.1 - u.1) + (o.2 - o'.2) * (v.2 - u.2) = 0 := by
    linarith
  have hd2 : 2 * ((o.1 + o'.1 - u.1 - v.1) * (o.1 - o'.1)
      + (o.2 + o'.2 - u.2 - v.2) * (o.2 - o'.2)) = 0 := by
    linear_combination 2 * huo - 2 * huo' - h1 + h2
  have hd : (o.1 + o'.1 - u.1 - v.1) * (o.1 - o'.1)
      + (o.2 + o'.2 - u.2 - v.2) * (o.2 - o'.2) = 0 := by linarith
  have hc1 : ((o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1)) * (v.1 - u.1) = 0 := by
    linear_combination (o.2 - o'.2) * hed - (o.2 + o'.2 - u.2 - v.2) * hwd
  have hc2 : ((o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1)) * (v.2 - u.2) = 0 := by
    linear_combination (o.1 + o'.1 - u.1 - v.1) * hwd - (o.1 - o'.1) * hed
  have hcr : (o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1) = 0 :=
    eq_zero_of_mul_dir hdd0 hc1 hc2
  have hlag : ((o.1 + o'.1 - u.1 - v.1) * (o.1 - o'.1)
      + (o.2 + o'.2 - u.2 - v.2) * (o.2 - o'.2)) ^ 2
      + ((o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1)) ^ 2
      = ((o.1 + o'.1 - u.1 - v.1) ^ 2 + (o.2 + o'.2 - u.2 - v.2) ^ 2)
      * ((o.1 - o'.1) ^ 2 + (o.2 - o'.2) ^ 2) := by ring
  rw [hd, hcr] at hlag
  -- NB: `norm_num at h` on a non-numeral equation simp-mangles it (the simp
  -- lemma mul_eq_zero fires, turning 0 = A*B into a disjunction) - use an
  -- explicit ring-proved rewrite instead (t345 r1 lesson).
  have h0 : (0:ℝ) ^ 2 + 0 ^ 2 = 0 := by ring
  rw [h0] at hlag
  have hzz : ((o.1 + o'.1 - u.1 - v.1) ^ 2 + (o.2 + o'.2 - u.2 - v.2) ^ 2)
      * ((o.1 - o'.1) ^ 2 + (o.2 - o'.2) ^ 2) = 0 := hlag.symm
  rcases mul_eq_zero.mp hzz with hA | hB
  · have he1 : (o.1 + o'.1 - u.1 - v.1) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 + o'.1 - u.1 - v.1), sq_nonneg (o.2 + o'.2 - u.2 - v.2)]
    have he2' : (o.2 + o'.2 - u.2 - v.2) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 + o'.1 - u.1 - v.1), sq_nonneg (o.2 + o'.2 - u.2 - v.2)]
    right
    have h1' : o'.1 = u.1 + v.1 - o.1 := by linarith [sq_zero he1]
    have h2' : o'.2 = u.2 + v.2 - o.2 := by linarith [sq_zero he2']
    exact Prod.ext h1' h2'
  · have hw1 : (o.1 - o'.1) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 - o'.1), sq_nonneg (o.2 - o'.2)]
    have hw2' : (o.2 - o'.2) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 - o'.1), sq_nonneg (o.2 - o'.2)]
    left
    exact Prod.ext (sub_eq_zero.mp (sq_zero hw1)).symm
      (sub_eq_zero.mp (sq_zero hw2')).symm

/-- **Census bridge (block-level reflection pairing).** Two blocks {u, v, x}
and {u, v, y} of one common radius r (u != v): either the two blocks share
one circle (y lies on x's circle centered o), or they are reflection-linked
across the pair line - y AND the mirror of x about line uv both lie on the
reflected circle centered secondCenter u v o. -/
theorem block_pair_same_or_mirrored {u v x y o o' : Pt} {r : ℝ}
    (hou : sqdist o u = r) (hvo : sqdist o v = r) (hox : sqdist o x = r)
    (hou' : sqdist o' u = r) (hvo' : sqdist o' v = r) (hoy' : sqdist o' y = r)
    (huv : u ≠ v) :
    sqdist o y = r ∨ (sqdist (secondCenter u v o) (mirrorPt u v x) = r ∧
      sqdist (secondCenter u v o) y = r) := by
  rcases equal_radius_center_dichotomy hou hvo hou' hvo' huv with h | h
  · exact Or.inl (h ▸ hoy')
  · exact Or.inr ⟨mirror_second_circle (sqdist_ne_zero huv) hou hvo hox,
      h ▸ hoy'⟩

#print axioms OMA.Mirror827.eq_zero_of_mul_dir
#print axioms OMA.Mirror827.sqdist_ne_zero
#print axioms OMA.Mirror827.equal_radius_center_dichotomy
#print axioms OMA.Mirror827.block_pair_same_or_mirrored
end OMA.Mirror827
