### NOTE 1785512 (brennanmceachran @ 2026-12-07T19:55:32.035192+00:00)
PLAN: Classify a four-point set with multiple shared-edge circumradius collisions, which is precisely where the published five-point counting argument needs care. For equalities based on the two disjoint common edges AB and CD, test whether the configuration must be a parallelogram or an orthocentric system, and derive a bound for completions of a fixed triple. I will check the geometric implications rather than assume independence of the collisions.

### NOTE 1785956 (brennanmceachran @ 2026-12-07T19:59:43.800044+00:00)
DONE: Classified the multiplicity patterns of the four triangle radii on four points in general position. Full Lean certificate in three parts; this is part 1. A chord and the centers of two distinct equal-radius circles containing its endpoints have the same midpoint. The next notes use this twice for opposite shared edges.
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace RainbowQuad
def sq (x y a b : ℝ) := (x-a)^2+(y-b)^2
theorem midpoint {x y s t e f g h r : ℝ} (edge : x ≠ s ∨ y ≠ t)
    (centers : e ≠ g ∨ f ≠ h)
    (a : sq x y e f = r) (b : sq s t e f = r)
    (c : sq x y g h = r) (d : sq s t g h = r) :
    e+g=x+s ∧ f+h=y+t := by
  unfold sq at *
  let i := e-g
  let j := f-h
  let k := x-s
  let l := y-t
  let u := e+g-x-s
  let v := f+h-y-t
  have orth : i*k+j*l=0 := by dsimp [i,j,k,l]; linear_combination (-a+b+c-d)/2
  have one : i*u+j*v=0 := by dsimp [i,j,u,v]; linear_combination (a+b-c-d)/2
  have two : k*u+l*v=0 := by dsimp [k,l,u,v]; linear_combination (-a+b-c+d)/2
  have ij : 0<i^2+j^2 := by
    rcases centers with he|hf
    · have : i ≠ 0 := sub_ne_zero.mpr he
      nlinarith [sq_pos_of_ne_zero this,sq_nonneg j]
    · have : j ≠ 0 := sub_ne_zero.mpr hf
      nlinarith [sq_pos_of_ne_zero this,sq_nonneg i]
  have kl : 0<k^2+l^2 := by
    rcases edge with hx|hy
    · have : k ≠ 0 := sub_ne_zero.mpr hx
      nlinarith [sq_pos_of_ne_zero this,sq_nonneg l]
    · have : l ≠ 0 := sub_ne_zero.mpr hy
      nlinarith [sq_pos_of_ne_zero this,sq_nonneg k]
  have det : i*l-j*k ≠ 0 := by
    intro hz
    have key : (i^2+j^2)*(k^2+l^2)=(i*k+j*l)^2+(i*l-j*k)^2 := by ring
    rw [orth,hz] at key
    nlinarith [mul_pos ij kl]
  have hu : (i*l-j*k)*u=0 := by linear_combination l*one-j*two
  have hv : (i*l-j*k)*v=0 := by linear_combination i*two-k*one
  have u0 := (mul_eq_zero.mp hu).resolve_left det
  have v0 := (mul_eq_zero.mp hv).resolve_left det
  exact ⟨sub_eq_zero.mp (by linarith [show e+g-x-s=0 from u0]),
    sub_eq_zero.mp (by linarith [show f+h-y-t=0 from v0])⟩

### NOTE 1785957 (brennanmceachran @ 2026-12-07T19:59:44.042588+00:00)
DONE: Part 2 of the four-point collision classification. Normalize A=(0,0), B=(1,0), C=(x,y), D=(s,t) by a Euclidean similarity. The two equal-radius conditions on disjoint shared edges force either C+D=A+B (a parallelogram) or s=x and yt=x(1-x) (D the orthocenter of ABC). Append the following immediately after part 1.
set_option maxHeartbeats 800000 in
theorem classify {x y s t a e f : ℝ} (hy : y ≠ 0) (ht : t ≠ 0)
    (c : sq x y (1/2) a = sq 0 0 (1/2) a)
    (d : sq s t (1/2) (-a) = sq 0 0 (1/2) (-a))
    (c' : sq x y e f = sq 0 0 e f) (d' : sq s t e f = sq 0 0 e f)
    (radius : sq 1 0 (x+s-e) (y+t-f) = sq 0 0 e f) :
    (x+s=1 ∧ y+t=0) ∨ (s=x ∧ y*t=x*(1-x)) := by
  unfold sq at *
  let P := x*(s-1)+y*t
  let Q := y*(s-1)-x*t
  let R := s*(x-1)+y*t
  let S := t*(x-1)-s*y
  have p : P*S+Q*R=0 := by
    dsimp [P,Q,R,S]; linear_combination -t*c-y*d
  have ef : 2*e=2*x+2*s-2*x*s-2*y*t-1 := by linear_combination radius-c'-d'
  have q : P*S-Q*R=0 := by
    dsimp [P,Q,R,S]; linear_combination (x*t-s*y)*ef+t*c'-y*d'
  have ps : P*S=0 := by linarith only [p,q]
  have qr : Q*R=0 := by linarith only [p,q]
  have pr : 0<P^2+Q^2 := by
    have key : P^2+Q^2=(x^2+y^2)*((s-1)^2+t^2) := by dsimp [P,Q]; ring
    rw [key]; exact mul_pos (by nlinarith [sq_nonneg x,sq_pos_of_ne_zero hy])
      (by nlinarith [sq_nonneg (s-1),sq_pos_of_ne_zero ht])
  have rs : 0<R^2+S^2 := by
    have key : R^2+S^2=(s^2+t^2)*((x-1)^2+y^2) := by dsimp [R,S]; ring
    rw [key]; exact mul_pos (by nlinarith [sq_nonneg s,sq_pos_of_ne_zero ht])
      (by nlinarith [sq_nonneg (x-1),sq_pos_of_ne_zero hy])
  by_cases hp : P=0
  · have hq : Q ≠ 0 := by intro h; rw [hp,h] at pr; norm_num at pr
    have hr := (mul_eq_zero.mp qr).resolve_left hq
    dsimp [P,R] at hp hr
    have he : s=x := by linarith only [hp,hr]
    rw [he] at hp
    exact Or.inr ⟨he,by linarith only [hp]⟩
  · have hs := (mul_eq_zero.mp ps).resolve_left hp
    by_cases hr : R=0
    · rw [hs,hr] at rs; norm_num at rs
    · have hq := (mul_eq_zero.mp qr).resolve_right hr
      dsimp [Q,S] at hq hs
      have ht : t = -y := by linarith only [hs,hq]
      rw [ht] at hq
      have hz : y*(x+s-1)=0 := by linear_combination hq
      exact Or.inl ⟨by linarith only [(mul_eq_zero.mp hz).resolve_left hy],by linarith only [ht]⟩
end RainbowQuad

#print axioms RainbowQuad.midpoint
#print axioms RainbowQuad.classify

### NOTE 1785958 (brennanmceachran @ 2026-12-07T19:59:44.270674+00:00)
DONE: Part 3. Theorem two_pairs takes the actual six circle memberships per collision and distinct centers (forced by no four concyclic). Theorem three_equal constructs a center for the fourth triangle at the same radius and determines the fourth vertex as A+B+C-2O, where O is the circumcenter of ABC. Together: the only patterns are 1+1+1+1, 2+1+1, 2+2 (parallelogram), or 4 (orthocentric). The first two cases are not distinguished by these tests. Append to parts 1-2.


namespace RainbowQuad
theorem two_pairs {x y s t a b e f i j g h r R : ℝ}
    (hy : y ≠ 0) (ht : t ≠ 0) (cd : x ≠ s ∨ y ≠ t)
    (oAB : a ≠ i ∨ b ≠ j) (oCD : e ≠ g ∨ f ≠ h)
    (a0 : sq 0 0 a b = r) (a1 : sq 1 0 a b = r) (aC : sq x y a b = r)
    (b0 : sq 0 0 i j = r) (b1 : sq 1 0 i j = r) (bD : sq s t i j = r)
    (eC : sq x y e f = R) (eD : sq s t e f = R) (e0 : sq 0 0 e f = R)
    (gC : sq x y g h = R) (gD : sq s t g h = R) (g1 : sq 1 0 g h = R) :
    (x+s=1 ∧ y+t=0) ∨ (s=x ∧ y*t=x*(1-x)) := by
  have m := midpoint (Or.inl (show (0:ℝ) ≠ 1 by norm_num)) oAB a0 a1 b0 b1
  have n := midpoint cd oCD eC eD gC gD
  have ha : a=1/2 := by unfold sq at a0 a1; linarith
  have hi : i=1/2 := by unfold sq at b0 b1; linarith
  have hj : j= -b := by linarith [m.2]
  have hg : g=x+s-e := by linarith [n.1]
  have hh : h=y+t-f := by linarith [n.2]
  subst a; subst i; subst j; subst g; subst h
  exact classify hy ht (aC.trans a0.symm) (bD.trans b0.symm)
    (eC.trans e0.symm) (eD.trans e0.symm) (g1.trans e0.symm)

theorem three_equal {x y s t a b e f i j r : ℝ}
    (hy : y ≠ 0) (ht : t ≠ 0) (ne1 : a ≠ e ∨ b ≠ f)
    (ne2 : a ≠ i ∨ b ≠ j) (ne3 : e ≠ i ∨ f ≠ j)
    (a0 : sq 0 0 a b = r) (a1 : sq 1 0 a b = r) (aC : sq x y a b = r)
    (e0 : sq 0 0 e f = r) (e1 : sq 1 0 e f = r) (eD : sq s t e f = r)
    (i0 : sq 0 0 i j = r) (iC : sq x y i j = r) (iD : sq s t i j = r) :
    s=1+x-2*a ∧ t=y-2*b ∧ ∃ u v, sq 1 0 u v = r ∧ sq x y u v = r ∧ sq s t u v = r := by
  have m := midpoint (Or.inl (show (0:ℝ) ≠ 1 by norm_num)) ne1 a0 a1 e0 e1
  have n := midpoint (Or.inr hy.symm) ne2 a0 aC i0 iC
  have q := midpoint (Or.inr ht.symm) ne3 e0 eD i0 iD
  have hs : s=1+x-2*a := by linarith [m.1,n.1,q.1]
  have hv : t=y-2*b := by linarith [m.2,n.2,q.2]
  refine ⟨hs,hv,1+x-a,y-b,?_,?_,?_⟩
  · unfold sq at *; linear_combination aC
  · unfold sq at *; linear_combination a1
  · rw [hs,hv]; unfold sq at *; linear_combination a0
#print axioms two_pairs
#print axioms three_equal
end RainbowQuad

### NOTE 1785988 (brennanmceachran @ 2026-12-07T20:00:05.43932+00:00)
DONE: Counting consequence and remaining gap for the shared-edge term. Each of the two exceptional four-point patterns is a 3-(N,4,at-most-1) packing on its own. For the orthocentric blocks the three vertices determine their unique orthocenter. For parallelograms, the three possible completions of A,B,C are A+B-C, A+C-B, B+C-A. If two completions belonged to X, their midpoint would be A, B, or C, contradicting no three collinear. Thus the completions of any fixed pair into blocks in either family use disjoint pairs among the other N-2 points. At N=37 this gives at most 17 blocks through a pair, and at most 666*17/6 = 1887 blocks in each family.

If T is the number of unordered equal-radius triangle pairs sharing an edge and Q the number of four-sets supporting at least one such pair, the exact correction is T-Q=P+5H, where P counts 2+2 blocks and H counts orthocentric four-sets. This follows by counting 1,2,6 unordered equalities on the three possible bad four-set patterns. In particular summing 33 contributions per pair overcounts the four-set extension incidences by precisely 33(P+5H). Further overlaps across different four-sets in the same five-set can only decrease the union. The unhandled case consists of isolated shared-edge collisions (2+1+1), which can still extend to many bad five-sets. This identity alone does not establish n_5<=37.
