-- t369: geometric dictionary assembly for the sBsB (spreadB x spreadB) kill.
-- The A2-pipeline bridge: parameters s0..s4 -> the five spreadB points via the
-- t362 dictionary P(t) = ((1-t^2)/(1+t^2), 2t/(1+t^2)) (unit circle at origin),
-- p3 = (p0+p1) + P(s3), p4 = (p0+p2) + P(s4), and EVERY kill/antipodal family
-- of the t363/t367 factor trees maps to an exact GP-degeneracy:
--   s0s3+1=0 => p3=p1 | s1s3+1=0 => p3=p0 | s2s4+1=0 => p4=p0 | s0s4+1=0 => p2=p4
--   s0s2+1=0 => {0,1,2,4} concyclic (unit circle) | s0s1+1=0 => {0,1,2,3} concyclic
--   s0=s1, s0=s2, s1=s2 => p_i=p_j (true diagonal kills); T1={s1=s4,s2=s3} => p3=p4
-- Master disjunction: kill_locus_degenerate (10 cases). Self-contained:
-- re-derives master_sum + P_add_zero_of inline (compiled copy of t368 r4) so
-- this file needs only `import Mathlib`. Numerical backing: 106/106 roots
-- GP-degenerate (t368_degen_check), zero GP-valid.
-- Bridge status: system => locus remains the census step (numerical);
-- locus => degeneracy is COMPLETE and kernel-checked here.

import Mathlib

namespace OMA.Geo827

/-- Rational parametrization of the unit circle at the origin. -/
noncomputable def P (t : ℝ) : ℝ × ℝ := ((1 - t^2)/(1 + t^2), 2*t/(1 + t^2))

@[simp] theorem P_fst (t : ℝ) : (P t).1 = (1 - t^2)/(1 + t^2) := rfl
@[simp] theorem P_snd (t : ℝ) : (P t).2 = 2*t/(1 + t^2) := rfl

/-- The five spreadB points from the parameters (t362 PART 2 construction). -/
noncomputable def p0 (s : Fin 5 → ℝ) : ℝ × ℝ := P (s 0)
noncomputable def p1 (s : Fin 5 → ℝ) : ℝ × ℝ := P (s 1)
noncomputable def p2 (s : Fin 5 → ℝ) : ℝ × ℝ := P (s 2)
noncomputable def p3 (s : Fin 5 → ℝ) : ℝ × ℝ := (p0 s + p1 s) + P (s 3)
noncomputable def p4 (s : Fin 5 → ℝ) : ℝ × ℝ := (p0 s + p2 s) + P (s 4)

/-- Four points are concyclic: some circle passes through all of them. -/
def concyclic4 (a b c d : ℝ × ℝ) : Prop :=
  ∃ (ctr : ℝ × ℝ) (r : ℝ),
    (a.1 - ctr.1)^2 + (a.2 - ctr.2)^2 = r^2 ∧
    (b.1 - ctr.1)^2 + (b.2 - ctr.2)^2 = r^2 ∧
    (c.1 - ctr.1)^2 + (c.2 - ctr.2)^2 = r^2 ∧
    (d.1 - ctr.1)^2 + (d.2 - ctr.2)^2 = r^2

theorem unit_circle_id (t : ℝ) : (P t).1^2 + (P t).2^2 = 1 := by
  have h : (1 + t^2) ≠ 0 := by nlinarith [sq_nonneg t]
  simp [P]
  field_simp [h]
  ring

/-- Master identity, sum form (cleared) - compiled copy of Dict827.master_sum. -/
theorem master_sum (a b : ℝ) :
    ((1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2))^2
      + (2*a*(1 + b^2) + 2*b*(1 + a^2))^2
      = 4*(1 + a*b)^2*((1 - a*b)^2 + (a + b)^2) := by ring

/-- Forward antipodal coincidence: a*b + 1 = 0 kills both P-sum coordinates. -/
theorem P_add_zero_of (a b : ℝ) (h : a * b + 1 = 0) :
    (1 - a^2)/(1 + a^2) + (1 - b^2)/(1 + b^2) = 0
      ∧ 2*a/(1 + a^2) + 2*b/(1 + b^2) = 0 := by
  have h' : 1 + a*b = 0 := by linarith
  have hX : (1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2) = 0 := by
    have e : (1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2)
        = 2*(1 - a*b)*(1 + a*b) := by ring
    rw [e, h']; ring
  have hY : 2*a*(1 + b^2) + 2*b*(1 + a^2) = 0 := by
    have e : 2*a*(1 + b^2) + 2*b*(1 + a^2) = 2*(a + b)*(1 + a*b) := by ring
    rw [e, h']; ring
  constructor
  · have e : (1 - a^2)/(1 + a^2) + (1 - b^2)/(1 + b^2)
        = ((1 - a^2)*(1 + b^2) + (1 - b^2)*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    rw [e, hX]; simp
  · have e : 2*a/(1 + a^2) + 2*b/(1 + b^2)
        = (2*a*(1 + b^2) + 2*b*(1 + a^2)) / ((1 + a^2)*(1 + b^2)) := by
      field_simp
    rw [e, hY]; simp

/-- Helper: coordinate vanishes of P(a)+P(b) => the vector sum is zero. -/
theorem P_add_vec_zero (a b : ℝ) (h : a * b + 1 = 0) : P a + P b = 0 := by
  obtain ⟨hx, hy⟩ := P_add_zero_of a b h
  ext
  · simpa using hx
  · simpa using hy

/-- Exact vector identities of the construction (additive group tautologies). -/
theorem p3_sub_p1 (s : Fin 5 → ℝ) : p3 s - p1 s = p0 s + P (s 3) := by
  simp only [p3, p1, p0]; abel
theorem p3_sub_p0 (s : Fin 5 → ℝ) : p3 s - p0 s = p1 s + P (s 3) := by
  simp only [p3, p0, p1]; abel
theorem p4_sub_p0 (s : Fin 5 → ℝ) : p4 s - p0 s = p2 s + P (s 4) := by
  simp only [p4, p0, p2]; abel
theorem p4_sub_p2 (s : Fin 5 → ℝ) : p4 s - p2 s = p0 s + P (s 4) := by
  simp only [p4, p2, p0]; abel

/-- s0*s3 + 1 = 0 => p3 = p1 (the N2 kill factor is a coincidence). -/
theorem coincide_p3_p1 (s : Fin 5 → ℝ) (h : s 0 * s 3 + 1 = 0) : p3 s = p1 s := by
  have hsum : p0 s + P (s 3) = 0 := by
    have e : p0 s = P (s 0) := rfl
    rw [e]; exact P_add_vec_zero (s 0) (s 3) h
  rw [← sub_eq_zero, p3_sub_p1, hsum]

/-- s1*s3 + 1 = 0 => p3 = p0 (the N1 kill factor is a coincidence). -/
theorem coincide_p3_p0 (s : Fin 5 → ℝ) (h : s 1 * s 3 + 1 = 0) : p3 s = p0 s := by
  have hsum : p1 s + P (s 3) = 0 := by
    have e : p1 s = P (s 1) := rfl
    rw [e]; exact P_add_vec_zero (s 1) (s 3) h
  rw [← sub_eq_zero, p3_sub_p0, hsum]

/-- s2*s4 + 1 = 0 => p4 = p0 (nodeA's factor is |p4-p0|^2 * denoms). -/
theorem coincide_p4_p0 (s : Fin 5 → ℝ) (h : s 2 * s 4 + 1 = 0) : p4 s = p0 s := by
  have hsum : p2 s + P (s 4) = 0 := by
    have e : p2 s = P (s 2) := rfl
    rw [e]; exact P_add_vec_zero (s 2) (s 4) h
  rw [← sub_eq_zero, p4_sub_p0, hsum]

/-- s0*s4 + 1 = 0 => p2 = p4 (t362's "p2=p4 <=> s0*s4=-1", forward). -/
theorem coincide_p2_p4 (s : Fin 5 → ℝ) (h : s 0 * s 4 + 1 = 0) : p2 s = p4 s := by
  have hsum : p0 s + P (s 4) = 0 := by
    have e : p0 s = P (s 0) := rfl
    rw [e]; exact P_add_vec_zero (s 0) (s 4) h
  have h0 : p4 s - p2 s = 0 := by rw [p4_sub_p2, hsum]
  exact (sub_eq_zero.mp h0).symm

/-- s0*s2 + 1 = 0 => {p0,p1,p2,p4} concyclic (c2 = 0, all on unit circle). -/
theorem concyclic_0124 (s : Fin 5 → ℝ) (h : s 0 * s 2 + 1 = 0) :
    concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by
  have hp02 : p0 s + p2 s = 0 := by
    have e0 : p0 s = P (s 0) := rfl
    have e2 : p2 s = P (s 2) := rfl
    rw [e0, e2]; exact P_add_vec_zero (s 0) (s 2) h
  have hp4 : p4 s = P (s 4) := by
    have e : p4 s = (p0 s + p2 s) + P (s 4) := rfl
    rw [e, hp02]; simp
  use (0, 0), 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := unit_circle_id (s 0); simpa [p0] using this
  · have := unit_circle_id (s 1); simpa [p1] using this
  · have := unit_circle_id (s 2); simpa [p2] using this
  · rw [hp4]; have := unit_circle_id (s 4); simpa using this

/-- s0*s1 + 1 = 0 => {p0,p1,p2,p3} concyclic (c1 = 0, all on unit circle). -/
theorem concyclic_0123 (s : Fin 5 → ℝ) (h : s 0 * s 1 + 1 = 0) :
    concyclic4 (p0 s) (p1 s) (p2 s) (p3 s) := by
  have hp01 : p0 s + p1 s = 0 := by
    have e0 : p0 s = P (s 0) := rfl
    have e1 : p1 s = P (s 1) := rfl
    rw [e0, e1]; exact P_add_vec_zero (s 0) (s 1) h
  have hp3 : p3 s = P (s 3) := by
    have e : p3 s = (p0 s + p1 s) + P (s 3) := rfl
    rw [e, hp01]; simp
  use (0, 0), 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := unit_circle_id (s 0); simpa [p0] using this
  · have := unit_circle_id (s 1); simpa [p1] using this
  · have := unit_circle_id (s 2); simpa [p2] using this
  · rw [hp3]; have := unit_circle_id (s 3); simpa using this

/-- The three TRUE diagonal kill pairs are coincidences (P congruence):
    s0=s1, s0=s2, s1=s2. NOTE: s1=s4 (and s2=s3, s3=s4) are NOT individually
    geometric: p3, p4 are offset points (s1=s4 alone gives p4-p3 = p2-P(s3)).
    The census's s1-s4 kill roots were all T1 = {s1=s4, s2=s3}, handled below. -/
theorem coincide_01 (s : Fin 5 → ℝ) (h : s 0 = s 1) : p0 s = p1 s := by simp [p0, p1, h]
theorem coincide_02 (s : Fin 5 → ℝ) (h : s 0 = s 2) : p0 s = p2 s := by simp [p0, p2, h]
theorem coincide_12 (s : Fin 5 → ℝ) (h : s 1 = s 2) : p1 s = p2 s := by simp [p1, p2, h]

/-- T1 = {s1=s4, s2=s3} => p3 = p4 (abel tautology; covers the census's
    s1-s4 kill roots, which were all T1). -/
theorem coincide_p3_p4_T1 (s : Fin 5 → ℝ) (h14 : s 1 = s 4) (h23 : s 2 = s 3) :
    p3 s = p4 s := by
  have e3 : p3 s = p0 s + p1 s + p2 s := by
    have d : p3 s = (p0 s + p1 s) + P (s 3) := rfl
    rw [d, ← h23]; simp [p2]
  have e4 : p4 s = p0 s + p2 s + p1 s := by
    have d : p4 s = (p0 s + p2 s) + P (s 4) := rfl
    rw [d, ← h14]; simp [p1]
  rw [e3, e4]; abel

/-- MASTER KILL DISJUNCTION: any parameter vector on a kill/antipodal family
    yields an exactly GP-degenerate configuration (coincidence or concyclicity).
    Covers: N-kill antipodals (s0s3+1, s1s3+1, s2s4+1), nodeA antipodal
    (s2s4+1), census non-kill antipodals (s0s4+1, s0s2+1, s0s1+1), the three
    true diagonal kill pairs (s0=s1, s0=s2, s1=s2), and T1 = {s1=s4, s2=s3}.
    The s1=s4-alone slice case (NOT individually geometric) is handled by
    slice_kill below: on {s1=s4}, Q8=0 forces s3=s2 (T1) OR s1=s2 OR
    s0*s2=-1 - all three branches degeneracies. T7 = {s0s1+1, s1=s2=s4} is
    subsumed by its first member. -/
theorem kill_locus_degenerate (s : Fin 5 → ℝ)
    (h : s 0 * s 3 + 1 = 0 ∨ s 1 * s 3 + 1 = 0 ∨ s 2 * s 4 + 1 = 0
      ∨ s 0 * s 4 + 1 = 0 ∨ s 0 * s 2 + 1 = 0 ∨ s 0 * s 1 + 1 = 0
      ∨ s 0 = s 1 ∨ s 0 = s 2 ∨ s 1 = s 2
      ∨ (s 1 = s 4 ∧ s 2 = s 3)) :
    p3 s = p1 s ∨ p3 s = p0 s ∨ p4 s = p0 s ∨ p2 s = p4 s
      ∨ concyclic4 (p0 s) (p1 s) (p2 s) (p4 s)
      ∨ concyclic4 (p0 s) (p1 s) (p2 s) (p3 s)
      ∨ p0 s = p1 s ∨ p0 s = p2 s ∨ p1 s = p2 s ∨ p3 s = p4 s := by
  rcases h with h | h | h | h | h | h | h | h | h | ⟨h14, h23⟩
  · exact Or.inl (coincide_p3_p1 s h)
  · exact Or.inr (Or.inl (coincide_p3_p0 s h))
  · exact Or.inr (Or.inr (Or.inl (coincide_p4_p0 s h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (coincide_p2_p4 s h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (concyclic_0124 s h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (concyclic_0123 s h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (coincide_01 s h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (coincide_02 s h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (coincide_12 s h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      (coincide_p3_p4_T1 s h14 h23))))))))))


/-- Q8 (the N2 residual factor, t367) evaluated at parameters s - expanded form. -/
def Q8at (s : Fin 5 → ℝ) : ℝ := (1 : ℝ)*(s 4)^2 + (-1 : ℝ)*(s 3)*(s 4) + (1 : ℝ)*(s 2)*(s 4) + (-1 : ℝ)*(s 2)*(s 3) + (1 : ℝ)*(s 2)^2 + (2 : ℝ)*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 2)^2*(s 3)*(s 4)^3 + (-1 : ℝ)*(s 2)^3*(s 4)^3 + (1 : ℝ)*(s 2)^3*(s 3)*(s 4)^2 + (-2 : ℝ)*(s 1)*(s 4) + (2 : ℝ)*(s 1)*(s 3) + (-2 : ℝ)*(s 1)*(s 2) + (-4 : ℝ)*(s 1)*(s 2)*(s 3)*(s 4) + (-2 : ℝ)*(s 1)*(s 2)*(s 3)*(s 4)^3 + (2 : ℝ)*(s 1)*(s 2)^2*(s 4)^3 + (-2 : ℝ)*(s 1)*(s 2)^2*(s 3)*(s 4)^2 + (2 : ℝ)*(s 1)*(s 2)^3*(s 4)^2 + (-2 : ℝ)*(s 1)*(s 2)^3*(s 3)*(s 4) + (1 : ℝ)*(s 1)^2 + (2 : ℝ)*(s 1)^2*(s 3)*(s 4) + (1 : ℝ)*(s 1)^2*(s 3)*(s 4)^3 + (-2 : ℝ)*(s 1)^2*(s 2)*(s 4) + (-1 : ℝ)*(s 1)^2*(s 2)*(s 4)^3 + (2 : ℝ)*(s 1)^2*(s 2)*(s 3) + (1 : ℝ)*(s 1)^2*(s 2)*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 1)^2*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 1)^2*(s 2)^2*(s 3)*(s 4) + (-1 : ℝ)*(s 1)^2*(s 2)^3*(s 4) + (1 : ℝ)*(s 1)^2*(s 2)^3*(s 3) + (1 : ℝ)*(s 0)*(s 4)^3 + (-1 : ℝ)*(s 0)*(s 3)*(s 4)^2 + (1 : ℝ)*(s 0)*(s 2)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 2)*(s 3)*(s 4) + (1 : ℝ)*(s 0)*(s 2)^2*(s 4) + (2 : ℝ)*(s 0)*(s 2)^2*(s 4)^3 + (-1 : ℝ)*(s 0)*(s 2)^2*(s 3) + (-2 : ℝ)*(s 0)*(s 2)^2*(s 3)*(s 4)^2 + (1 : ℝ)*(s 0)*(s 2)^3 + (2 : ℝ)*(s 0)*(s 2)^3*(s 4)^2 + (1 : ℝ)*(s 0)*(s 2)^3*(s 3)*(s 4)^3 + (-2 : ℝ)*(s 0)*(s 1)*(s 4)^2 + (2 : ℝ)*(s 0)*(s 1)*(s 3)*(s 4) + (-2 : ℝ)*(s 0)*(s 1)*(s 2)*(s 4) + (2 : ℝ)*(s 0)*(s 1)*(s 2)*(s 3) + (-2 : ℝ)*(s 0)*(s 1)*(s 2)^2 + (-4 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 4)^2 + (-2 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 3)*(s 4)^3 + (2 : ℝ)*(s 0)*(s 1)*(s 2)^3*(s 4)^3 + (-2 : ℝ)*(s 0)*(s 1)*(s 2)^3*(s 3)*(s 4)^2 + (1 : ℝ)*(s 0)*(s 1)^2*(s 4) + (-1 : ℝ)*(s 0)*(s 1)^2*(s 3) + (1 : ℝ)*(s 0)*(s 1)^2*(s 2) + (2 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 3)*(s 4) + (1 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 3)*(s 4)^3 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 4)^3 + (1 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)^3*(s 4)^2 + (1 : ℝ)*(s 0)*(s 1)^2*(s 2)^3*(s 3)*(s 4)

/-- SLICE IDENTITY (exact, ring): Q8 with s4 := s1 factors as
    (s3-s2)*(s1-s2)*(s1^2+1)^2*(s0*s2+1). Over R the squared factor never
    vanishes, so Q8=0 on the slice {s1=s4} forces s3=s2 (T1: p3=p4) OR s1=s2
    (p1=p2) OR s0*s2=-1 (concyclic {0,1,2,4}) - the t369 GAP is closed by Q8 alone. -/
theorem slice_Q8_id (a b c d : ℝ) :
    (-1 : ℝ)*c*d + (1 : ℝ)*c^2 + (1 : ℝ)*b*d + (-1 : ℝ)*b*c + (-2 : ℝ)*b^2*c*d + (2 : ℝ)*b^2*c^2 + (2 : ℝ)*b^3*d + (-2 : ℝ)*b^3*c + (-1 : ℝ)*b^4*c*d + (1 : ℝ)*b^4*c^2 + (1 : ℝ)*b^5*d + (-1 : ℝ)*b^5*c + (-1 : ℝ)*a*c^2*d + (1 : ℝ)*a*c^3 + (1 : ℝ)*a*b*c*d + (-1 : ℝ)*a*b*c^2 + (-2 : ℝ)*a*b^2*c^2*d + (2 : ℝ)*a*b^2*c^3 + (2 : ℝ)*a*b^3*c*d + (-2 : ℝ)*a*b^3*c^2 + (-1 : ℝ)*a*b^4*c^2*d + (1 : ℝ)*a*b^4*c^3 + (1 : ℝ)*a*b^5*c*d + (-1 : ℝ)*a*b^5*c^2 = (d - c)*(b - c)*(b^2 + 1)^2*(a*c + 1) := by ring

/-- SLICE KILL: on the slice {s1=s4}, Q8=0 alone forces an exact degeneracy
(M/Q13/Q14 not needed). Closes the t369 gap; the full system implies Q8=0. -/
theorem slice_kill (s : Fin 5 → ℝ) (h14 : s 4 = s 1) (hQ : Q8at s = 0) :
    p3 s = p4 s ∨ p1 s = p2 s ∨ concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by
  have hQ0 : (s 3 - s 2) * (s 1 - s 2) * ((s 1)^2 + 1)^2 * ((s 0)*(s 2) + 1) = 0 := by
    have e : Q8at s = (-1 : ℝ)*(s 2)*(s 3) + (1 : ℝ)*(s 2)^2 + (1 : ℝ)*(s 1)*(s 3) + (-1 : ℝ)*(s 1)*(s 2) + (-2 : ℝ)*(s 1)^2*(s 2)*(s 3) + (2 : ℝ)*(s 1)^2*(s 2)^2 + (2 : ℝ)*(s 1)^3*(s 3) + (-2 : ℝ)*(s 1)^3*(s 2) + (-1 : ℝ)*(s 1)^4*(s 2)*(s 3) + (1 : ℝ)*(s 1)^4*(s 2)^2 + (1 : ℝ)*(s 1)^5*(s 3) + (-1 : ℝ)*(s 1)^5*(s 2) + (-1 : ℝ)*(s 0)*(s 2)^2*(s 3) + (1 : ℝ)*(s 0)*(s 2)^3 + (1 : ℝ)*(s 0)*(s 1)*(s 2)*(s 3) + (-1 : ℝ)*(s 0)*(s 1)*(s 2)^2 + (-2 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 3) + (2 : ℝ)*(s 0)*(s 1)^2*(s 2)^3 + (2 : ℝ)*(s 0)*(s 1)^3*(s 2)*(s 3) + (-2 : ℝ)*(s 0)*(s 1)^3*(s 2)^2 + (-1 : ℝ)*(s 0)*(s 1)^4*(s 2)^2*(s 3) + (1 : ℝ)*(s 0)*(s 1)^4*(s 2)^3 + (1 : ℝ)*(s 0)*(s 1)^5*(s 2)*(s 3) + (-1 : ℝ)*(s 0)*(s 1)^5*(s 2)^2 := by
      simp only [Q8at]; rw [h14]; ring
    rw [e] at hQ
    rwa [slice_Q8_id (s 0) (s 1) (s 2) (s 3)] at hQ
  have hne : ((s 1)^2 + 1)^2 ≠ 0 := ne_of_gt (by positivity)
  rcases mul_eq_zero.mp hQ0 with hA | hW
  · rcases mul_eq_zero.mp hA with hB | hZ
    · rcases mul_eq_zero.mp hB with hX | hY
      · exact Or.inl (coincide_p3_p4_T1 s h14.symm (by linarith))
      · exact Or.inr (Or.inl (coincide_12 s (by linarith)))
    · exfalso; exact hne hZ
  · exact Or.inr (Or.inr (concyclic_0124 s hW))


/-- M (the cap factor, t367) evaluated at parameters s - expanded form. -/
def Mat (s : Fin 5 → ℝ) : ℝ := (1 : ℝ)*(s 3)*(s 4) + (-1 : ℝ)*(s 3)^2 + (-1 : ℝ)*(s 2)*(s 4) + (1 : ℝ)*(s 2)*(s 3) + (1 : ℝ)*(s 2)*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 2)*(s 3)^2*(s 4) + (-1 : ℝ)*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 2)^2*(s 3)*(s 4) + (1 : ℝ)*(s 1)*(s 4) + (-1 : ℝ)*(s 1)*(s 3) + (-1 : ℝ)*(s 1)*(s 3)*(s 4)^2 + (1 : ℝ)*(s 1)*(s 3)^2*(s 4) + (1 : ℝ)*(s 1)*(s 2) + (1 : ℝ)*(s 1)*(s 2)*(s 4)^2 + (1 : ℝ)*(s 1)*(s 2)*(s 3)^2 + (1 : ℝ)*(s 1)*(s 2)*(s 3)^2*(s 4)^2 + (1 : ℝ)*(s 1)*(s 2)^2*(s 4) + (-1 : ℝ)*(s 1)*(s 2)^2*(s 3) + (-1 : ℝ)*(s 1)*(s 2)^2*(s 3)*(s 4)^2 + (1 : ℝ)*(s 1)*(s 2)^2*(s 3)^2*(s 4) + (-1 : ℝ)*(s 1)^2 + (1 : ℝ)*(s 1)^2*(s 3)*(s 4) + (-3 : ℝ)*(s 1)^2*(s 3)^2 + (-1 : ℝ)*(s 1)^2*(s 3)^2*(s 4)^2 + (-1 : ℝ)*(s 1)^2*(s 2)*(s 4) + (1 : ℝ)*(s 1)^2*(s 2)*(s 3) + (1 : ℝ)*(s 1)^2*(s 2)*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 1)^2*(s 2)*(s 3)^2*(s 4) + (1 : ℝ)*(s 1)^2*(s 2)^2*(s 3)*(s 4) + (-1 : ℝ)*(s 1)^2*(s 2)^2*(s 3)^2 + (-1 : ℝ)*(s 0)*(s 4) + (1 : ℝ)*(s 0)*(s 3) + (1 : ℝ)*(s 0)*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 3)^2*(s 4) + (-1 : ℝ)*(s 0)*(s 2) + (-1 : ℝ)*(s 0)*(s 2)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 2)*(s 3)^2 + (-1 : ℝ)*(s 0)*(s 2)*(s 3)^2*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 2)^2*(s 4) + (1 : ℝ)*(s 0)*(s 2)^2*(s 3) + (1 : ℝ)*(s 0)*(s 2)^2*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 2)^2*(s 3)^2*(s 4) + (1 : ℝ)*(s 0)*(s 1) + (1 : ℝ)*(s 0)*(s 1)*(s 4)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 3)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 3)^2*(s 4)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 2)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 3)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 3)^2*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 4) + (1 : ℝ)*(s 0)*(s 1)^2*(s 3) + (1 : ℝ)*(s 0)*(s 1)^2*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 3)^2*(s 4) + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2) + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 3)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 3)^2*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 4) + (1 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 3) + (1 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 3)^2*(s 4) + (-1 : ℝ)*(s 0)^2*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 3)*(s 4) + (-1 : ℝ)*(s 0)^2*(s 2)*(s 4) + (1 : ℝ)*(s 0)^2*(s 2)*(s 3) + (1 : ℝ)*(s 0)^2*(s 2)*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)^2*(s 2)*(s 3)^2*(s 4) + (-1 : ℝ)*(s 0)^2*(s 2)^2 + (-3 : ℝ)*(s 0)^2*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 2)^2*(s 3)*(s 4) + (-1 : ℝ)*(s 0)^2*(s 2)^2*(s 3)^2*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 4) + (-1 : ℝ)*(s 0)^2*(s 1)*(s 3) + (-1 : ℝ)*(s 0)^2*(s 1)*(s 3)*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 3)^2*(s 4) + (1 : ℝ)*(s 0)^2*(s 1)*(s 2) + (1 : ℝ)*(s 0)^2*(s 1)*(s 2)*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 2)*(s 3)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 2)*(s 3)^2*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 2)^2*(s 4) + (-1 : ℝ)*(s 0)^2*(s 1)*(s 2)^2*(s 3) + (-1 : ℝ)*(s 0)^2*(s 1)*(s 2)^2*(s 3)*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 2)^2*(s 3)^2*(s 4) + (1 : ℝ)*(s 0)^2*(s 1)^2*(s 3)*(s 4) + (-1 : ℝ)*(s 0)^2*(s 1)^2*(s 3)^2 + (-1 : ℝ)*(s 0)^2*(s 1)^2*(s 2)*(s 4) + (1 : ℝ)*(s 0)^2*(s 1)^2*(s 2)*(s 3) + (1 : ℝ)*(s 0)^2*(s 1)^2*(s 2)*(s 3)*(s 4)^2 + (-1 : ℝ)*(s 0)^2*(s 1)^2*(s 2)*(s 3)^2*(s 4) + (-1 : ℝ)*(s 0)^2*(s 1)^2*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 0)^2*(s 1)^2*(s 2)^2*(s 3)*(s 4)

/-- SLICE IDENTITY {s2=s3}: Q8(a,b,c,c,d) = (d-b)^2*(a*d+1)*(c^2+1)^2 (ring). -/
theorem slice_Q823_id (a b c d : ℝ) :
    (1 : ℝ)*d^2 + (2 : ℝ)*c^2*d^2 + (1 : ℝ)*c^4*d^2 + (-2 : ℝ)*b*d + (-4 : ℝ)*b*c^2*d + (-2 : ℝ)*b*c^4*d + (1 : ℝ)*b^2 + (2 : ℝ)*b^2*c^2 + (1 : ℝ)*b^2*c^4 + (1 : ℝ)*a*d^3 + (2 : ℝ)*a*c^2*d^3 + (1 : ℝ)*a*c^4*d^3 + (-2 : ℝ)*a*b*d^2 + (-4 : ℝ)*a*b*c^2*d^2 + (-2 : ℝ)*a*b*c^4*d^2 + (1 : ℝ)*a*b^2*d + (2 : ℝ)*a*b^2*c^2*d + (1 : ℝ)*a*b^2*c^4*d = (d - b)^2 * (a*d + 1) * (c^2 + 1)^2 := by ring

/-- SLICE IDENTITY {s3=s4}: M(a,b,c,d,d) = (a-b)*(b-c)*(a*c+1)*(d^2+1)^2 (ring). -/
theorem slice_M34_id (a b c d : ℝ) :
    (1 : ℝ)*b*c + (2 : ℝ)*b*c*d^2 + (1 : ℝ)*b*c*d^4 + (-1 : ℝ)*b^2 + (-2 : ℝ)*b^2*d^2 + (-1 : ℝ)*b^2*d^4 + (-1 : ℝ)*a*c + (-2 : ℝ)*a*c*d^2 + (-1 : ℝ)*a*c*d^4 + (1 : ℝ)*a*b + (2 : ℝ)*a*b*d^2 + (1 : ℝ)*a*b*d^4 + (1 : ℝ)*a*b*c^2 + (2 : ℝ)*a*b*c^2*d^2 + (1 : ℝ)*a*b*c^2*d^4 + (-1 : ℝ)*a*b^2*c + (-2 : ℝ)*a*b^2*c*d^2 + (-1 : ℝ)*a*b^2*c*d^4 + (-1 : ℝ)*a^2*c^2 + (-2 : ℝ)*a^2*c^2*d^2 + (-1 : ℝ)*a^2*c^2*d^4 + (1 : ℝ)*a^2*b*c + (2 : ℝ)*a^2*b*c*d^2 + (1 : ℝ)*a^2*b*c*d^4 = (a - b)*(b - c)*(a*c + 1)*(d^2 + 1)^2 := by ring

/-- SLICE IDENTITY {s0=s3}: M(a,b,c,a,d) = -((b-c)*(b-d)*(c*d+1)*(a^2+1)^2) (ring). -/
theorem slice_M03_id (a b c d : ℝ) :
    (-1 : ℝ)*c*d + (-1 : ℝ)*c^2*d^2 + (1 : ℝ)*b*d + (1 : ℝ)*b*c + (1 : ℝ)*b*c*d^2 + (1 : ℝ)*b*c^2*d + (-1 : ℝ)*b^2 + (-1 : ℝ)*b^2*c*d + (-2 : ℝ)*a^2*c*d + (-2 : ℝ)*a^2*c^2*d^2 + (2 : ℝ)*a^2*b*d + (2 : ℝ)*a^2*b*c + (2 : ℝ)*a^2*b*c*d^2 + (2 : ℝ)*a^2*b*c^2*d + (-2 : ℝ)*a^2*b^2 + (-2 : ℝ)*a^2*b^2*c*d + (-1 : ℝ)*a^4*c*d + (-1 : ℝ)*a^4*c^2*d^2 + (1 : ℝ)*a^4*b*d + (1 : ℝ)*a^4*b*c + (1 : ℝ)*a^4*b*c*d^2 + (1 : ℝ)*a^4*b*c^2*d + (-1 : ℝ)*a^4*b^2 + (-1 : ℝ)*a^4*b^2*c*d = -((b - c)*(b - d)*(c*d + 1)*(a^2 + 1)^2) := by ring

/-- SLICE KILL {s2=s3}: Q8=0 forces T1 (p3=p4) or p2=p4. Closes lagging
    K-factor s2-s3 (t371 ledger). -/
theorem slice23_kill (s : Fin 5 → ℝ) (h23 : s 2 = s 3) (hQ : Q8at s = 0) :
    p3 s = p4 s ∨ p2 s = p4 s := by
  have hQ0 : (s 4 - s 1)^2 * ((s 0)*(s 4) + 1) * ((s 2)^2 + 1)^2 = 0 := by
    have e : Q8at s = (1 : ℝ)*(s 4)^2 + (2 : ℝ)*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 2)^4*(s 4)^2 + (-2 : ℝ)*(s 1)*(s 4) + (-4 : ℝ)*(s 1)*(s 2)^2*(s 4) + (-2 : ℝ)*(s 1)*(s 2)^4*(s 4) + (1 : ℝ)*(s 1)^2 + (2 : ℝ)*(s 1)^2*(s 2)^2 + (1 : ℝ)*(s 1)^2*(s 2)^4 + (1 : ℝ)*(s 0)*(s 4)^3 + (2 : ℝ)*(s 0)*(s 2)^2*(s 4)^3 + (1 : ℝ)*(s 0)*(s 2)^4*(s 4)^3 + (-2 : ℝ)*(s 0)*(s 1)*(s 4)^2 + (-4 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 4)^2 + (-2 : ℝ)*(s 0)*(s 1)*(s 2)^4*(s 4)^2 + (1 : ℝ)*(s 0)*(s 1)^2*(s 4) + (2 : ℝ)*(s 0)*(s 1)^2*(s 2)^2*(s 4) + (1 : ℝ)*(s 0)*(s 1)^2*(s 2)^4*(s 4) := by
      simp only [Q8at]; rw [← h23]; ring
    rw [e] at hQ
    rwa [slice_Q823_id (s 0) (s 1) (s 2) (s 4)] at hQ
  have hne : ((s 2)^2 + 1)^2 ≠ 0 := ne_of_gt (by positivity)
  rcases mul_eq_zero.mp hQ0 with hA | hZ
  · rcases mul_eq_zero.mp hA with hS | hW
    · have h41 : s 4 - s 1 = 0 := by
        rw [pow_two] at hS
        exact (mul_eq_zero.mp hS).elim id id
      exact Or.inl (coincide_p3_p4_T1 s (by linarith) h23)
    · exact Or.inr (coincide_p2_p4 s hW)
  · exfalso; exact hne hZ

/-- SLICE KILL {s3=s4}: M=0 forces p0=p1 or p1=p2 or concyclic{0,1,2,4}.
    Closes lagging K-factor s3-s4. -/
theorem slice34_kill (s : Fin 5 → ℝ) (h34 : s 3 = s 4) (hM : Mat s = 0) :
    p0 s = p1 s ∨ p1 s = p2 s ∨ concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by
  have hM0 : (s 0 - s 1) * (s 1 - s 2) * ((s 0)*(s 2) + 1) * ((s 3)^2 + 1)^2 = 0 := by
    have e : Mat s = (1 : ℝ)*(s 1)*(s 2) + (2 : ℝ)*(s 1)*(s 2)*(s 3)^2 + (1 : ℝ)*(s 1)*(s 2)*(s 3)^4 + (-1 : ℝ)*(s 1)^2 + (-2 : ℝ)*(s 1)^2*(s 3)^2 + (-1 : ℝ)*(s 1)^2*(s 3)^4 + (-1 : ℝ)*(s 0)*(s 2) + (-2 : ℝ)*(s 0)*(s 2)*(s 3)^2 + (-1 : ℝ)*(s 0)*(s 2)*(s 3)^4 + (1 : ℝ)*(s 0)*(s 1) + (2 : ℝ)*(s 0)*(s 1)*(s 3)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 3)^4 + (1 : ℝ)*(s 0)*(s 1)*(s 2)^2 + (2 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 3)^2 + (1 : ℝ)*(s 0)*(s 1)*(s 2)^2*(s 3)^4 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2) + (-2 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 3)^2 + (-1 : ℝ)*(s 0)*(s 1)^2*(s 2)*(s 3)^4 + (-1 : ℝ)*(s 0)^2*(s 2)^2 + (-2 : ℝ)*(s 0)^2*(s 2)^2*(s 3)^2 + (-1 : ℝ)*(s 0)^2*(s 2)^2*(s 3)^4 + (1 : ℝ)*(s 0)^2*(s 1)*(s 2) + (2 : ℝ)*(s 0)^2*(s 1)*(s 2)*(s 3)^2 + (1 : ℝ)*(s 0)^2*(s 1)*(s 2)*(s 3)^4 := by
      simp only [Mat]; rw [← h34]; ring
    rw [e] at hM
    rwa [slice_M34_id (s 0) (s 1) (s 2) (s 3)] at hM
  have hne : ((s 3)^2 + 1)^2 ≠ 0 := ne_of_gt (by positivity)
  rcases mul_eq_zero.mp hM0 with hA | hZ
  · rcases mul_eq_zero.mp hA with hB | hW
    · rcases mul_eq_zero.mp hB with h1 | h2
      · exact Or.inl (coincide_01 s (by linarith))
      · exact Or.inr (Or.inl (coincide_12 s (by linarith)))
    · exact Or.inr (Or.inr (concyclic_0124 s hW))
  · exfalso; exact hne hZ

/-- SLICE KILL {s0=s3}: M=0 (+ Q8=0 for the s1=s4 branch) forces p1=p2 or
    p3=p4 or p2=p4 or p4=p0 or concyclic{0,1,2,4}. Closes lagging K-factor s0-s3. -/
theorem slice03_kill (s : Fin 5 → ℝ) (h03 : s 0 = s 3) (hM : Mat s = 0) (hQ : Q8at s = 0) :
    p1 s = p2 s ∨ p3 s = p4 s ∨ p2 s = p4 s ∨ p4 s = p0 s
      ∨ concyclic4 (p0 s) (p1 s) (p2 s) (p4 s) := by
  have hM0 : -((s 1 - s 2) * (s 1 - s 4) * ((s 2)*(s 4) + 1) * ((s 0)^2 + 1)^2) = 0 := by
    have e : Mat s = (-1 : ℝ)*(s 2)*(s 4) + (-1 : ℝ)*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 1)*(s 4) + (1 : ℝ)*(s 1)*(s 2) + (1 : ℝ)*(s 1)*(s 2)*(s 4)^2 + (1 : ℝ)*(s 1)*(s 2)^2*(s 4) + (-1 : ℝ)*(s 1)^2 + (-1 : ℝ)*(s 1)^2*(s 2)*(s 4) + (-2 : ℝ)*(s 0)^2*(s 2)*(s 4) + (-2 : ℝ)*(s 0)^2*(s 2)^2*(s 4)^2 + (2 : ℝ)*(s 0)^2*(s 1)*(s 4) + (2 : ℝ)*(s 0)^2*(s 1)*(s 2) + (2 : ℝ)*(s 0)^2*(s 1)*(s 2)*(s 4)^2 + (2 : ℝ)*(s 0)^2*(s 1)*(s 2)^2*(s 4) + (-2 : ℝ)*(s 0)^2*(s 1)^2 + (-2 : ℝ)*(s 0)^2*(s 1)^2*(s 2)*(s 4) + (-1 : ℝ)*(s 0)^4*(s 2)*(s 4) + (-1 : ℝ)*(s 0)^4*(s 2)^2*(s 4)^2 + (1 : ℝ)*(s 0)^4*(s 1)*(s 4) + (1 : ℝ)*(s 0)^4*(s 1)*(s 2) + (1 : ℝ)*(s 0)^4*(s 1)*(s 2)*(s 4)^2 + (1 : ℝ)*(s 0)^4*(s 1)*(s 2)^2*(s 4) + (-1 : ℝ)*(s 0)^4*(s 1)^2 + (-1 : ℝ)*(s 0)^4*(s 1)^2*(s 2)*(s 4) := by
      simp only [Mat]; rw [← h03]; ring
    rw [e] at hM
    rwa [slice_M03_id (s 0) (s 1) (s 2) (s 4)] at hM
  have hP : (s 1 - s 2) * (s 1 - s 4) * ((s 2)*(s 4) + 1) * ((s 0)^2 + 1)^2 = 0 := by
    linarith [hM0]
  have hne : ((s 0)^2 + 1)^2 ≠ 0 := ne_of_gt (by positivity)
  rcases mul_eq_zero.mp hP with hA | hZ
  · rcases mul_eq_zero.mp hA with hB | hW
    · rcases mul_eq_zero.mp hB with h1 | h4
      · exact Or.inl (coincide_12 s (by linarith))
      · have sk := slice_kill s (by linarith) hQ
        rcases sk with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (coincide_p4_p0 s hW))))
  · exfalso; exact hne hZ

end OMA.Geo827
