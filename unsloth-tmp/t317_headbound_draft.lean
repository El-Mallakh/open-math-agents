import Mathlib

-- ============================================================================
-- t317_headbound_draft.lean: the parent module's PRIVATE decide machinery,
-- copied verbatim (private stripped) from
-- OMAReductions/R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.lean
-- (credit @k-karthik-pai), for the UNCONDITIONAL assembly of leaf_vbound_245:
--   cutoff : (leaf shape) 200*prod_T q <= 493*prod_T (q-1)  [13 in s case]
--   headBound : decide +kernel over wheel + screens at 7/11/13, range 1024
-- Purpose: discharge the hT hypothesis of wiring_t317's leaf_vbound_245,
-- making the 245-refinement unconditional (then the residual is ONLY the
-- final kill for |v| >= 245 - global-arithmetic, see NOTES t317).
-- Line ranges verified by grep before extraction (41-53, 55-61, 63-68, 70,
-- 72-73, 75-77, 79-80, 82-83, 84-86, 88-116).
-- ============================================================================

theorem subsetBound (s t : Finset ℕ) (sub : s ⊆ t) (C : ℕ)
    (bound : 200 * (∏ q ∈ t, q) ≤ C * ∏ q ∈ t, (q-1))
    (pos : ∀ q ∈ t, 0 < q) :
    200 * (∏ q ∈ s, q) ≤ C * ∏ q ∈ s, (q-1) := by
  have hp : 0 < ∏ q ∈ t \ s, q :=
    Finset.prod_pos fun q h => pos q (Finset.mem_sdiff.mp h).1
  have le : (∏ q ∈ t \ s, (q-1)) ≤ ∏ q ∈ t \ s, q :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ 200, mul_left_comm _ C, Finset.prod_sdiff sub]
  exact bound.trans (Nat.mul_le_mul_left C (by
    rw [← Finset.prod_sdiff (f := fun q => q-1) sub]
    exact Nat.mul_le_mul_right _ le))

theorem noSmallDiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    q = p ∨ q % p ≠ 0 := by
  by_cases he : q = p
  · exact Or.inl he
  · right
    intro h
    exact he (((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left hp.ne_one).symm

def wheel (q : ℕ) : Prop :=
  q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q ≠ 1 ∧
  (q = 7 ∨ q % 7 ≠ 0) ∧ (q = 11 ∨ q % 11 ≠ 0)  ∧
  (q = 13 ∨ q % 13 ≠ 0) ∧ (q = 17 ∨ q % 17 ≠ 0)  ∧
  (q = 19 ∨ q % 19 ≠ 0) ∧ (q = 23 ∨ q % 23 ≠ 0)  ∧
  (q = 29 ∨ q % 29 ≠ 0) ∧ (q = 31 ∨ q % 31 ≠ 0)

instance (q : ℕ) : Decidable (wheel q) := by unfold wheel; infer_instance

def screen (p q : ℕ) (member : Bool) : Prop :=
  if member then q%p ≠ 1 else q ≠ p

instance (p q : ℕ) (member : Bool) : Decidable (screen p q member) := by
  unfold screen
  infer_instance

def headSet (u v w : Bool) : Finset ℕ :=
  (Finset.range 1024).filter fun q => wheel q ∧ screen 7 q u ∧ screen 11 q v ∧ screen 13 q w

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in

theorem headBound (u v w : Bool) :
    200 * (∏ q ∈ headSet u v w, q) ≤ (if w then 493 else 483) * ∏ q ∈ headSet u v w, (q-1) := by
  cases u <;> cases v <;> cases w <;> decide +kernel

theorem cutoff (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (no3 : 3 ∉ s) (no5 : 5 ∉ s) (excl : ∀ r ∈ s, ∀ q ∈ s, q%r ≠ 1) :
    let T := s.filter (fun q => q < 1024)
    200 * (∏ q ∈ T, q) ≤ (if 13 ∈ s then 493 else 483) * ∏ q ∈ T, (q-1) := by
  let u := decide (7 ∈ s)
  let v := decide (11 ∈ s)
  let w := decide (13 ∈ s)
  have h := headBound u v w
  have hs (r q : ℕ) (hq : q ∈ s) : screen r q (decide (r ∈ s)) := by
    by_cases hr : r ∈ s
    · simpa [screen,hr] using excl r hr q hq
    · simpa [screen,hr] using (show q ≠ r from fun h => hr (h ▸ hq))
  have sub : s.filter (fun q => q < 1024) ⊆ headSet u v w := by
    intro q hq
    obtain ⟨m,lt⟩ := Finset.mem_filter.mp hq
    have h3 := (noSmallDiv Nat.prime_three (hp q m).1).resolve_left (fun h => no3 (h ▸ m))
    have h5 := (noSmallDiv (by decide : (5:ℕ).Prime) (hp q m).1).resolve_left (fun h => no5 (h ▸ m))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, ?_, hs 7 q m, hs 11 q m, hs 13 q m⟩
    exact ⟨Nat.odd_iff.mp (hp q m).2,h3,h5,(hp q m).1.ne_one,
      noSmallDiv (by decide : (7:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (11:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (13:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (17:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (19:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (23:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (29:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (31:ℕ).Prime) (hp q m).1⟩
  have pos : ∀ q ∈ headSet u v w, 0 < q := by
    intro q hq
    have hq' : wheel q := (Finset.mem_filter.mp hq).2.1
    have := hq'.1
    omega
  simpa [w] using subsetBound _ _ sub (if w then 493 else 483) h pos
