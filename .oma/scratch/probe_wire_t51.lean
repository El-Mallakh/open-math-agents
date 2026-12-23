/- t51 PROBE r2: wiring patterns for the H1 leaf, mini literals.
   r1 LESSONS: (a) `List.map (fun n => (n : ℚ))` mis-elaborates the domain -
   use `Nat.cast (R := ℚ)`; (b) `subst` fails on def-constants (yblocks = [...]) -
   unfold with `simp only [yblocks, yb0, ...]` instead; (c) `import Mathlib` needed
   for interval_cases; (d) List.getD_mem takes q < length, membership gives it via
   List.lt_length. -/
import Mathlib

set_option maxRecDepth 400000

namespace OMA.ProbeT51

-- ==== pattern 1: uniform-block getD bridge + Nat->Q cast ====
def yb0 : List Nat := [31, 17, 5]
def yb1 : List Nat := [0, 9, 0]
def yblocks : List (List Nat) := [yb0, yb1]
def yAt (k : Nat) : Nat := (yblocks.getD (k / 3) []).getD (k % 3) 0
def Yq : List ℚ := yblocks.flatten.map (Nat.cast (R := ℚ))

example : yb0.length = 3 := by rfl
example : yb1.length = 3 := by rfl

-- the key bridge: getD on the flattened cast list = cast of yAt (k < 6)
example (k : Nat) (hk : k < 6) : Yq.getD k 0 = (yAt k : ℚ) := by
  interval_cases k <;> simp [Yq, yAt, yblocks, yb0, yb1, List.getD, List.flatten]

-- uniformity in the shape the scale proof will use:
example : ∀ b ∈ yblocks, b.length = 3 := by
  intro b hb
  simp only [yblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> rfl

-- getD of flatten via block getD (the scale identity, mini form):
example (k : Nat) (hk : k < 6) :
    yblocks.flatten.getD k 0 = (yblocks.getD (k / 3) []).getD (k % 3) 0 := by
  have hb : ∀ b ∈ yblocks, b.length = 3 := by
    intro b hb
    simp only [yblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> rfl
  interval_cases k <;> simp [List.getD, List.flatten, yblocks, yb0, yb1]

-- ==== pattern 2: List.all fold -> forall-membership (index-based access) ====
def flatY : List Nat := [31, 17, 5, 0, 9, 0]
def okPair (p : Nat × Nat) : Bool := p.1 < 6 && p.2 = flatY.getD p.1 0
def incChunk0 : List (Nat × List (Nat × Nat)) :=
  [(0, [(0, 31), (1, 17)]), (1, [(4, 9)]), (2, [])]
def okInc : Nat × List (Nat × Nat) → Bool
  | (_, ps) => ps.all okPair
example : incChunk0.all okInc = true := by rfl

-- membership -> index bound (the scale form: nodes < 101325 give it arithmetically)
-- r3 LESSON: List.getD_mem does not exist in v4.33.1 - route via
-- List.getD_eq_getElem + List.getElem_mem; default element needs ascription.
-- r6 LESSON: okInc e does NOT reduce for stuck e (getD expr) - the match needs a
-- literal Prod.mk; case-split via obtain first (defeq then closes by exact).
theorem okPair_of_okInc {e : Nat × List (Nat × Nat)} (h : okInc e = true) :
    ∀ kv ∈ e.snd, okPair kv = true := by
  obtain ⟨q, ps⟩ := e
  exact List.all_eq_true.mp h

example (q : Nat) (hq : q < incChunk0.length) :
    ∀ kv ∈ (incChunk0.getD q (0, ([] : List (Nat × Nat)))).snd, okPair kv = true := by
  have hall : incChunk0.all okInc = true := by rfl
  rw [List.all_eq_true] at hall
  have hmem : incChunk0.getD q (0, ([] : List (Nat × Nat))) ∈ incChunk0 := by
    -- r5 LESSON: getD_eq_getElem takes l explicitly (section var); use named args
    rw [List.getD_eq_getElem (l := incChunk0) (d := (0, ([] : List (Nat × Nat)))) hq]
    exact List.getElem_mem hq
  exact okPair_of_okInc (hall _ hmem)

-- okPair unpack -> index + value facts
example (p : Nat × Nat) (h : okPair p = true) :
    p.1 < 6 ∧ p.2 = flatY.getD p.1 0 := by
  simpa [okPair, Bool.and_eq_true] using h

-- ==== pattern 3: sortedLt -> Pairwise (<) -> Nodup ====
def sortedLt : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a < b && sortedLt (b :: t)

-- r3 LESSONS: Bool.and_iff does not exist - use Bool.and_eq_true; core
-- Pairwise.cons takes (∀ a' ∈ l, r a a') + recursive Pairwise, NOT a single rel;
-- singleton case = vacuous cons over .nil.
theorem pairwise_lt_of_sortedLt : ∀ (l : List Nat), sortedLt l = true → List.Pairwise (· < ·) l
  | [], _ => .nil
  | [_], _ => List.Pairwise.cons (by simp) .nil
  | a :: b :: t, h => by
    simp [sortedLt, Bool.and_eq_true] at h
    obtain ⟨hab, ht⟩ := h
    have hpt : List.Pairwise (· < ·) (b :: t) := pairwise_lt_of_sortedLt (b :: t) ht
    have hhead : ∀ y ∈ t, b < y := (List.pairwise_cons.mp hpt).1
    refine List.Pairwise.cons (fun x hx => ?_) hpt
    -- x ∈ b :: t: x = b gives hab; x ∈ t gives b < x by hpt's head clause, then trans
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab
    · exact Nat.lt_trans hab (hhead x hx')

-- r5 LESSON: Pairwise.imp takes one implication fun {a b} (h : r a b) : s a b
example : ([1, 3, 5] : List Nat).Nodup :=
  (pairwise_lt_of_sortedLt _ (by rfl)).imp (fun h => Nat.ne_of_lt h)

-- ==== pattern 4: sum-of-casts = cast-of-sum ====
example (l : List Nat) : (l.map (Nat.cast (R := ℚ))).sum = (l.sum : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    -- r9: VERIFIED sequence (dbg_cast.lean variant A, compiles clean): split the
    -- simp first, then rw [ih], push_cast pushes the RHS cast inward, ring closes.
    -- LESSON: the combined rw [..., sum_cons, ih] r8 attempt left a stuck
    -- CharZero ?m at push_cast; the split sequence elaborates the goal ring eagerly.
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    push_cast
    ring

-- ==== pattern 5: File-A Nat ineq -> Q form ====
example (c s kz : Nat) (h : c ≤ s + kz) :
    (c : ℚ) ≤ (s : ℚ) + (kz : ℚ) := by
  -- r10 LESSON: bare `have := Nat.cast_le.mpr h` leaves the cast target as ?m
  -- (CharZero ?m stuck at col 10 - the r7/r8/r9 error was THIS line all along,
  -- pattern 4 went green at r9). Ascribe the goal, then exact_mod_cast.
  -- r11 LESSON: exact_mod_cast ALREADY push_cast-normalizes both sides (the goal
  -- (c:Q) <= (s:Q)+(kz:Q) is the pushed form of (c:Q) <= ((s+kz):Q)), so h2 alone
  -- closes - no manual cast-add rewrite needed (r10: nothing left to rewrite).
  exact_mod_cast h

end OMA.ProbeT51
