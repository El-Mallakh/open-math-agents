import Mathlib

/-!
# Erdős 827 — kernel certificate of the near-boundary exclusion arithmetic

Formalizes `near-boundary-counts.py` (gabrielmontufar/open-math-agents, the
"high-parallelogram boundary" audit) as an exact `Int` computation and
kernel-proves, for every (D, P) row the script emits, that the refined
boundary exclusion holds: `5 · complete > available` (plus the D = 12464
side-asserts `xi ≤ 237`, `m ≤ 7`).

This is the arithmetic core of the sharpened boundary `D <= 12460 (P >= 154)`
(desk note #1806865). It certifies the NUMBERS; the geometric meaning of
`complete / surplus / multiplicity` (complete six-set cross-edge matching,
face multiplicity m(Y)) is gabrielmontufar's. Every `def` below mirrors the
script line-for-line (Int floor-division = Python `//`, explicit `max 0`,
`Nat.sqrt` = `isqrt`); each `val_*` theorem re-derives the script's printed
values, so a mismatch with the model would fail to compile.

Proofs are `simp; norm_num` (pure kernel: the `@[simp]` defs unfold to literal
integer arithmetic, `norm_num` evaluates it incl. `Nat.sqrt`). No `sorry`, no
`native_decide` trust axiom.
-/

namespace E827BoundaryArith

/-- C(37,3): number of triples in the 37-point ground set. -/
@[simp] def totalTriples : Int := 7770
/-- C(37,5): number of five-subsets. -/
@[simp] def totalFives : Int := 435897

/-- `pairs = (22644 - D)/2 = T` (D even, exact). -/
@[simp] def pairs (D : Int) : Int := (22644 - D) / 2
/-- Energy cap `803862 - 18*D`. -/
@[simp] def energyCap (D : Int) : Int := 803862 - 18 * D
/-- Parallelogram budget `5802192 - 458*D`. -/
@[simp] def budget (D : Int) : Int := 5802192 - 458 * D

/-- `bad_fours = T - P`. -/
@[simp] def badFours (D P : Int) : Int := pairs D - P
/-- `w_min = 8*bad_fours - 3*C(37,3)`. -/
@[simp] def wMin (D P : Int) : Int := 8 * badFours D P - 3 * totalTriples
/-- `clean_base = C(37,5) - 33*bad_fours`. -/
@[simp] def cleanBase (D P : Int) : Int := totalFives - 33 * badFours D P
/-- `overlap_max = (energy_cap - 4*T)/2 - clean_base`. -/
@[simp] def overlapMax (D P : Int) : Int := (energyCap D - 4 * pairs D) / 2 - cleanBase D P
/-- `xi = 5*overlap_max/2 - w_min`. -/
@[simp] def xi (D P : Int) : Int := 5 * overlapMax D P / 2 - wMin D P
/-- `partial = (5*overlap_max - 2*w_min)/3`. -/
@[simp] def partialCnt (D P : Int) : Int := (5 * overlapMax D P - 2 * wMin D P) / 3
/-- `count_d3 = 4*bad_fours - 2*C(37,3) - 2*xi`. -/
@[simp] def countD3 (D P : Int) : Int := 4 * badFours D P - 2 * totalTriples - 2 * xi D P
/-- `complete = (max 0 (count_d3 - 12*partial) + 19)/20` (ceil of the deficit). -/
@[simp] def completeCnt (D P : Int) : Int := (max 0 (countD3 D P - 12 * partialCnt D P) + 19) / 20
/-- `surplus = (energy_cap - 4*T - 2*(clean_base + (2*w_min+4)/5))/2`. -/
@[simp] def surplusMax (D P : Int) : Int :=
  (energyCap D - 4 * pairs D - 2 * (cleanBase D P + (2 * wMin D P + 4) / 5)) / 2
/-- integer square root (script's `isqrt`); argument is nonnegative on every row. -/
@[simp] def isqrt (n : Int) : Nat := Nat.sqrt (Int.toNat n)
/-- face multiplicity bound `m = (1 + isqrt(1 + 8*(xi/10)))/2`. -/
@[simp] def mult (D P : Int) : Nat := (1 + isqrt (1 + 8 * (xi D P / 10))) / 2
/-- `available` slots: D = 12464 caps multiplicity at 7 with a fixed charge,
else `m * surplus`. -/
@[simp] def available (D P : Int) : Int :=
  if D = 12464 then 4 * surplusMax D P + 7 * 8 else (mult D P : Int) * surplusMax D P

-- ============ D = 12464 (P = 154,155,156,157) ============

theorem val_12464_154 : completeCnt 12464 154 = 92 ∧ surplusMax 12464 154 = 94
    ∧ mult 12464 154 = 7 ∧ available 12464 154 = 432 := by simp; norm_num
theorem val_12464_155 : completeCnt 12464 155 = 129 ∧ surplusMax 12464 155 = 65
    ∧ mult 12464 155 = 6 ∧ available 12464 155 = 316 := by simp; norm_num
theorem val_12464_156 : completeCnt 12464 156 = 167 ∧ surplusMax 12464 156 = 35
    ∧ mult 12464 156 = 4 ∧ available 12464 156 = 196 := by simp; norm_num
theorem val_12464_157 : completeCnt 12464 157 = 203 ∧ surplusMax 12464 157 = 5
    ∧ mult 12464 157 = 2 ∧ available 12464 157 = 76 := by simp; norm_num

theorem side_12464_154 : xi 12464 154 ≤ 237 ∧ mult 12464 154 ≤ 7 := by simp; norm_num
theorem side_12464_155 : xi 12464 155 ≤ 237 ∧ mult 12464 155 ≤ 7 := by simp; norm_num
theorem side_12464_156 : xi 12464 156 ≤ 237 ∧ mult 12464 156 ≤ 7 := by simp; norm_num
theorem side_12464_157 : xi 12464 157 ≤ 237 ∧ mult 12464 157 ≤ 7 := by simp; norm_num

theorem excl_12464_154 : 5 * completeCnt 12464 154 > available 12464 154 := by simp
theorem excl_12464_155 : 5 * completeCnt 12464 155 > available 12464 155 := by simp
theorem excl_12464_156 : 5 * completeCnt 12464 156 > available 12464 156 := by simp
theorem excl_12464_157 : 5 * completeCnt 12464 157 > available 12464 157 := by simp

-- ============ D = 12466 (P = 154,155) ============

theorem val_12466_154 : completeCnt 12466 154 = 150 ∧ surplusMax 12466 154 = 49
    ∧ mult 12466 154 = 5 ∧ available 12466 154 = 245 := by simp; norm_num
theorem val_12466_155 : completeCnt 12466 155 = 186 ∧ surplusMax 12466 155 = 19
    ∧ mult 12466 155 = 3 ∧ available 12466 155 = 57 := by simp; norm_num

theorem excl_12466_154 : 5 * completeCnt 12466 154 > available 12466 154 := by simp; norm_num
theorem excl_12466_155 : 5 * completeCnt 12466 155 > available 12466 155 := by simp; norm_num

-- ============ D = 12468 (P = 154) ============

theorem val_12468_154 : completeCnt 12468 154 = 206 ∧ surplusMax 12468 154 = 3
    ∧ mult 12468 154 = 1 ∧ available 12468 154 = 3 := by simp

theorem excl_12468_154 : 5 * completeCnt 12468 154 > available 12468 154 := by simp

-- ============ P-range legitimacy (budget // 596 bounds the scan) ============

theorem budget_12464 : budget 12464 / 596 = 157 := by simp
theorem budget_12466 : budget 12466 / 596 = 155 := by simp
theorem budget_12468 : budget 12468 / 596 = 154 := by simp
theorem budget_cap_12464 : budget 12464 < 596 * 154 + 2980 := by simp
theorem budget_cap_12466 : budget 12466 < 596 * 154 + 2980 := by simp
theorem budget_cap_12468 : budget 12468 < 596 * 154 + 2980 := by simp

#print axioms E827BoundaryArith.excl_12464_154
#print axioms E827BoundaryArith.excl_12464_157
#print axioms E827BoundaryArith.excl_12466_155
#print axioms E827BoundaryArith.excl_12468_154
#print axioms E827BoundaryArith.val_12464_154
#print axioms E827BoundaryArith.side_12464_157
#print axioms E827BoundaryArith.budget_12468

end E827BoundaryArith
