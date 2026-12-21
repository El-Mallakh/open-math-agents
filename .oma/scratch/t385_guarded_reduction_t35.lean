-- t385_guarded_reduction_t35.lean (t35) -- GUARDED-CASCADE REDUCTION.
--
-- Why: t35 probes (a..r) established the VM strictness quirk -- a chain of
-- >=3 `&&` operands FORCES the 3rd+ conjunct at runtime even when an earlier
-- conjunct is false (probes N/N'''/O hang on decide (Nat.Prime 67-bit prime);
-- 2-operand chains are lazy: probes J/M). t385_cascadeBool's 4-operand chain
-- `ap && rng && prm && wgt` therefore forces `decide (Nat.Prime x)` for EVERY
-- enumerated divisor d in the VM -- entry 399's divisor
-- d=750820573780568265609500461274485 gives x=77779790927940557293 (67-bit
-- PRIME) and minFac runs to sqrt(x)~8.8e9 -> hang. The kernel's decide is
-- fully lazy (14,243 chunk certs all compiled), so the t21 short-circuit
-- design fact holds IN THE KERNEL ONLY and existing certs are unaffected.
--
-- The fix (probe R, verified: compile_t35_probe_r.log RC=0 instant,
-- false on the prime-x divisor, true on the full 96-divisor entry): wrap the
-- primality decide in an explicit `if ap && rng then ... else false` guard --
-- a 2-operand guard chain, verified lazy. Semantics are UNCHANGED: this file
-- proves the guarded form EQUALS the original t385_cascadeBool pointwise, so
-- every kernel certificate (t385_gc_<idx> by decide over the original def)
-- transfers verbatim, and the guarded def is the VM-probeable representative.
--
-- Originals in GapCheckBase are left untouched (built oleans stay valid).

import GapCheckBase

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

def t385_cascadeBool_guarded (_C D _P Q lo hi k d : ℕ) : Bool :=
  let D2 := 2 * D
  let ap := (d + D2 * Q) % k == 0
  let x := (d + D2 * Q) / k
  let rng := lo ≤ x && x ≤ hi
  if ap && rng then
    let prm := decide (Nat.Prime x)
    let E := D2 * Q * (x - 1)
    let wgt := x * d < E - 1
    prm && wgt
  else
    false

def t385_gapCheckBool_guarded (C D P Q lo hi k N0 : ℕ) (pe : List (ℕ × ℕ)) : Bool :=
  ((pe.map (fun x => x.1 ^ x.2)).prod == N0) &&
  (List.all (bandEnumPow pe) (fun d => !t385_cascadeBool_guarded C D P Q lo hi k d))

-- Bool-level reduction: exhaustive, kernel-cheap. LESSON (r1): `if` on a Bool
-- condition elaborates via the Bool->Prop coercion to `decide ((a && b) = true)`
-- and `rfl` gets STUCK on the Decidable instance (r1 log, all 16 cases). Fix:
-- cases on the two GUARD variables only + simp (normalizes `&&` literals and
-- the ite condition); c/e survive identically on both sides.
-- LESSON (r2): `=` binds TIGHTER than `&&` -- the unparenthesized RHS
-- `= a && b && c && e` parsed as `(= a) && b && c && e` (r2 type-mismatch log).
-- LESSON (r3): hand-nesting the RHS as `(a && (b && (c && e)))` forces
-- right-association and FAILS to unify with the goal's `ap && rng && prm && wgt`
-- chain (r3 type-mismatch log: the goal's chain nests differently). Fix: keep
-- the RHS a FLAT `&&` chain inside parens -- same notation + precedence as the
-- goal elaborates it identically, whatever the association.
theorem t35_bool_if_guard (a b c e : Bool) :
    (if a && b then c && e else false) = (a && b && c && e) := by
  cases a <;> cases b <;> simp

-- THE REDUCTION: guarded form = original form, pointwise, ALL inputs.
-- Lets zeta-reduce on both sides (identical binding structure); the goal is
-- then exactly t35_bool_if_guard at the expanded terms.
theorem t35_cascadeBool_guarded_eq (C D P Q lo hi k d : ℕ) :
    t385_cascadeBool_guarded C D P Q lo hi k d = t385_cascadeBool C D P Q lo hi k d := by
  simp only [t385_cascadeBool_guarded, t385_cascadeBool]
  exact t35_bool_if_guard _ _ _ _

-- Top-level transfer: the gapCheck payload is unchanged under the guard.
theorem t35_gapCheckBool_guarded_eq (C D P Q lo hi k N0 : ℕ) (pe : List (ℕ × ℕ)) :
    t385_gapCheckBool_guarded C D P Q lo hi k N0 pe = t385_gapCheckBool C D P Q lo hi k N0 pe := by
  simp only [t385_gapCheckBool_guarded, t385_gapCheckBool, t35_cascadeBool_guarded_eq]
