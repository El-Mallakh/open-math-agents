import bandCRecDiv_stage

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

/-
bandCRecDivG_stage_t36.lean (t36) - GUARDED-cascade replica of the t29 bigcert file.

Motivation (t35 findings): bandCRecDiv's clamped-leaf certificate conjunct is
`gapCheckDiv`, which internally calls the ORIGINAL t385_gapCheckBool whose
cascade has the VM strictness pathology (>=3-operand && chains force later
conjuncts; 11,720/14,243 table entries carry a hang-class x). The t35 reduction
proved guarded = original POINTWISE (all inputs), so a guarded replica of the
whole DFS evaluates identically in the kernel sense but is VM-probeable.

Contents:
  1. guarded cascade + gapCheck (copied from t385_guarded_reduction_t35, r4 RC=0),
  2. gapCheckDivG (table lookup + guarded payload) = gapCheckDiv, pointwise;
  3. bandCRecDivG = bandCRecDiv, pointwise (induction on the DFS depth arg),
  4. rootRun transfer + the two runDiv theorems via native_decide on the GUARDED
     replica (VM-instant per t35 cost model) + the elimDiv eliminations.

The staged bandCRecDiv/bandC_rootRunDiv/gapCheckDiv are NOT touched: built oleans
stay valid; this file is a pure consumer.
-/

-- ---------- 1. guarded cascade + payload (verbatim t35, r4-verified) ----------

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

-- ---------- 2. guarded gapCheckDiv + pointwise transfer ----------

private def facMatchG (e : BandCFacEntry) (C D P Q lo hi k : ℕ) : Bool :=
  decide (e.C = C) && decide (e.D = D) && decide (e.P = P) && decide (e.Q = Q) &&
  decide (e.lo = lo) && decide (e.hi = hi) && decide (e.k = k)

def gapCheckDivG (C D P Q lo hi : ℕ) : Bool :=
  match BandCFacTable.findSome? (fun e =>
      if facMatchG e C D P Q lo hi (2 * D * Q - C * P) then some e else none) with
  | some e => t385_gapCheckBool_guarded e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe
  | none => false

-- The finder differs only in facMatchG vs the (private) facMatch of
-- FacTableAllMini_stage -- syntactically identical bodies, so the two scrutinee
-- expressions are DEFINITIONALLY equal (defeq includes delta on private
-- constants; privacy is a name-resolution issue, not opacity).  So: prove the
-- payload-swap for an ABSTRACT scrutinee `b`, then `exact key _` -- the
-- unifier instantiates b := LHS scrutinee and checks the RHS match by defeq.
-- No occurrence of the private name is ever written.
theorem gapCheckDivG_eq (C D P Q lo hi : ℕ) :
    gapCheckDivG C D P Q lo hi = gapCheckDiv C D P Q lo hi := by
  have key : ∀ b : Option BandCFacEntry,
      (match b with
       | some e => t385_gapCheckBool_guarded e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe
       | none => false) =
      (match b with
       | some e => t385_gapCheckBool e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe
       | none => false) := by
    intro b; cases b with
    | none => rfl
    | some e => exact t35_gapCheckBool_guarded_eq e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe
  exact key _


-- ---------- 3. guarded DFS replica + pointwise transfer ----------
-- verbatim copy of bandCRecDiv (bandCRecDiv_stage.lean) with the TWO occurrences
-- of `gapCheckDiv` (both in the f == 0 clamped-leaf branch) replaced by
-- `gapCheckDivG`. Nothing else differs.

def bandCRecDivG (m C D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, _, _ => (true, 1)
  | f + 1, i, prev, P, Q =>
    let D2 := 2 * D
    let k := D2 * Q - C * P
    if k == 0 then (true, 1)
    else
      let lo := max 41 (max (prev + 2) (D2 * Q / k + 1))
      match bandCapAt m C D i with
      | none => (true, 1)
      | some cap =>
        let okp := bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q
        let X0 := f + 1 + 3 + (f + 2) * C * P / k
        if okp lo = false then (true, 1)
        else
          let bnd := bandBsearch okp lo X0 (X0 - lo)
          if f == 0 then
            let hiScan := min bnd (min cap 1000000)
            if lo > hiScan then
              (if 1000000 ≤ cap then
                 (if 1000000 < bnd then gapCheckDivG C D P Q lo bnd else true) else true, 1)
            else
              let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
              let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
              (results.all Prod.fst &&
                 (if 1000000 ≤ cap then
                   (if 1000000 < bnd then gapCheckDivG C D P Q lo bnd else true) else true),
                1 + results.foldr (fun r acc => r.2 + acc) 0)
          else
            let hiScan := if cap < 1000000 then min bnd cap else bnd
            if lo > hiScan then (true, 1)
            else
              let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
              let results := xs.map (fun x => bandCRecDivG m C D f (i + 1) x (P * x) (Q * (x - 1)))
              (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)

theorem bandCRecDivG_eq (m C D : ℕ) : ∀ f i prev P Q,
    bandCRecDivG m C D f i prev P Q = bandCRecDiv m C D f i prev P Q := by
  intro f
  induction f with
  | zero => intro i prev P Q; simp only [bandCRecDivG, bandCRecDiv]
  | succ f ih =>
    intro i prev P Q
    -- r2 lesson: after the rewrites the two sides printed IDENTICAL (r1 log:
    -- char-exact diff modulo surface parens) but simp's syntactic closer left
    -- the goal open; `rfl` (full defeq: delta+iota+zeta) closes what
    -- simp-only would not.
    simp only [bandCRecDivG, bandCRecDiv, ih, gapCheckDivG_eq]
    rfl

-- ---------- 4. rootRun transfer + the two big eliminations (guarded native_decide) ----------

def bandC_rootRunDivG (m C D : ℕ) : Bool × ℕ := bandCRecDivG m C D (m - 1) 0 39 1 1

theorem bandC_rootRunDivG_eq (m C D : ℕ) :
    bandC_rootRunDivG m C D = bandC_rootRunDiv m C D := by
  simp only [bandC_rootRunDivG, bandC_rootRunDiv, bandCRecDivG_eq]

-- r2 lesson: `rw [← bandC_rootRunDivG_eq]` in term position failed because the
-- expected type of bandCRecDiv_sound's last argument is presented to the
-- elaborator WHNF-UNFOLDED (`(bandCRecDiv m C D (m-1) 0 39 1 1).1 = true`), so
-- the folded `bandC_rootRunDiv` pattern has no occurrence.  Fix: state the
-- intermediate goal FOLDED by hand in a `have` (hand-written types stay folded),
-- rw there, and let defeq absorb the folding at the consumption site.
theorem bandC_elimDivG (m C D : ℕ) (hm : 2 ≤ m) (hG : m - 1 ≤ bandCG.length) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hrun : (bandC_rootRunDivG m C D).1 = true) : ¬ BandCSol m C D :=
  bandCRecDiv_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) (by
    have hEq : (bandC_rootRunDivG m C D).1 = (bandC_rootRunDiv m C D).1 :=
      congrArg Prod.fst (bandC_rootRunDivG_eq m C D)
    have hGoal : (bandC_rootRunDiv m C D).1 = true := by rw [← hEq]; exact hrun
    exact hGoal)

-- The guarded native_decide runs (VM-instant per the t35 cost model: the
-- guarded cascade short-circuits before the hang-class conjuncts).
theorem runDivG_s1 : (bandC_rootRunDivG 7 3380195 1824768).1 = true := by native_decide

theorem runDivG_s2 : (bandC_rootRunDivG 6 125067215 65691648).1 = true := by native_decide

-- The ORIGINAL rootRun statements, recovered by rewriting through the pointwise
-- transfer -- same folded-`have` discipline as above.
theorem runDiv_s1 : (bandC_rootRunDiv 7 3380195 1824768).1 = true := by
  have hEq : (bandC_rootRunDivG 7 3380195 1824768).1 = (bandC_rootRunDiv 7 3380195 1824768).1 :=
    congrArg Prod.fst (bandC_rootRunDivG_eq 7 3380195 1824768)
  rw [← hEq]
  exact runDivG_s1

theorem runDiv_s2 : (bandC_rootRunDiv 6 125067215 65691648).1 = true := by
  have hEq : (bandC_rootRunDivG 6 125067215 65691648).1 = (bandC_rootRunDiv 6 125067215 65691648).1 :=
    congrArg Prod.fst (bandC_rootRunDivG_eq 6 125067215 65691648)
  rw [← hEq]
  exact runDivG_s2

-- Drop-in replacements for the t29 file's eliminations (same statements, so the
-- gated certdiv pipeline can consume THIS olean instead of the t29 one).
theorem bandC_elimDiv (m C D : ℕ) (hm : 2 ≤ m) (hG : m - 1 ≤ bandCG.length) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hrun : (bandC_rootRunDiv m C D).1 = true) : ¬ BandCSol m C D :=
  bandCRecDiv_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) hrun

theorem elimDiv_s1 : ¬ BandCSol 7 3380195 1824768 :=
  bandC_elimDiv 7 3380195 1824768 (by decide) (by decide) (by decide) (by decide) runDiv_s1

theorem elimDiv_s2 : ¬ BandCSol 6 125067215 65691648 :=
  bandC_elimDiv 6 125067215 65691648 (by decide) (by decide) (by decide) (by decide) runDiv_s2
