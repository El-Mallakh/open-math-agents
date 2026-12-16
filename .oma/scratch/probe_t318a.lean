-- probe_t318a.lean (t318) - extended-screen headSet' probes for the TIGHTENED
-- T-bound (C=473 vs parent 493). Python precheck (t318_precheck.json + the
-- 256-combo scan): max 200*ratio over w=true combos = 472.1448 at
-- (7 in, 11 in, 13 in, 17 out, 19 in, 23 in, 29 out, 31 out) -> C1_ext = 473.
-- This probe: (1) the binding max-combo instance by decide +kernel;
-- (2) the cases-<;>-decide tactic shape on 2 Bools (4 leaves) - validates the
-- 128-leaf headBound' proof pattern before the full run.
-- Kit copies: wheel/screen/instances VERBATIM from wiring_t317.lean (t317b
-- section, credit @k-karthik-pai parent module).

import Mathlib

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

def headSet' (u v w x y z aa bb : Bool) : Finset ℕ :=
  (Finset.range 1024).filter fun q => wheel q ∧ screen 7 q u ∧ screen 11 q v ∧ screen 13 q w ∧
    screen 17 q x ∧ screen 19 q y ∧ screen 23 q z ∧ screen 29 q aa ∧ screen 31 q bb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem headBound'_probe :
    200 * (∏ q ∈ headSet' true true true false true true false false, q) ≤
    473 * (∏ q ∈ headSet' true true true false true true false false, (q-1)) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem headBound'_shape_probe (u v : Bool) :
    200 * (∏ q ∈ headSet' u v true false true true false false, q) ≤
    473 * (∏ q ∈ headSet' u v true false true true false false, (q-1)) := by
  cases u <;> cases v <;> decide +kernel

-- t318 probe axiom profiles (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms headBound'_probe
#print axioms headBound'_shape_probe
