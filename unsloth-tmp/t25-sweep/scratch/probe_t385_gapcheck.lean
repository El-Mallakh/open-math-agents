import Mathlib

-- t385 probe: kernel gapCheckBool over bandEnumPow. Semantics mirror t385_gapcheck_precheck.py
-- exactly. Pre-check (14243/14243 nodes): prod pe-powers == N0, k > 0, ZERO AP survivors
-- => the `&&` chain short-circuits at the AP conjunct, so the decide (Nat.Prime x) branch
-- is NEVER forced by the kernel (primality of fac primes comes from the Pocklington cert
-- substrate, outside the decide). Max enumeration = 8192 elems (2^13), total 3.07M elems.
-- bandEnumPow copied verbatim from probe_t384_pow.lean (RC=0 there).

def bandEnumPowAux (acc : ℕ) (pe : List (ℕ × ℕ)) : List ℕ :=
  List.foldr (fun (z : ℕ × ℕ) (out : List ℕ) =>
    List.flatMap (fun a => out.map (z.1 ^ a * ·)) (List.range (z.2 + 1))) [acc] pe

def bandEnumPow (pe : List (ℕ × ℕ)) : List ℕ := bandEnumPowAux 1 pe

def t385_cascadeBool (_C D _P Q lo hi k d : ℕ) : Bool :=
  let D2 := 2 * D
  let ap := (d + D2 * Q) % k == 0
  let x := (d + D2 * Q) / k
  let rng := lo ≤ x && x ≤ hi
  let prm := decide (Nat.Prime x)
  let E := D2 * Q * (x - 1)
  let wgt := x * d < E - 1
  ap && rng && prm && wgt

def t385_gapCheckBool (C D P Q lo hi k N0 : ℕ) (pe : List (ℕ × ℕ)) : Bool :=
  ((pe.map (fun x => x.1 ^ x.2)).prod == N0) &&
  (List.all (bandEnumPow pe) (fun d => !t385_cascadeBool C D P Q lo hi k d))


-- worst node: 13_7_3380195|5|867098|1734192|2253073209469|2086795576320
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
theorem t385_gapcheck_worst :
    t385_gapCheckBool 3380195 1824768 2253073209469 2086795576320 867098 1734192 8783139521065 58000884697053714873751446600124120535 [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (193, 1), (593, 1), (1663, 1), (3001, 1), (268171, 1), (2614747, 1), (2696593, 1)] = true := by
  decide

-- small node: 13_7_3380195|5|515426|1030849|1323887371|1226184960
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
theorem t385_gapcheck_small :
    t385_gapCheckBool 3380195 1824768 1323887371 1226184960 515426 1030849 8682161215 20025641227211117218335864961985 [(5, 1), (7, 1), (13, 2), (461, 1), (61153, 1), (126461, 1), (949634268019243, 1)] = true := by
  decide
