-- R: THE FIX CANDIDATE - explicit if-guard around the primality decide.
-- Guard `ap && rng` is a 2-conjunct chain (verified lazy: M/J). prm/wgt live
-- in the then-branch only. Must be: (1) instant false on d_hang, (2) fast
-- true on the full 96-divisor List.all, (3) semantically identical to the
-- original chain (ap&&rng false => false; else prm&&wgt).
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def cascGuard (_C D _P Q lo hi k d : ℕ) : Bool :=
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
def pe399 : List (ℕ × ℕ) := [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]
#eval cascGuard 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 750820573780568265609500461274485
#eval "R1 single-d done"
def gapCheckGuarded (C D P Q lo hi k N0 : ℕ) (pe : List (ℕ × ℕ)) : Bool :=
  ((pe.map (fun x => x.1 ^ x.2)).prod == N0) &&
  (List.all (bandEnumPow pe) (fun d => !cascGuard C D P Q lo hi k d))
#eval gapCheckGuarded 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 120708672826128179493773779658637678965 pe399
#eval "R2 full-entry done"
