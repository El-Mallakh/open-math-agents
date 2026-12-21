-- t35_probe_a: T1 - whole-check fast when big-x divisors are excluded.
-- S5 (full List.all over all 96 divisors) hangs; if the hang is caused by the
-- big-x divisors' forced prime-decide (VM-strict let), then filtering them out
-- (x bitLength <= 21, 48 of 96) must make the identical List.all fast.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def pe399 : List (ℕ × ℕ) := [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]
def D2Q : ℕ := 2 * 65691648 * 83623680000
def k399 : ℕ := 9653157521035
#eval (bandEnumPow pe399).filter (fun d => (d + D2Q) / k399 < 2097152) |>.length
#eval List.all ((bandEnumPow pe399).filter (fun d => (d + D2Q) / k399 < 2097152))
    (fun d => !t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 k399 d)
#eval "T1 done"
