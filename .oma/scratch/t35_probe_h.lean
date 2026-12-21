-- t35_probe_h: bisect the hang. H1 = List.all over first 48 divisors,
-- H2 = over last 48. Whichever marker pair is missing localizes the staller.
import GapCheckBase
def pe399 : List (ℕ × ℕ) := [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]
#eval "H0 start"
#eval List.all (bandEnumPow pe399 |>.take 48) (fun d => !t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 d)
#eval "H1 done"
#eval List.all (bandEnumPow pe399 |>.drop 48) (fun d => !t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 d)
#eval "H2 done"
