-- t35_probe_f: per-divisor progress probe. Lazy-let + ap=0-everywhere says all
-- 96 cascades must be fast, yet S5 hung. Print each step to find the staller.
import GapCheckBase
def pe399 : List (ℕ × ℕ) := [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]
#eval do
  let ds := bandEnumPow pe399
  IO.println s!"start n={ds.length}"
  let mut i := 0
  let mut anyTrue := false
  for d in ds do
    IO.println s!"enter d#{i}"
    let r := t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 d
    IO.println s!"exit  d#{i} r={r}"
    if r then anyTrue := true
    i := i + 1
  IO.println s!"done anyTrue={anyTrue}"
