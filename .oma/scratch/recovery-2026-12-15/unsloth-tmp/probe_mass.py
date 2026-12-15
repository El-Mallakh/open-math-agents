import subprocess, os
S = "/c/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
lean = r'''
import Mathlib

-- P1: nodup list sum = Finset sum over toFinset?
example (Y : List ℚ) (l : List ℕ) (h : l.Nodup) :
    (l.map (fun k => Y.getD k 0)).sum = ∑ x ∈ l.toFinset, Y.getD x 0 := by
  exact?

-- P2: range-getD sum = list sum?
example (Y : List ℚ) : ∑ k ∈ Finset.range Y.length, Y.getD k 0 = Y.sum := by
  exact?

-- P3/P4/P5: names
#check @Finset.sum_le_sum_of_subset_of_nonneg
#check @Finset.sum_range_succ'
#check @List.nodup_bind
'''
open(os.path.join(S,"probe_mass_t277.lean"),"w").write(lean)
r = subprocess.run(["lake","env","lean",os.path.join(S.replace("/c/","C:/"),"probe_mass_t277.lean")],cwd="C:/fc/formal-conjectures",capture_output=True,text=True,timeout=600)
print("RC",r.returncode)
print(r.stdout[-4000:])
print(r.stderr[-2000:])
