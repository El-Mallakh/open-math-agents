import Mathlib

lemma fix_A1 (t m : Nat) (heqm : 12 * t = 5 * m + 1) (hm9 : m % 9 = 1) : t % 3 = 2 := by omega
lemma fix_A2 (t m : Nat) (heqm : 12 * t = 5 * m + 1) (hm9 : m % 9 = 4) : t % 3 = 1 := by omega
lemma fix_B  (t m : Nat) (heqm : 12 * t = 5 * m + 1) (hm9 : m % 9 = 7) : t % 3 = 0 := by omega
lemma kill_shape (t m : Nat) (heqm : 12 * t = 5 * m + 1) (hm9 : m % 9 = 1)
    (h1 : t % 3 = 1) : False := by omega
#check @fix_A1
