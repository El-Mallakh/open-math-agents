-- R9 omega-pattern probe (t86), core-only, no imports.
theorem probe1 (t : Nat) (h3 : t % 3 = 1) (h4 : t % 4 = 0) : t % 12 = 4 := by omega
theorem probe2 (t : Nat) (h3 : t % 3 = 1) (h4 : t % 4 = 0) : (t / 4) % 3 = 1 := by omega
theorem probe3 (s : Nat) (hs3 : s % 3 = 1) (hs2 : s % 2 = 1) : 6 ∣ 5 * s + 1 := by omega
theorem probe4 (a : Nat) (ha : a < 60) (h4 : a % 4 = 3)
    (h15 : a % 15 = 2 ∨ a % 15 = 8 ∨ a % 15 = 14) :
    a % 60 = 23 ∨ a % 60 = 47 ∨ a % 60 = 59 := by omega
theorem probe5 (a : Nat) (ha : a < 60) (h4 : a % 4 = 3)
    (h15 : a % 15 = 4 ∨ a % 15 = 7 ∨ a % 15 = 13) :
    a % 60 = 7 ∨ a % 60 = 19 ∨ a % 60 = 43 := by omega
theorem probe7 (T s : Nat) (ht4 : T % 4 = 0) (hs : s = T / 4) : T = 4 * s := by omega
theorem probe8 (T s : Nat) (hts : T = 4 * s) : 5 * T + 4 = 4 * (5 * s + 1) := by omega
theorem probe9 (w v : Nat) (h : 3 * w = 2 * v) : w % 2 = 0 := by omega
theorem probe10 (w v : Nat) (h : 3 * w = 4 * v) : w % 2 = 0 := by omega
