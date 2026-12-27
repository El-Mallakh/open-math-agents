-- t88 R11 probe: the 9 CRT-fuse omega lemmas, core-only
theorem crtfuse_A_odd_r11 (t : Nat) (h9 : t % 9 = 4) (h2 : t % 2 = 1) :
    t % 18 = 13 := by omega
theorem crtfuse_A_m42_r11 (t : Nat) (h9 : t % 9 = 4) (h4 : t % 4 = 2) :
    t % 36 = 22 := by omega
theorem crtfuse_A_m40_r11 (t : Nat) (h9 : t % 9 = 4) (h4 : t % 4 = 0) :
    t % 36 = 4 := by omega
theorem crtfuse_A2_odd_r11 (t : Nat) (h9 : t % 9 = 7) (h2 : t % 2 = 1) :
    t % 18 = 7 := by omega
theorem crtfuse_A2_m42_r11 (t : Nat) (h9 : t % 9 = 7) (h4 : t % 4 = 2) :
    t % 36 = 34 := by omega
theorem crtfuse_A2_m40_r11 (t : Nat) (h9 : t % 9 = 7) (h4 : t % 4 = 0) :
    t % 36 = 16 := by omega
theorem crtfuse_B_odd_r11 (t : Nat) (h9 : t % 9 = 1) (h2 : t % 2 = 1) :
    t % 18 = 1 := by omega
theorem crtfuse_B_m42_r11 (t : Nat) (h9 : t % 9 = 1) (h4 : t % 4 = 2) :
    t % 36 = 10 := by omega
theorem crtfuse_B_m40_r11 (t : Nat) (h9 : t % 9 = 1) (h4 : t % 4 = 0) :
    t % 36 = 28 := by omega
-- wire-shape probe: the conjunctive premise derivation pattern
example (m t : Nat) (hc9a : m % 9 = 1 → t % 9 = 4) :
    m % 9 = 1 → (t % 2 = 1 → t % 18 = 13) ∧
      (t % 4 = 2 → t % 36 = 22) ∧
      (t % 4 = 0 → t % 36 = 4) :=
  fun h => ⟨fun h2 => crtfuse_A_odd_r11 t (hc9a h) h2,
    fun h4 => crtfuse_A_m42_r11 t (hc9a h) h4,
    fun h4 => crtfuse_A_m40_r11 t (hc9a h) h4⟩
