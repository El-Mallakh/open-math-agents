import Mathlib

-- t379 probe: Band-C k=2 certificate pattern (oeis-a215486 H1 kit).
-- (1) generic death-pair kill lemma (mechanism behind 623/676 skeletons),
-- (2) concrete decide instantiations: death witness + cap-dead inequality at x=41.

theorem bandC_death_pair_kill (C D p xprod : ℕ) (hp : 2 ≤ p) (hC : p ∣ C) (hD : p ∣ 2 * D)
    (h : C * xprod = 2 * D * (xprod - 1) + 1) : False := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hD
  rw [ha, hb] at h
  have h1 : p * (a * xprod) = p * (b * (xprod - 1)) + 1 := by
    rw [← mul_assoc, ← mul_assoc]; exact h
  have h2 : b * (xprod - 1) < a * xprod := by
    by_contra hc
    push Not at hc
    have hle : p * (a * xprod) ≤ p * (b * (xprod - 1)) := by gcongr
    omega
  have h3 : p * (a * xprod - b * (xprod - 1)) = 1 := by
    rw [Nat.mul_sub]
    omega
  have h4 : p ∣ 1 := ⟨a * xprod - b * (xprod - 1), h3.symm⟩
  have h5 : p ≤ 1 := Nat.le_of_dvd (by decide) h4
  omega

-- omega=9, T=(5,7,11,13,17), m=4: C=85085, 2D=92160, death prime p=5
example : 92160 % 5 = 0 := by decide

example (xprod : ℕ) (h : 85085 * xprod = 92160 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85085 46080 5 xprod (by decide) (by decide) (by decide) h

-- cap-dead at level 1 (largest literal, omega=12 T=(5,7,13,23) m=8):
-- x=41 already fails (x/(x-1))*((x+2)/(x+1))^7 > G  <=>  41*43^7*10465 > 40*42^7*12672
example : ¬ (41 * 43^7 * 10465 > 40 * 42^7 * 12672) := by decide
