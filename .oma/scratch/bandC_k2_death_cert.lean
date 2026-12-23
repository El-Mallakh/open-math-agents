import Mathlib

-- bandC_k2_death_cert.lean (t379, GENERATED from bandC_k2_cert.json by t379_lemgen.py)
-- Machine certificate: 623 death-pair + 5 cap-dead eliminations among the 676
-- Band-C k=2, m>=3 skeletons (omega 9..13) of the oeis-a215486 H1 kit.
-- The 48 "dfs" skeletons: certified by t379_certverify.py exact replay (caps + (C)
-- order-bound + linear leaf solve, 5349 nodes, 0 solutions); their Lean formalization
-- (window + linearity argument) is the NEXT step, not covered by this file.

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

-- omega=9 T=[5, 7, 11, 13, 17] m=4: p=5 in T, 5 | 2D=92160
example (xprod : ℕ) (h : 85085 * xprod = 2 * 46080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85085 46080 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 19] m=4: p=5 in T, 5 | 2D=103680
example (xprod : ℕ) (h : 95095 * xprod = 2 * 51840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 95095 51840 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 23] m=4: p=5 in T, 5 | 2D=126720
example (xprod : ℕ) (h : 115115 * xprod = 2 * 63360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 115115 63360 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 17, 19] m=3: p=5 in T, 5 | 2D=1658880
example (xprod : ℕ) (h : 1616615 * xprod = 2 * 829440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1616615 829440 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 17, 23] m=3: p=5 in T, 5 | 2D=2027520
example (xprod : ℕ) (h : 1956955 * xprod = 2 * 1013760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1956955 1013760 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 17, 29] m=3: p=5 in T, 5 | 2D=2580480
example (xprod : ℕ) (h : 2467465 * xprod = 2 * 1290240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2467465 1290240 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 17, 31] m=3: p=5 in T, 5 | 2D=2764800
example (xprod : ℕ) (h : 2637635 * xprod = 2 * 1382400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2637635 1382400 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 17, 37] m=3: p=5 in T, 5 | 2D=3317760
example (xprod : ℕ) (h : 3148145 * xprod = 2 * 1658880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3148145 1658880 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 19, 23] m=3: p=5 in T, 5 | 2D=2280960
example (xprod : ℕ) (h : 2187185 * xprod = 2 * 1140480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2187185 1140480 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 19, 29] m=3: p=5 in T, 5 | 2D=2903040
example (xprod : ℕ) (h : 2757755 * xprod = 2 * 1451520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2757755 1451520 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 19, 31] m=3: p=5 in T, 5 | 2D=3110400
example (xprod : ℕ) (h : 2947945 * xprod = 2 * 1555200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2947945 1555200 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 19, 37] m=3: p=5 in T, 5 | 2D=3732480
example (xprod : ℕ) (h : 3518515 * xprod = 2 * 1866240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3518515 1866240 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 23, 29] m=3: p=5 in T, 5 | 2D=3548160
example (xprod : ℕ) (h : 3338335 * xprod = 2 * 1774080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3338335 1774080 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 23, 31] m=3: p=5 in T, 5 | 2D=3801600
example (xprod : ℕ) (h : 3568565 * xprod = 2 * 1900800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3568565 1900800 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 23, 37] m=3: p=5 in T, 5 | 2D=4561920
example (xprod : ℕ) (h : 4259255 * xprod = 2 * 2280960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4259255 2280960 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 13, 29, 31] m=3: p=5 in T, 5 | 2D=4838400
example (xprod : ℕ) (h : 4499495 * xprod = 2 * 2419200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4499495 2419200 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 17, 19, 23] m=3: p=5 in T, 5 | 2D=3041280
example (xprod : ℕ) (h : 2860165 * xprod = 2 * 1520640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2860165 1520640 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 17, 19, 29] m=3: p=5 in T, 5 | 2D=3870720
example (xprod : ℕ) (h : 3606295 * xprod = 2 * 1935360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3606295 1935360 5 xprod (by decide) (by decide) (by decide) h

-- omega=9 T=[5, 7, 11, 17, 19, 31] m=3: p=5 in T, 5 | 2D=4147200
example (xprod : ℕ) (h : 3855005 * xprod = 2 * 2073600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3855005 2073600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13] m=6: p=5 in T, 5 | 2D=5760
example (xprod : ℕ) (h : 5005 * xprod = 2 * 2880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5005 2880 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17] m=5: p=5 in T, 5 | 2D=92160
example (xprod : ℕ) (h : 85085 * xprod = 2 * 46080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85085 46080 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19] m=5: p=5 in T, 5 | 2D=103680
example (xprod : ℕ) (h : 95095 * xprod = 2 * 51840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 95095 51840 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23] m=5: p=5 in T, 5 | 2D=126720
example (xprod : ℕ) (h : 115115 * xprod = 2 * 63360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 115115 63360 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 29] m=5: p=5 in T, 5 | 2D=161280
example (xprod : ℕ) (h : 145145 * xprod = 2 * 80640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 145145 80640 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 31] m=5: p=5 in T, 5 | 2D=172800
example (xprod : ℕ) (h : 155155 * xprod = 2 * 86400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 155155 86400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 37] m=5: p=5 in T, 5 | 2D=207360
example (xprod : ℕ) (h : 185185 * xprod = 2 * 103680 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 185185 103680 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19] m=5: p=5 in T, 5 | 2D=138240
example (xprod : ℕ) (h : 124355 * xprod = 2 * 69120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 124355 69120 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23] m=5: p=5 in T, 5 | 2D=168960
example (xprod : ℕ) (h : 150535 * xprod = 2 * 84480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 150535 84480 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23] m=5: p=5 in T, 5 | 2D=190080
example (xprod : ℕ) (h : 168245 * xprod = 2 * 95040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168245 95040 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 19] m=4: p=5 in T, 5 | 2D=1658880
example (xprod : ℕ) (h : 1616615 * xprod = 2 * 829440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1616615 829440 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 23] m=4: p=5 in T, 5 | 2D=2027520
example (xprod : ℕ) (h : 1956955 * xprod = 2 * 1013760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1956955 1013760 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 29] m=4: p=5 in T, 5 | 2D=2580480
example (xprod : ℕ) (h : 2467465 * xprod = 2 * 1290240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2467465 1290240 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 31] m=4: p=5 in T, 5 | 2D=2764800
example (xprod : ℕ) (h : 2637635 * xprod = 2 * 1382400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2637635 1382400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 37] m=4: p=5 in T, 5 | 2D=3317760
example (xprod : ℕ) (h : 3148145 * xprod = 2 * 1658880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3148145 1658880 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 23] m=4: p=5 in T, 5 | 2D=2280960
example (xprod : ℕ) (h : 2187185 * xprod = 2 * 1140480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2187185 1140480 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 29] m=4: p=5 in T, 5 | 2D=2903040
example (xprod : ℕ) (h : 2757755 * xprod = 2 * 1451520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2757755 1451520 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 31] m=4: p=5 in T, 5 | 2D=3110400
example (xprod : ℕ) (h : 2947945 * xprod = 2 * 1555200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2947945 1555200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 37] m=4: p=5 in T, 5 | 2D=3732480
example (xprod : ℕ) (h : 3518515 * xprod = 2 * 1866240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3518515 1866240 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23, 29] m=4: p=5 in T, 5 | 2D=3548160
example (xprod : ℕ) (h : 3338335 * xprod = 2 * 1774080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3338335 1774080 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23, 31] m=4: p=5 in T, 5 | 2D=3801600
example (xprod : ℕ) (h : 3568565 * xprod = 2 * 1900800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3568565 1900800 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23, 37] m=4: p=5 in T, 5 | 2D=4561920
example (xprod : ℕ) (h : 4259255 * xprod = 2 * 2280960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4259255 2280960 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 29, 31] m=4: p=5 in T, 5 | 2D=4838400
example (xprod : ℕ) (h : 4499495 * xprod = 2 * 2419200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4499495 2419200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 29, 37] m=4: p=5 in T, 5 | 2D=5806080
example (xprod : ℕ) (h : 5370365 * xprod = 2 * 2903040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5370365 2903040 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 31, 37] m=4: p=5 in T, 5 | 2D=6220800
example (xprod : ℕ) (h : 5740735 * xprod = 2 * 3110400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5740735 3110400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 23] m=4: p=5 in T, 5 | 2D=3041280
example (xprod : ℕ) (h : 2860165 * xprod = 2 * 1520640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2860165 1520640 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 29] m=4: p=5 in T, 5 | 2D=3870720
example (xprod : ℕ) (h : 3606295 * xprod = 2 * 1935360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3606295 1935360 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 31] m=4: p=5 in T, 5 | 2D=4147200
example (xprod : ℕ) (h : 3855005 * xprod = 2 * 2073600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3855005 2073600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 37] m=4: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4601135 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4601135 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23, 29] m=4: p=5 in T, 5 | 2D=4730880
example (xprod : ℕ) (h : 4365515 * xprod = 2 * 2365440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4365515 2365440 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23, 31] m=4: p=5 in T, 5 | 2D=5068800
example (xprod : ℕ) (h : 4666585 * xprod = 2 * 2534400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4666585 2534400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23, 37] m=4: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5569795 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5569795 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 29, 31] m=4: p=5 in T, 5 | 2D=6451200
example (xprod : ℕ) (h : 5883955 * xprod = 2 * 3225600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5883955 3225600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 29, 37] m=4: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 7022785 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7022785 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23, 29] m=4: p=5 in T, 5 | 2D=5322240
example (xprod : ℕ) (h : 4879105 * xprod = 2 * 2661120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4879105 2661120 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23, 31] m=4: p=5 in T, 5 | 2D=5702400
example (xprod : ℕ) (h : 5215595 * xprod = 2 * 2851200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5215595 2851200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23, 37] m=4: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6225065 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6225065 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 29, 31] m=4: p=5 in T, 5 | 2D=7257600
example (xprod : ℕ) (h : 6576185 * xprod = 2 * 3628800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6576185 3628800 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 29] m=4: p=7 in T, 7 | 2D=4644864
example (xprod : ℕ) (h : 4261985 * xprod = 2 * 2322432 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4261985 2322432 7 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 31] m=4: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4555915 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4555915 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 23, 29] m=4: p=7 in T, 7 | 2D=5677056
example (xprod : ℕ) (h : 5159245 * xprod = 2 * 2838528 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5159245 2838528 7 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 23, 31] m=4: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5515055 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5515055 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 23, 29] m=3: p=5 in T, 5 | 2D=56770560
example (xprod : ℕ) (h : 56751695 * xprod = 2 * 28385280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 56751695 28385280 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 23, 31] m=3: p=5 in T, 5 | 2D=60825600
example (xprod : ℕ) (h : 60665605 * xprod = 2 * 30412800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 60665605 30412800 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 23, 37] m=3: p=5 in T, 5 | 2D=72990720
example (xprod : ℕ) (h : 72407335 * xprod = 2 * 36495360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 72407335 36495360 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 29, 31] m=3: p=5 in T, 5 | 2D=77414400
example (xprod : ℕ) (h : 76491415 * xprod = 2 * 38707200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 76491415 38707200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 29, 37] m=3: p=5 in T, 5 | 2D=92897280
example (xprod : ℕ) (h : 91296205 * xprod = 2 * 46448640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 91296205 46448640 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 17, 31, 37] m=3: p=5 in T, 5 | 2D=99532800
example (xprod : ℕ) (h : 97592495 * xprod = 2 * 49766400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 97592495 49766400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 23, 29] m=3: p=5 in T, 5 | 2D=63866880
example (xprod : ℕ) (h : 63428365 * xprod = 2 * 31933440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 63428365 31933440 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 23, 31] m=3: p=5 in T, 5 | 2D=68428800
example (xprod : ℕ) (h : 67802735 * xprod = 2 * 34214400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 67802735 34214400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 23, 37] m=3: p=5 in T, 5 | 2D=82114560
example (xprod : ℕ) (h : 80925845 * xprod = 2 * 41057280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 80925845 41057280 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 29, 31] m=3: p=5 in T, 5 | 2D=87091200
example (xprod : ℕ) (h : 85490405 * xprod = 2 * 43545600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85490405 43545600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 29, 37] m=3: p=5 in T, 5 | 2D=104509440
example (xprod : ℕ) (h : 102036935 * xprod = 2 * 52254720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 102036935 52254720 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 19, 31, 37] m=3: p=5 in T, 5 | 2D=111974400
example (xprod : ℕ) (h : 109073965 * xprod = 2 * 55987200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 109073965 55987200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23, 29, 31] m=3: p=5 in T, 5 | 2D=106444800
example (xprod : ℕ) (h : 103488385 * xprod = 2 * 53222400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 103488385 53222400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23, 29, 37] m=3: p=5 in T, 5 | 2D=127733760
example (xprod : ℕ) (h : 123518395 * xprod = 2 * 63866880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 123518395 63866880 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 23, 31, 37] m=3: p=5 in T, 5 | 2D=136857600
example (xprod : ℕ) (h : 132036905 * xprod = 2 * 68428800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132036905 68428800 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 13, 29, 31, 37] m=3: p=5 in T, 5 | 2D=174182400
example (xprod : ℕ) (h : 166481315 * xprod = 2 * 87091200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 166481315 87091200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 23, 29] m=3: p=5 in T, 5 | 2D=85155840
example (xprod : ℕ) (h : 82944785 * xprod = 2 * 42577920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 82944785 42577920 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 23, 31] m=3: p=5 in T, 5 | 2D=91238400
example (xprod : ℕ) (h : 88665115 * xprod = 2 * 45619200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 88665115 45619200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 23, 37] m=3: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 105826105 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 105826105 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 29, 31] m=3: p=5 in T, 5 | 2D=116121600
example (xprod : ℕ) (h : 111795145 * xprod = 2 * 58060800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 111795145 58060800 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 29, 37] m=3: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 133432915 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 133432915 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 19, 31, 37] m=3: p=5 in T, 5 | 2D=149299200
example (xprod : ℕ) (h : 142635185 * xprod = 2 * 74649600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 142635185 74649600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23, 29, 31] m=3: p=5 in T, 5 | 2D=141926400
example (xprod : ℕ) (h : 135330965 * xprod = 2 * 70963200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 135330965 70963200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23, 29, 37] m=3: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 161524055 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 161524055 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 23, 31, 37] m=3: p=5 in T, 5 | 2D=182476800
example (xprod : ℕ) (h : 172663645 * xprod = 2 * 91238400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 172663645 91238400 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 17, 29, 31, 37] m=3: p=5 in T, 5 | 2D=232243200
example (xprod : ℕ) (h : 217706335 * xprod = 2 * 116121600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 217706335 116121600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23, 29, 31] m=3: p=5 in T, 5 | 2D=159667200
example (xprod : ℕ) (h : 151252255 * xprod = 2 * 79833600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 151252255 79833600 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23, 29, 37] m=3: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 180526885 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 180526885 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 23, 31, 37] m=3: p=5 in T, 5 | 2D=205286400
example (xprod : ℕ) (h : 192977015 * xprod = 2 * 102643200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 192977015 102643200 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 11, 19, 29, 31, 37] m=3: p=5 in T, 5 | 2D=261273600
example (xprod : ℕ) (h : 243318845 * xprod = 2 * 130636800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 243318845 130636800 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 23, 29] m=3: p=7 in T, 7 | 2D=102187008
example (xprod : ℕ) (h : 98025655 * xprod = 2 * 51093504 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 98025655 51093504 7 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 23, 31] m=3: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 104786045 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 104786045 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 29, 31] m=3: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 132121535 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132121535 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 29, 37] m=3: p=7 in T, 7 | 2D=167215104
example (xprod : ℕ) (h : 157693445 * xprod = 2 * 83607552 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 157693445 83607552 7 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 19, 31, 37] m=3: p=5 in T, 5 | 2D=179159040
example (xprod : ℕ) (h : 168568855 * xprod = 2 * 89579520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168568855 89579520 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 23, 29, 31] m=3: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 159936595 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 159936595 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 23, 29, 37] m=3: p=7 in T, 7 | 2D=204374016
example (xprod : ℕ) (h : 190892065 * xprod = 2 * 102187008 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 190892065 102187008 7 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 17, 23, 31, 37] m=3: p=5 in T, 5 | 2D=218972160
example (xprod : ℕ) (h : 204057035 * xprod = 2 * 109486080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 204057035 109486080 5 xprod (by decide) (by decide) (by decide) h

-- omega=10 T=[5, 7, 13, 19, 23, 29, 31] m=3: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 178752665 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 178752665 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13] m=7: p=5 in T, 5 | 2D=5760
example (xprod : ℕ) (h : 5005 * xprod = 2 * 2880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5005 2880 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17] m=7: p=5 in T, 5 | 2D=7680
example (xprod : ℕ) (h : 6545 * xprod = 2 * 3840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6545 3840 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19] m=7: p=5 in T, 5 | 2D=8640
example (xprod : ℕ) (h : 7315 * xprod = 2 * 4320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7315 4320 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17] m=6: p=5 in T, 5 | 2D=92160
example (xprod : ℕ) (h : 85085 * xprod = 2 * 46080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85085 46080 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19] m=6: p=5 in T, 5 | 2D=103680
example (xprod : ℕ) (h : 95095 * xprod = 2 * 51840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 95095 51840 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23] m=6: p=5 in T, 5 | 2D=126720
example (xprod : ℕ) (h : 115115 * xprod = 2 * 63360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 115115 63360 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 29] m=6: p=5 in T, 5 | 2D=161280
example (xprod : ℕ) (h : 145145 * xprod = 2 * 80640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 145145 80640 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 31] m=6: p=5 in T, 5 | 2D=172800
example (xprod : ℕ) (h : 155155 * xprod = 2 * 86400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 155155 86400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 37] m=6: p=5 in T, 5 | 2D=207360
example (xprod : ℕ) (h : 185185 * xprod = 2 * 103680 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 185185 103680 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19] m=6: p=5 in T, 5 | 2D=138240
example (xprod : ℕ) (h : 124355 * xprod = 2 * 69120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 124355 69120 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23] m=6: p=5 in T, 5 | 2D=168960
example (xprod : ℕ) (h : 150535 * xprod = 2 * 84480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 150535 84480 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 29] m=6: p=5 in T, 5 | 2D=215040
example (xprod : ℕ) (h : 189805 * xprod = 2 * 107520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 189805 107520 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 31] m=6: p=5 in T, 5 | 2D=230400
example (xprod : ℕ) (h : 202895 * xprod = 2 * 115200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 202895 115200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 37] m=6: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 242165 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 242165 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23] m=6: p=5 in T, 5 | 2D=190080
example (xprod : ℕ) (h : 168245 * xprod = 2 * 95040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168245 95040 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 29] m=6: p=5 in T, 5 | 2D=241920
example (xprod : ℕ) (h : 212135 * xprod = 2 * 120960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 212135 120960 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 31] m=6: p=5 in T, 5 | 2D=259200
example (xprod : ℕ) (h : 226765 * xprod = 2 * 129600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 226765 129600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 37] m=6: p=5 in T, 5 | 2D=311040
example (xprod : ℕ) (h : 270655 * xprod = 2 * 155520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 270655 155520 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 23, 29] m=6: p=5 in T, 5 | 2D=295680
example (xprod : ℕ) (h : 256795 * xprod = 2 * 147840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 256795 147840 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 23, 31] m=6: p=5 in T, 5 | 2D=316800
example (xprod : ℕ) (h : 274505 * xprod = 2 * 158400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 274505 158400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 29] m=6: p=7 in T, 7 | 2D=258048
example (xprod : ℕ) (h : 224315 * xprod = 2 * 129024 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 224315 129024 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 31] m=6: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 239785 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 239785 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 29] m=6: p=7 in T, 7 | 2D=290304
example (xprod : ℕ) (h : 250705 * xprod = 2 * 145152 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 250705 145152 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 19] m=5: p=5 in T, 5 | 2D=1658880
example (xprod : ℕ) (h : 1616615 * xprod = 2 * 829440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1616615 829440 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 23] m=5: p=5 in T, 5 | 2D=2027520
example (xprod : ℕ) (h : 1956955 * xprod = 2 * 1013760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1956955 1013760 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 29] m=5: p=5 in T, 5 | 2D=2580480
example (xprod : ℕ) (h : 2467465 * xprod = 2 * 1290240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2467465 1290240 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 31] m=5: p=5 in T, 5 | 2D=2764800
example (xprod : ℕ) (h : 2637635 * xprod = 2 * 1382400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2637635 1382400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 37] m=5: p=5 in T, 5 | 2D=3317760
example (xprod : ℕ) (h : 3148145 * xprod = 2 * 1658880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3148145 1658880 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 23] m=5: p=5 in T, 5 | 2D=2280960
example (xprod : ℕ) (h : 2187185 * xprod = 2 * 1140480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2187185 1140480 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 29] m=5: p=5 in T, 5 | 2D=2903040
example (xprod : ℕ) (h : 2757755 * xprod = 2 * 1451520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2757755 1451520 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 31] m=5: p=5 in T, 5 | 2D=3110400
example (xprod : ℕ) (h : 2947945 * xprod = 2 * 1555200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2947945 1555200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 37] m=5: p=5 in T, 5 | 2D=3732480
example (xprod : ℕ) (h : 3518515 * xprod = 2 * 1866240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3518515 1866240 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 29] m=5: p=5 in T, 5 | 2D=3548160
example (xprod : ℕ) (h : 3338335 * xprod = 2 * 1774080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3338335 1774080 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 31] m=5: p=5 in T, 5 | 2D=3801600
example (xprod : ℕ) (h : 3568565 * xprod = 2 * 1900800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3568565 1900800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 37] m=5: p=5 in T, 5 | 2D=4561920
example (xprod : ℕ) (h : 4259255 * xprod = 2 * 2280960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4259255 2280960 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 29, 31] m=5: p=5 in T, 5 | 2D=4838400
example (xprod : ℕ) (h : 4499495 * xprod = 2 * 2419200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4499495 2419200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 29, 37] m=5: p=5 in T, 5 | 2D=5806080
example (xprod : ℕ) (h : 5370365 * xprod = 2 * 2903040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5370365 2903040 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 31, 37] m=5: p=5 in T, 5 | 2D=6220800
example (xprod : ℕ) (h : 5740735 * xprod = 2 * 3110400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5740735 3110400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 23] m=5: p=5 in T, 5 | 2D=3041280
example (xprod : ℕ) (h : 2860165 * xprod = 2 * 1520640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2860165 1520640 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 29] m=5: p=5 in T, 5 | 2D=3870720
example (xprod : ℕ) (h : 3606295 * xprod = 2 * 1935360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3606295 1935360 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 31] m=5: p=5 in T, 5 | 2D=4147200
example (xprod : ℕ) (h : 3855005 * xprod = 2 * 2073600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3855005 2073600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 37] m=5: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4601135 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4601135 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 29] m=5: p=5 in T, 5 | 2D=4730880
example (xprod : ℕ) (h : 4365515 * xprod = 2 * 2365440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4365515 2365440 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 31] m=5: p=5 in T, 5 | 2D=5068800
example (xprod : ℕ) (h : 4666585 * xprod = 2 * 2534400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4666585 2534400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 37] m=5: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5569795 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5569795 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 29, 31] m=5: p=5 in T, 5 | 2D=6451200
example (xprod : ℕ) (h : 5883955 * xprod = 2 * 3225600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5883955 3225600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 29, 37] m=5: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 7022785 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7022785 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 31, 37] m=5: p=5 in T, 5 | 2D=8294400
example (xprod : ℕ) (h : 7507115 * xprod = 2 * 4147200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7507115 4147200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 29] m=5: p=5 in T, 5 | 2D=5322240
example (xprod : ℕ) (h : 4879105 * xprod = 2 * 2661120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4879105 2661120 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 31] m=5: p=5 in T, 5 | 2D=5702400
example (xprod : ℕ) (h : 5215595 * xprod = 2 * 2851200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5215595 2851200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 37] m=5: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6225065 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6225065 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 29, 31] m=5: p=5 in T, 5 | 2D=7257600
example (xprod : ℕ) (h : 6576185 * xprod = 2 * 3628800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6576185 3628800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 29, 37] m=5: p=5 in T, 5 | 2D=8709120
example (xprod : ℕ) (h : 7848995 * xprod = 2 * 4354560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7848995 4354560 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 31, 37] m=5: p=5 in T, 5 | 2D=9331200
example (xprod : ℕ) (h : 8390305 * xprod = 2 * 4665600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8390305 4665600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 23, 29, 31] m=5: p=5 in T, 5 | 2D=8870400
example (xprod : ℕ) (h : 7960645 * xprod = 2 * 4435200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7960645 4435200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 23, 29, 37] m=5: p=5 in T, 5 | 2D=10644480
example (xprod : ℕ) (h : 9501415 * xprod = 2 * 5322240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9501415 5322240 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 23, 31, 37] m=5: p=5 in T, 5 | 2D=11404800
example (xprod : ℕ) (h : 10156685 * xprod = 2 * 5702400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10156685 5702400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 29] m=5: p=7 in T, 7 | 2D=4644864
example (xprod : ℕ) (h : 4261985 * xprod = 2 * 2322432 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4261985 2322432 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 31] m=5: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4555915 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4555915 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 23, 29] m=5: p=7 in T, 7 | 2D=5677056
example (xprod : ℕ) (h : 5159245 * xprod = 2 * 2838528 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5159245 2838528 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 23, 31] m=5: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5515055 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5515055 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 29, 31] m=5: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 6953765 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6953765 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 29, 37] m=5: p=7 in T, 7 | 2D=9289728
example (xprod : ℕ) (h : 8299655 * xprod = 2 * 4644864 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8299655 4644864 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 31, 37] m=5: p=5 in T, 5 | 2D=9953280
example (xprod : ℕ) (h : 8872045 * xprod = 2 * 4976640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8872045 4976640 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 23, 29] m=5: p=7 in T, 7 | 2D=6386688
example (xprod : ℕ) (h : 5766215 * xprod = 2 * 3193344 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5766215 3193344 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 23, 31] m=5: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6163885 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6163885 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 29, 31] m=5: p=5 in T, 5 | 2D=8709120
example (xprod : ℕ) (h : 7771855 * xprod = 2 * 4354560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7771855 4354560 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 29, 37] m=5: p=7 in T, 7 | 2D=10450944
example (xprod : ℕ) (h : 9276085 * xprod = 2 * 5225472 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9276085 5225472 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 31, 37] m=5: p=5 in T, 5 | 2D=11197440
example (xprod : ℕ) (h : 9915815 * xprod = 2 * 5598720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9915815 5598720 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 17, 19, 23, 29] m=5: p=7 in T, 7 | 2D=8515584
example (xprod : ℕ) (h : 7540435 * xprod = 2 * 4257792 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7540435 4257792 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 23, 29] m=4: p=5 in T, 5 | 2D=56770560
example (xprod : ℕ) (h : 56751695 * xprod = 2 * 28385280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 56751695 28385280 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 23, 31] m=4: p=5 in T, 5 | 2D=60825600
example (xprod : ℕ) (h : 60665605 * xprod = 2 * 30412800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 60665605 30412800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 23, 37] m=4: p=5 in T, 5 | 2D=72990720
example (xprod : ℕ) (h : 72407335 * xprod = 2 * 36495360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 72407335 36495360 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 29, 31] m=4: p=5 in T, 5 | 2D=77414400
example (xprod : ℕ) (h : 76491415 * xprod = 2 * 38707200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 76491415 38707200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 29, 37] m=4: p=5 in T, 5 | 2D=92897280
example (xprod : ℕ) (h : 91296205 * xprod = 2 * 46448640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 91296205 46448640 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 17, 31, 37] m=4: p=5 in T, 5 | 2D=99532800
example (xprod : ℕ) (h : 97592495 * xprod = 2 * 49766400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 97592495 49766400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 23, 29] m=4: p=5 in T, 5 | 2D=63866880
example (xprod : ℕ) (h : 63428365 * xprod = 2 * 31933440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 63428365 31933440 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 23, 31] m=4: p=5 in T, 5 | 2D=68428800
example (xprod : ℕ) (h : 67802735 * xprod = 2 * 34214400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 67802735 34214400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 23, 37] m=4: p=5 in T, 5 | 2D=82114560
example (xprod : ℕ) (h : 80925845 * xprod = 2 * 41057280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 80925845 41057280 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 29, 31] m=4: p=5 in T, 5 | 2D=87091200
example (xprod : ℕ) (h : 85490405 * xprod = 2 * 43545600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85490405 43545600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 29, 37] m=4: p=5 in T, 5 | 2D=104509440
example (xprod : ℕ) (h : 102036935 * xprod = 2 * 52254720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 102036935 52254720 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 19, 31, 37] m=4: p=5 in T, 5 | 2D=111974400
example (xprod : ℕ) (h : 109073965 * xprod = 2 * 55987200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 109073965 55987200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 29, 31] m=4: p=5 in T, 5 | 2D=106444800
example (xprod : ℕ) (h : 103488385 * xprod = 2 * 53222400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 103488385 53222400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 29, 37] m=4: p=5 in T, 5 | 2D=127733760
example (xprod : ℕ) (h : 123518395 * xprod = 2 * 63866880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 123518395 63866880 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 31, 37] m=4: p=5 in T, 5 | 2D=136857600
example (xprod : ℕ) (h : 132036905 * xprod = 2 * 68428800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132036905 68428800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 29, 31, 37] m=4: p=5 in T, 5 | 2D=174182400
example (xprod : ℕ) (h : 166481315 * xprod = 2 * 87091200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 166481315 87091200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 23, 29] m=4: p=5 in T, 5 | 2D=85155840
example (xprod : ℕ) (h : 82944785 * xprod = 2 * 42577920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 82944785 42577920 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 23, 31] m=4: p=5 in T, 5 | 2D=91238400
example (xprod : ℕ) (h : 88665115 * xprod = 2 * 45619200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 88665115 45619200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 23, 37] m=4: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 105826105 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 105826105 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 29, 31] m=4: p=5 in T, 5 | 2D=116121600
example (xprod : ℕ) (h : 111795145 * xprod = 2 * 58060800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 111795145 58060800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 29, 37] m=4: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 133432915 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 133432915 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 31, 37] m=4: p=5 in T, 5 | 2D=149299200
example (xprod : ℕ) (h : 142635185 * xprod = 2 * 74649600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 142635185 74649600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 29, 31] m=4: p=5 in T, 5 | 2D=141926400
example (xprod : ℕ) (h : 135330965 * xprod = 2 * 70963200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 135330965 70963200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 29, 37] m=4: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 161524055 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 161524055 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 31, 37] m=4: p=5 in T, 5 | 2D=182476800
example (xprod : ℕ) (h : 172663645 * xprod = 2 * 91238400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 172663645 91238400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 29, 31, 37] m=4: p=5 in T, 5 | 2D=232243200
example (xprod : ℕ) (h : 217706335 * xprod = 2 * 116121600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 217706335 116121600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 29, 31] m=4: p=5 in T, 5 | 2D=159667200
example (xprod : ℕ) (h : 151252255 * xprod = 2 * 79833600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 151252255 79833600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 29, 37] m=4: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 180526885 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 180526885 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 31, 37] m=4: p=5 in T, 5 | 2D=205286400
example (xprod : ℕ) (h : 192977015 * xprod = 2 * 102643200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 192977015 102643200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 29, 31, 37] m=4: p=5 in T, 5 | 2D=261273600
example (xprod : ℕ) (h : 243318845 * xprod = 2 * 130636800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 243318845 130636800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=319334400
example (xprod : ℕ) (h : 294543865 * xprod = 2 * 159667200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 294543865 159667200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 23, 29] m=4: p=7 in T, 7 | 2D=102187008
example (xprod : ℕ) (h : 98025655 * xprod = 2 * 51093504 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 98025655 51093504 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 23, 31] m=4: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 104786045 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 104786045 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 29, 31] m=4: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 132121535 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132121535 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 29, 37] m=4: p=7 in T, 7 | 2D=167215104
example (xprod : ℕ) (h : 157693445 * xprod = 2 * 83607552 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 157693445 83607552 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 31, 37] m=4: p=5 in T, 5 | 2D=179159040
example (xprod : ℕ) (h : 168568855 * xprod = 2 * 89579520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168568855 89579520 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 23, 29, 31] m=4: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 159936595 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 159936595 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 23, 29, 37] m=4: p=7 in T, 7 | 2D=204374016
example (xprod : ℕ) (h : 190892065 * xprod = 2 * 102187008 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 190892065 102187008 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 23, 31, 37] m=4: p=5 in T, 5 | 2D=218972160
example (xprod : ℕ) (h : 204057035 * xprod = 2 * 109486080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 204057035 109486080 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 29, 31, 37] m=4: p=5 in T, 5 | 2D=278691840
example (xprod : ℕ) (h : 257289305 * xprod = 2 * 139345920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 257289305 139345920 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 23, 29, 31] m=4: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 178752665 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 178752665 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 23, 29, 37] m=4: p=7 in T, 7 | 2D=229920768
example (xprod : ℕ) (h : 213349955 * xprod = 2 * 114960384 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 213349955 114960384 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 23, 31, 37] m=4: p=5 in T, 5 | 2D=246343680
example (xprod : ℕ) (h : 228063745 * xprod = 2 * 123171840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 228063745 123171840 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 29, 31, 37] m=4: p=5 in T, 5 | 2D=313528320
example (xprod : ℕ) (h : 287558635 * xprod = 2 * 156764160 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 287558635 156764160 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=383201280
example (xprod : ℕ) (h : 348097295 * xprod = 2 * 191600640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 348097295 191600640 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 17, 19, 23, 29, 31] m=4: p=5 in T, 5 | 2D=255467520
example (xprod : ℕ) (h : 233753485 * xprod = 2 * 127733760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 233753485 127733760 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 17, 19, 23, 29, 37] m=4: p=7 in T, 7 | 2D=306561024
example (xprod : ℕ) (h : 278996095 * xprod = 2 * 153280512 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 278996095 153280512 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 17, 19, 23, 31, 37] m=4: p=5 in T, 5 | 2D=328458240
example (xprod : ℕ) (h : 298237205 * xprod = 2 * 164229120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 298237205 164229120 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 13, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=3832012800
example (xprod : ℕ) (h : 3829070245 * xprod = 2 * 1916006400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3829070245 1916006400 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 23, 31, 37] m=3: p=5 in T, 5 | 2D=3284582400
example (xprod : ℕ) (h : 3280609255 * xprod = 2 * 1642291200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3280609255 1642291200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 19, 29, 31, 37] m=3: p=5 in T, 5 | 2D=4180377600
example (xprod : ℕ) (h : 4136420365 * xprod = 2 * 2090188800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4136420365 2090188800 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 17, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=5109350400
example (xprod : ℕ) (h : 5007245705 * xprod = 2 * 2554675200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5007245705 2554675200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 11, 19, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=5748019200
example (xprod : ℕ) (h : 5596333435 * xprod = 2 * 2874009600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5596333435 2874009600 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 23, 29, 31] m=3: p=5 in T, 5 | 2D=3065610240
example (xprod : ℕ) (h : 3038795305 * xprod = 2 * 1532805120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3038795305 1532805120 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 23, 29, 37] m=3: p=7 in T, 7 | 2D=3678732288
example (xprod : ℕ) (h : 3626949235 * xprod = 2 * 1839366144 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3626949235 1839366144 7 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 23, 31, 37] m=3: p=5 in T, 5 | 2D=3941498880
example (xprod : ℕ) (h : 3877083665 * xprod = 2 * 1970749440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3877083665 1970749440 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 19, 29, 31, 37] m=3: p=5 in T, 5 | 2D=5016453120
example (xprod : ℕ) (h : 4888496795 * xprod = 2 * 2508226560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4888496795 2508226560 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 17, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=6131220480
example (xprod : ℕ) (h : 5917654015 * xprod = 2 * 3065610240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5917654015 3065610240 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 13, 19, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=6897623040
example (xprod : ℕ) (h : 6613848605 * xprod = 2 * 3448811520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6613848605 3448811520 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 7, 17, 19, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=9196830720
example (xprod : ℕ) (h : 8648878945 * xprod = 2 * 4598415360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8648878945 4598415360 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 11, 13, 17, 19, 23, 29, 31] m=3: p=5 in T, 5 | 2D=5109350400
example (xprod : ℕ) (h : 4775249765 * xprod = 2 * 2554675200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4775249765 2554675200 5 xprod (by decide) (by decide) (by decide) h

-- omega=11 T=[5, 11, 13, 17, 19, 23, 29, 37] m=3: p=5 in T, 5 | 2D=6131220480
example (xprod : ℕ) (h : 5699491655 * xprod = 2 * 3065610240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5699491655 3065610240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11] m=9: p=5 in T, 5 | 2D=480
example (xprod : ℕ) (h : 385 * xprod = 2 * 240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 385 240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13] m=8: p=5 in T, 5 | 2D=5760
example (xprod : ℕ) (h : 5005 * xprod = 2 * 2880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5005 2880 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17] m=8: p=5 in T, 5 | 2D=7680
example (xprod : ℕ) (h : 6545 * xprod = 2 * 3840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6545 3840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19] m=8: p=5 in T, 5 | 2D=8640
example (xprod : ℕ) (h : 7315 * xprod = 2 * 4320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7315 4320 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23] m=8: p=5 in T, 5 | 2D=10560
example (xprod : ℕ) (h : 8855 * xprod = 2 * 5280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8855 5280 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 29] m=8: p=5 in T, 5 | 2D=13440
example (xprod : ℕ) (h : 11165 * xprod = 2 * 6720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11165 6720 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 31] m=8: p=5 in T, 5 | 2D=14400
example (xprod : ℕ) (h : 11935 * xprod = 2 * 7200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11935 7200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 37] m=8: p=5 in T, 5 | 2D=17280
example (xprod : ℕ) (h : 14245 * xprod = 2 * 8640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 14245 8640 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17] m=7: p=5 in T, 5 | 2D=92160
example (xprod : ℕ) (h : 85085 * xprod = 2 * 46080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85085 46080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19] m=7: p=5 in T, 5 | 2D=103680
example (xprod : ℕ) (h : 95095 * xprod = 2 * 51840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 95095 51840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23] m=7: p=5 in T, 5 | 2D=126720
example (xprod : ℕ) (h : 115115 * xprod = 2 * 63360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 115115 63360 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 29] m=7: p=5 in T, 5 | 2D=161280
example (xprod : ℕ) (h : 145145 * xprod = 2 * 80640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 145145 80640 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 31] m=7: p=5 in T, 5 | 2D=172800
example (xprod : ℕ) (h : 155155 * xprod = 2 * 86400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 155155 86400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 37] m=7: p=5 in T, 5 | 2D=207360
example (xprod : ℕ) (h : 185185 * xprod = 2 * 103680 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 185185 103680 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19] m=7: p=5 in T, 5 | 2D=138240
example (xprod : ℕ) (h : 124355 * xprod = 2 * 69120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 124355 69120 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23] m=7: p=5 in T, 5 | 2D=168960
example (xprod : ℕ) (h : 150535 * xprod = 2 * 84480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 150535 84480 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 29] m=7: p=5 in T, 5 | 2D=215040
example (xprod : ℕ) (h : 189805 * xprod = 2 * 107520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 189805 107520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 31] m=7: p=5 in T, 5 | 2D=230400
example (xprod : ℕ) (h : 202895 * xprod = 2 * 115200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 202895 115200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 37] m=7: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 242165 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 242165 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23] m=7: p=5 in T, 5 | 2D=190080
example (xprod : ℕ) (h : 168245 * xprod = 2 * 95040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168245 95040 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 29] m=7: p=5 in T, 5 | 2D=241920
example (xprod : ℕ) (h : 212135 * xprod = 2 * 120960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 212135 120960 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 31] m=7: p=5 in T, 5 | 2D=259200
example (xprod : ℕ) (h : 226765 * xprod = 2 * 129600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 226765 129600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 37] m=7: p=5 in T, 5 | 2D=311040
example (xprod : ℕ) (h : 270655 * xprod = 2 * 155520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 270655 155520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 29] m=7: p=5 in T, 5 | 2D=295680
example (xprod : ℕ) (h : 256795 * xprod = 2 * 147840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 256795 147840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 31] m=7: p=5 in T, 5 | 2D=316800
example (xprod : ℕ) (h : 274505 * xprod = 2 * 158400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 274505 158400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 37] m=7: p=5 in T, 5 | 2D=380160
example (xprod : ℕ) (h : 327635 * xprod = 2 * 190080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 327635 190080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 29, 31] m=7: p=5 in T, 5 | 2D=403200
example (xprod : ℕ) (h : 346115 * xprod = 2 * 201600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 346115 201600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 29, 37] m=7: p=5 in T, 5 | 2D=483840
example (xprod : ℕ) (h : 413105 * xprod = 2 * 241920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 413105 241920 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 31, 37] m=7: p=5 in T, 5 | 2D=518400
example (xprod : ℕ) (h : 441595 * xprod = 2 * 259200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 441595 259200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 29] m=7: p=7 in T, 7 | 2D=258048
example (xprod : ℕ) (h : 224315 * xprod = 2 * 129024 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 224315 129024 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 31] m=7: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 239785 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 239785 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 29] m=7: p=7 in T, 7 | 2D=290304
example (xprod : ℕ) (h : 250705 * xprod = 2 * 145152 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 250705 145152 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 31] m=7: p=5 in T, 5 | 2D=311040
example (xprod : ℕ) (h : 267995 * xprod = 2 * 155520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 267995 155520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 23, 29] m=7: p=7 in T, 7 | 2D=354816
example (xprod : ℕ) (h : 303485 * xprod = 2 * 177408 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 303485 177408 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 23, 31] m=7: p=5 in T, 5 | 2D=380160
example (xprod : ℕ) (h : 324415 * xprod = 2 * 190080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 324415 190080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 29, 31] m=7: p=5 in T, 5 | 2D=483840
example (xprod : ℕ) (h : 409045 * xprod = 2 * 241920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 409045 241920 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 29] m=7: p=7 in T, 7 | 2D=387072
example (xprod : ℕ) (h : 327845 * xprod = 2 * 193536 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 327845 193536 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 31] m=7: p=5 in T, 5 | 2D=414720
example (xprod : ℕ) (h : 350455 * xprod = 2 * 207360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 350455 207360 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 19] m=6: p=5 in T, 5 | 2D=1658880
example (xprod : ℕ) (h : 1616615 * xprod = 2 * 829440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1616615 829440 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 23] m=6: p=5 in T, 5 | 2D=2027520
example (xprod : ℕ) (h : 1956955 * xprod = 2 * 1013760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1956955 1013760 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 29] m=6: p=5 in T, 5 | 2D=2580480
example (xprod : ℕ) (h : 2467465 * xprod = 2 * 1290240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2467465 1290240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 31] m=6: p=5 in T, 5 | 2D=2764800
example (xprod : ℕ) (h : 2637635 * xprod = 2 * 1382400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2637635 1382400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 37] m=6: p=5 in T, 5 | 2D=3317760
example (xprod : ℕ) (h : 3148145 * xprod = 2 * 1658880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3148145 1658880 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 23] m=6: p=5 in T, 5 | 2D=2280960
example (xprod : ℕ) (h : 2187185 * xprod = 2 * 1140480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2187185 1140480 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 29] m=6: p=5 in T, 5 | 2D=2903040
example (xprod : ℕ) (h : 2757755 * xprod = 2 * 1451520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2757755 1451520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 31] m=6: p=5 in T, 5 | 2D=3110400
example (xprod : ℕ) (h : 2947945 * xprod = 2 * 1555200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2947945 1555200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 37] m=6: p=5 in T, 5 | 2D=3732480
example (xprod : ℕ) (h : 3518515 * xprod = 2 * 1866240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3518515 1866240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 29] m=6: p=5 in T, 5 | 2D=3548160
example (xprod : ℕ) (h : 3338335 * xprod = 2 * 1774080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3338335 1774080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 31] m=6: p=5 in T, 5 | 2D=3801600
example (xprod : ℕ) (h : 3568565 * xprod = 2 * 1900800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3568565 1900800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 37] m=6: p=5 in T, 5 | 2D=4561920
example (xprod : ℕ) (h : 4259255 * xprod = 2 * 2280960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4259255 2280960 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 29, 31] m=6: p=5 in T, 5 | 2D=4838400
example (xprod : ℕ) (h : 4499495 * xprod = 2 * 2419200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4499495 2419200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 29, 37] m=6: p=5 in T, 5 | 2D=5806080
example (xprod : ℕ) (h : 5370365 * xprod = 2 * 2903040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5370365 2903040 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 31, 37] m=6: p=5 in T, 5 | 2D=6220800
example (xprod : ℕ) (h : 5740735 * xprod = 2 * 3110400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5740735 3110400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 23] m=6: p=5 in T, 5 | 2D=3041280
example (xprod : ℕ) (h : 2860165 * xprod = 2 * 1520640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2860165 1520640 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 29] m=6: p=5 in T, 5 | 2D=3870720
example (xprod : ℕ) (h : 3606295 * xprod = 2 * 1935360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3606295 1935360 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 31] m=6: p=5 in T, 5 | 2D=4147200
example (xprod : ℕ) (h : 3855005 * xprod = 2 * 2073600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3855005 2073600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 37] m=6: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4601135 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4601135 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 29] m=6: p=5 in T, 5 | 2D=4730880
example (xprod : ℕ) (h : 4365515 * xprod = 2 * 2365440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4365515 2365440 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 31] m=6: p=5 in T, 5 | 2D=5068800
example (xprod : ℕ) (h : 4666585 * xprod = 2 * 2534400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4666585 2534400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 37] m=6: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5569795 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5569795 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 29, 31] m=6: p=5 in T, 5 | 2D=6451200
example (xprod : ℕ) (h : 5883955 * xprod = 2 * 3225600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5883955 3225600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 29, 37] m=6: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 7022785 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7022785 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 31, 37] m=6: p=5 in T, 5 | 2D=8294400
example (xprod : ℕ) (h : 7507115 * xprod = 2 * 4147200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7507115 4147200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 29] m=6: p=5 in T, 5 | 2D=5322240
example (xprod : ℕ) (h : 4879105 * xprod = 2 * 2661120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4879105 2661120 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 31] m=6: p=5 in T, 5 | 2D=5702400
example (xprod : ℕ) (h : 5215595 * xprod = 2 * 2851200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5215595 2851200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 37] m=6: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6225065 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6225065 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 29, 31] m=6: p=5 in T, 5 | 2D=7257600
example (xprod : ℕ) (h : 6576185 * xprod = 2 * 3628800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6576185 3628800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 29, 37] m=6: p=5 in T, 5 | 2D=8709120
example (xprod : ℕ) (h : 7848995 * xprod = 2 * 4354560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7848995 4354560 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 31, 37] m=6: p=5 in T, 5 | 2D=9331200
example (xprod : ℕ) (h : 8390305 * xprod = 2 * 4665600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8390305 4665600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 29, 31] m=6: p=5 in T, 5 | 2D=8870400
example (xprod : ℕ) (h : 7960645 * xprod = 2 * 4435200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7960645 4435200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 29, 37] m=6: p=5 in T, 5 | 2D=10644480
example (xprod : ℕ) (h : 9501415 * xprod = 2 * 5322240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9501415 5322240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 31, 37] m=6: p=5 in T, 5 | 2D=11404800
example (xprod : ℕ) (h : 10156685 * xprod = 2 * 5702400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10156685 5702400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 29, 31, 37] m=6: p=5 in T, 5 | 2D=14515200
example (xprod : ℕ) (h : 12806255 * xprod = 2 * 7257600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12806255 7257600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 29] m=6: p=7 in T, 7 | 2D=4644864
example (xprod : ℕ) (h : 4261985 * xprod = 2 * 2322432 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4261985 2322432 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 31] m=6: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4555915 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4555915 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 23, 29] m=6: p=7 in T, 7 | 2D=5677056
example (xprod : ℕ) (h : 5159245 * xprod = 2 * 2838528 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5159245 2838528 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 23, 31] m=6: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5515055 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5515055 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 29, 31] m=6: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 6953765 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6953765 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 29, 37] m=6: p=7 in T, 7 | 2D=9289728
example (xprod : ℕ) (h : 8299655 * xprod = 2 * 4644864 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8299655 4644864 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 31, 37] m=6: p=5 in T, 5 | 2D=9953280
example (xprod : ℕ) (h : 8872045 * xprod = 2 * 4976640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8872045 4976640 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 23, 29] m=6: p=7 in T, 7 | 2D=6386688
example (xprod : ℕ) (h : 5766215 * xprod = 2 * 3193344 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5766215 3193344 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 23, 31] m=6: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6163885 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6163885 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 29, 31] m=6: p=5 in T, 5 | 2D=8709120
example (xprod : ℕ) (h : 7771855 * xprod = 2 * 4354560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7771855 4354560 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 29, 37] m=6: p=7 in T, 7 | 2D=10450944
example (xprod : ℕ) (h : 9276085 * xprod = 2 * 5225472 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9276085 5225472 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 31, 37] m=6: p=5 in T, 5 | 2D=11197440
example (xprod : ℕ) (h : 9915815 * xprod = 2 * 5598720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9915815 5598720 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 23, 29, 31] m=6: p=5 in T, 5 | 2D=10644480
example (xprod : ℕ) (h : 9408035 * xprod = 2 * 5322240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9408035 5322240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 23, 29, 37] m=6: p=7 in T, 7 | 2D=12773376
example (xprod : ℕ) (h : 11228945 * xprod = 2 * 6386688 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11228945 6386688 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 23, 31, 37] m=6: p=5 in T, 5 | 2D=13685760
example (xprod : ℕ) (h : 12003355 * xprod = 2 * 6842880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12003355 6842880 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 29, 31, 37] m=6: p=5 in T, 5 | 2D=17418240
example (xprod : ℕ) (h : 15134665 * xprod = 2 * 8709120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 15134665 8709120 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 23, 29] m=6: p=7 in T, 7 | 2D=8515584
example (xprod : ℕ) (h : 7540435 * xprod = 2 * 4257792 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7540435 4257792 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 23, 31] m=6: p=5 in T, 5 | 2D=9123840
example (xprod : ℕ) (h : 8060465 * xprod = 2 * 4561920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8060465 4561920 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 29, 31] m=6: p=5 in T, 5 | 2D=11612160
example (xprod : ℕ) (h : 10163195 * xprod = 2 * 5806080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10163195 5806080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 29, 37] m=6: p=7 in T, 7 | 2D=13934592
example (xprod : ℕ) (h : 12130265 * xprod = 2 * 6967296 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12130265 6967296 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 31, 37] m=6: p=5 in T, 5 | 2D=14929920
example (xprod : ℕ) (h : 12966835 * xprod = 2 * 7464960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12966835 7464960 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 23, 29, 31] m=6: p=5 in T, 5 | 2D=14192640
example (xprod : ℕ) (h : 12302815 * xprod = 2 * 7096320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12302815 7096320 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23] m=6: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5311735 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5311735 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 29] m=6: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 6697405 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6697405 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 31] m=6: p=5 in T, 5 | 2D=8294400
example (xprod : ℕ) (h : 7159295 * xprod = 2 * 4147200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7159295 4147200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 23, 29] m=5: p=5 in T, 5 | 2D=56770560
example (xprod : ℕ) (h : 56751695 * xprod = 2 * 28385280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 56751695 28385280 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 23, 31] m=5: p=5 in T, 5 | 2D=60825600
example (xprod : ℕ) (h : 60665605 * xprod = 2 * 30412800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 60665605 30412800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 23, 37] m=5: p=5 in T, 5 | 2D=72990720
example (xprod : ℕ) (h : 72407335 * xprod = 2 * 36495360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 72407335 36495360 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 29, 31] m=5: p=5 in T, 5 | 2D=77414400
example (xprod : ℕ) (h : 76491415 * xprod = 2 * 38707200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 76491415 38707200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 29, 37] m=5: p=5 in T, 5 | 2D=92897280
example (xprod : ℕ) (h : 91296205 * xprod = 2 * 46448640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 91296205 46448640 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 17, 31, 37] m=5: p=5 in T, 5 | 2D=99532800
example (xprod : ℕ) (h : 97592495 * xprod = 2 * 49766400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 97592495 49766400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 23, 29] m=5: p=5 in T, 5 | 2D=63866880
example (xprod : ℕ) (h : 63428365 * xprod = 2 * 31933440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 63428365 31933440 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 23, 31] m=5: p=5 in T, 5 | 2D=68428800
example (xprod : ℕ) (h : 67802735 * xprod = 2 * 34214400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 67802735 34214400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 23, 37] m=5: p=5 in T, 5 | 2D=82114560
example (xprod : ℕ) (h : 80925845 * xprod = 2 * 41057280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 80925845 41057280 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 29, 31] m=5: p=5 in T, 5 | 2D=87091200
example (xprod : ℕ) (h : 85490405 * xprod = 2 * 43545600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85490405 43545600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 29, 37] m=5: p=5 in T, 5 | 2D=104509440
example (xprod : ℕ) (h : 102036935 * xprod = 2 * 52254720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 102036935 52254720 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 19, 31, 37] m=5: p=5 in T, 5 | 2D=111974400
example (xprod : ℕ) (h : 109073965 * xprod = 2 * 55987200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 109073965 55987200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 29, 31] m=5: p=5 in T, 5 | 2D=106444800
example (xprod : ℕ) (h : 103488385 * xprod = 2 * 53222400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 103488385 53222400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 29, 37] m=5: p=5 in T, 5 | 2D=127733760
example (xprod : ℕ) (h : 123518395 * xprod = 2 * 63866880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 123518395 63866880 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 31, 37] m=5: p=5 in T, 5 | 2D=136857600
example (xprod : ℕ) (h : 132036905 * xprod = 2 * 68428800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132036905 68428800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 29, 31, 37] m=5: p=5 in T, 5 | 2D=174182400
example (xprod : ℕ) (h : 166481315 * xprod = 2 * 87091200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 166481315 87091200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 23, 29] m=5: p=5 in T, 5 | 2D=85155840
example (xprod : ℕ) (h : 82944785 * xprod = 2 * 42577920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 82944785 42577920 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 23, 31] m=5: p=5 in T, 5 | 2D=91238400
example (xprod : ℕ) (h : 88665115 * xprod = 2 * 45619200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 88665115 45619200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 23, 37] m=5: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 105826105 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 105826105 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 29, 31] m=5: p=5 in T, 5 | 2D=116121600
example (xprod : ℕ) (h : 111795145 * xprod = 2 * 58060800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 111795145 58060800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 29, 37] m=5: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 133432915 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 133432915 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 31, 37] m=5: p=5 in T, 5 | 2D=149299200
example (xprod : ℕ) (h : 142635185 * xprod = 2 * 74649600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 142635185 74649600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 29, 31] m=5: p=5 in T, 5 | 2D=141926400
example (xprod : ℕ) (h : 135330965 * xprod = 2 * 70963200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 135330965 70963200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 29, 37] m=5: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 161524055 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 161524055 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 31, 37] m=5: p=5 in T, 5 | 2D=182476800
example (xprod : ℕ) (h : 172663645 * xprod = 2 * 91238400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 172663645 91238400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 29, 31, 37] m=5: p=5 in T, 5 | 2D=232243200
example (xprod : ℕ) (h : 217706335 * xprod = 2 * 116121600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 217706335 116121600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 29, 31] m=5: p=5 in T, 5 | 2D=159667200
example (xprod : ℕ) (h : 151252255 * xprod = 2 * 79833600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 151252255 79833600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 29, 37] m=5: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 180526885 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 180526885 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 31, 37] m=5: p=5 in T, 5 | 2D=205286400
example (xprod : ℕ) (h : 192977015 * xprod = 2 * 102643200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 192977015 102643200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 29, 31, 37] m=5: p=5 in T, 5 | 2D=261273600
example (xprod : ℕ) (h : 243318845 * xprod = 2 * 130636800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 243318845 130636800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=319334400
example (xprod : ℕ) (h : 294543865 * xprod = 2 * 159667200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 294543865 159667200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 23, 29] m=5: p=7 in T, 7 | 2D=102187008
example (xprod : ℕ) (h : 98025655 * xprod = 2 * 51093504 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 98025655 51093504 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 23, 31] m=5: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 104786045 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 104786045 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 29, 31] m=5: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 132121535 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132121535 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 29, 37] m=5: p=7 in T, 7 | 2D=167215104
example (xprod : ℕ) (h : 157693445 * xprod = 2 * 83607552 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 157693445 83607552 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 31, 37] m=5: p=5 in T, 5 | 2D=179159040
example (xprod : ℕ) (h : 168568855 * xprod = 2 * 89579520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168568855 89579520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 23, 29, 31] m=5: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 159936595 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 159936595 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 23, 29, 37] m=5: p=7 in T, 7 | 2D=204374016
example (xprod : ℕ) (h : 190892065 * xprod = 2 * 102187008 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 190892065 102187008 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 23, 31, 37] m=5: p=5 in T, 5 | 2D=218972160
example (xprod : ℕ) (h : 204057035 * xprod = 2 * 109486080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 204057035 109486080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 29, 31, 37] m=5: p=5 in T, 5 | 2D=278691840
example (xprod : ℕ) (h : 257289305 * xprod = 2 * 139345920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 257289305 139345920 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 23, 29, 31] m=5: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 178752665 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 178752665 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 23, 29, 37] m=5: p=7 in T, 7 | 2D=229920768
example (xprod : ℕ) (h : 213349955 * xprod = 2 * 114960384 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 213349955 114960384 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 23, 31, 37] m=5: p=5 in T, 5 | 2D=246343680
example (xprod : ℕ) (h : 228063745 * xprod = 2 * 123171840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 228063745 123171840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 29, 31, 37] m=5: p=5 in T, 5 | 2D=313528320
example (xprod : ℕ) (h : 287558635 * xprod = 2 * 156764160 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 287558635 156764160 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=383201280
example (xprod : ℕ) (h : 348097295 * xprod = 2 * 191600640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 348097295 191600640 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 23, 29, 31] m=5: p=5 in T, 5 | 2D=255467520
example (xprod : ℕ) (h : 233753485 * xprod = 2 * 127733760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 233753485 127733760 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 23, 29, 37] m=5: p=7 in T, 7 | 2D=306561024
example (xprod : ℕ) (h : 278996095 * xprod = 2 * 153280512 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 278996095 153280512 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 23, 31, 37] m=5: p=5 in T, 5 | 2D=328458240
example (xprod : ℕ) (h : 298237205 * xprod = 2 * 164229120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 298237205 164229120 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 29, 31, 37] m=5: p=5 in T, 5 | 2D=418037760
example (xprod : ℕ) (h : 376038215 * xprod = 2 * 209018880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 376038215 209018880 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=510935040
example (xprod : ℕ) (h : 455204155 * xprod = 2 * 255467520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 455204155 255467520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 19, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=574801920
example (xprod : ℕ) (h : 508757585 * xprod = 2 * 287400960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 508757585 287400960 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 29] m=5: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 154040315 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 154040315 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 31] m=5: p=5 in T, 5 | 2D=182476800
example (xprod : ℕ) (h : 164663785 * xprod = 2 * 91238400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 164663785 91238400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 37] m=5: p=5 in T, 5 | 2D=218972160
example (xprod : ℕ) (h : 196534195 * xprod = 2 * 109486080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 196534195 109486080 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 29, 31] m=5: p=5 in T, 5 | 2D=232243200
example (xprod : ℕ) (h : 207619555 * xprod = 2 * 116121600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 207619555 116121600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 29, 37] m=5: p=5 in T, 5 | 2D=278691840
example (xprod : ℕ) (h : 247803985 * xprod = 2 * 139345920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 247803985 139345920 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 31, 37] m=5: p=5 in T, 5 | 2D=298598400
example (xprod : ℕ) (h : 264893915 * xprod = 2 * 149299200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 264893915 149299200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 23, 29, 31] m=5: p=5 in T, 5 | 2D=283852800
example (xprod : ℕ) (h : 251328935 * xprod = 2 * 141926400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 251328935 141926400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 13, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=3832012800
example (xprod : ℕ) (h : 3829070245 * xprod = 2 * 1916006400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3829070245 1916006400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 23, 31, 37] m=4: p=5 in T, 5 | 2D=3284582400
example (xprod : ℕ) (h : 3280609255 * xprod = 2 * 1642291200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3280609255 1642291200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 19, 29, 31, 37] m=4: p=5 in T, 5 | 2D=4180377600
example (xprod : ℕ) (h : 4136420365 * xprod = 2 * 2090188800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4136420365 2090188800 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 17, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=5109350400
example (xprod : ℕ) (h : 5007245705 * xprod = 2 * 2554675200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5007245705 2554675200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 11, 19, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=5748019200
example (xprod : ℕ) (h : 5596333435 * xprod = 2 * 2874009600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5596333435 2874009600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 23, 29, 31] m=4: p=5 in T, 5 | 2D=3065610240
example (xprod : ℕ) (h : 3038795305 * xprod = 2 * 1532805120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3038795305 1532805120 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 23, 29, 37] m=4: p=7 in T, 7 | 2D=3678732288
example (xprod : ℕ) (h : 3626949235 * xprod = 2 * 1839366144 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3626949235 1839366144 7 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 23, 31, 37] m=4: p=5 in T, 5 | 2D=3941498880
example (xprod : ℕ) (h : 3877083665 * xprod = 2 * 1970749440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3877083665 1970749440 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 19, 29, 31, 37] m=4: p=5 in T, 5 | 2D=5016453120
example (xprod : ℕ) (h : 4888496795 * xprod = 2 * 2508226560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4888496795 2508226560 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 17, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=6131220480
example (xprod : ℕ) (h : 5917654015 * xprod = 2 * 3065610240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5917654015 3065610240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 13, 19, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=6897623040
example (xprod : ℕ) (h : 6613848605 * xprod = 2 * 3448811520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6613848605 3448811520 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 7, 17, 19, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=9196830720
example (xprod : ℕ) (h : 8648878945 * xprod = 2 * 4598415360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8648878945 4598415360 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 29, 31] m=4: p=5 in T, 5 | 2D=5109350400
example (xprod : ℕ) (h : 4775249765 * xprod = 2 * 2554675200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4775249765 2554675200 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 29, 37] m=4: p=5 in T, 5 | 2D=6131220480
example (xprod : ℕ) (h : 5699491655 * xprod = 2 * 3065610240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5699491655 3065610240 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 31, 37] m=4: p=5 in T, 5 | 2D=6569164800
example (xprod : ℕ) (h : 6092560045 * xprod = 2 * 3284582400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6092560045 3284582400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 29, 31, 37] m=4: p=5 in T, 5 | 2D=8360755200
example (xprod : ℕ) (h : 7681923535 * xprod = 2 * 4180377600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7681923535 4180377600 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=10218700800
example (xprod : ℕ) (h : 9299170595 * xprod = 2 * 5109350400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9299170595 5109350400 5 xprod (by decide) (by decide) (by decide) h

-- omega=12 T=[5, 11, 13, 17, 19, 23, 29, 31, 37] m=3: p=5 in T, 5 | 2D=183936614400
example (xprod : ℕ) (h : 176684241305 * xprod = 2 * 91968307200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 176684241305 91968307200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11] m=10: p=5 in T, 5 | 2D=480
example (xprod : ℕ) (h : 385 * xprod = 2 * 240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 385 240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13] m=9: p=5 in T, 5 | 2D=5760
example (xprod : ℕ) (h : 5005 * xprod = 2 * 2880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5005 2880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17] m=9: p=5 in T, 5 | 2D=7680
example (xprod : ℕ) (h : 6545 * xprod = 2 * 3840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6545 3840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19] m=9: p=5 in T, 5 | 2D=8640
example (xprod : ℕ) (h : 7315 * xprod = 2 * 4320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7315 4320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23] m=9: p=5 in T, 5 | 2D=10560
example (xprod : ℕ) (h : 8855 * xprod = 2 * 5280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8855 5280 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 29] m=9: p=5 in T, 5 | 2D=13440
example (xprod : ℕ) (h : 11165 * xprod = 2 * 6720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11165 6720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 31] m=9: p=5 in T, 5 | 2D=14400
example (xprod : ℕ) (h : 11935 * xprod = 2 * 7200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11935 7200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 37] m=9: p=5 in T, 5 | 2D=17280
example (xprod : ℕ) (h : 14245 * xprod = 2 * 8640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 14245 8640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 29] m=9: p=7 in T, 7 | 2D=16128
example (xprod : ℕ) (h : 13195 * xprod = 2 * 8064 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 13195 8064 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 31] m=9: p=5 in T, 5 | 2D=17280
example (xprod : ℕ) (h : 14105 * xprod = 2 * 8640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 14105 8640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 29] m=9: p=7 in T, 7 | 2D=21504
example (xprod : ℕ) (h : 17255 * xprod = 2 * 10752 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 17255 10752 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17] m=8: p=5 in T, 5 | 2D=92160
example (xprod : ℕ) (h : 85085 * xprod = 2 * 46080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85085 46080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19] m=8: p=5 in T, 5 | 2D=103680
example (xprod : ℕ) (h : 95095 * xprod = 2 * 51840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 95095 51840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23] m=8: p=5 in T, 5 | 2D=126720
example (xprod : ℕ) (h : 115115 * xprod = 2 * 63360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 115115 63360 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 29] m=8: p=5 in T, 5 | 2D=161280
example (xprod : ℕ) (h : 145145 * xprod = 2 * 80640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 145145 80640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 31] m=8: p=5 in T, 5 | 2D=172800
example (xprod : ℕ) (h : 155155 * xprod = 2 * 86400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 155155 86400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 37] m=8: p=5 in T, 5 | 2D=207360
example (xprod : ℕ) (h : 185185 * xprod = 2 * 103680 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 185185 103680 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19] m=8: p=5 in T, 5 | 2D=138240
example (xprod : ℕ) (h : 124355 * xprod = 2 * 69120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 124355 69120 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23] m=8: p=5 in T, 5 | 2D=168960
example (xprod : ℕ) (h : 150535 * xprod = 2 * 84480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 150535 84480 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 29] m=8: p=5 in T, 5 | 2D=215040
example (xprod : ℕ) (h : 189805 * xprod = 2 * 107520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 189805 107520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 31] m=8: p=5 in T, 5 | 2D=230400
example (xprod : ℕ) (h : 202895 * xprod = 2 * 115200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 202895 115200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 37] m=8: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 242165 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 242165 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23] m=8: p=5 in T, 5 | 2D=190080
example (xprod : ℕ) (h : 168245 * xprod = 2 * 95040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168245 95040 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 29] m=8: p=5 in T, 5 | 2D=241920
example (xprod : ℕ) (h : 212135 * xprod = 2 * 120960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 212135 120960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 31] m=8: p=5 in T, 5 | 2D=259200
example (xprod : ℕ) (h : 226765 * xprod = 2 * 129600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 226765 129600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 37] m=8: p=5 in T, 5 | 2D=311040
example (xprod : ℕ) (h : 270655 * xprod = 2 * 155520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 270655 155520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 29] m=8: p=5 in T, 5 | 2D=295680
example (xprod : ℕ) (h : 256795 * xprod = 2 * 147840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 256795 147840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 31] m=8: p=5 in T, 5 | 2D=316800
example (xprod : ℕ) (h : 274505 * xprod = 2 * 158400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 274505 158400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 37] m=8: p=5 in T, 5 | 2D=380160
example (xprod : ℕ) (h : 327635 * xprod = 2 * 190080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 327635 190080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 29, 31] m=8: p=5 in T, 5 | 2D=403200
example (xprod : ℕ) (h : 346115 * xprod = 2 * 201600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 346115 201600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 29, 37] m=8: p=5 in T, 5 | 2D=483840
example (xprod : ℕ) (h : 413105 * xprod = 2 * 241920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 413105 241920 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 31, 37] m=8: p=5 in T, 5 | 2D=518400
example (xprod : ℕ) (h : 441595 * xprod = 2 * 259200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 441595 259200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 29] m=8: p=7 in T, 7 | 2D=258048
example (xprod : ℕ) (h : 224315 * xprod = 2 * 129024 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 224315 129024 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 31] m=8: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 239785 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 239785 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 29] m=8: p=7 in T, 7 | 2D=290304
example (xprod : ℕ) (h : 250705 * xprod = 2 * 145152 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 250705 145152 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 31] m=8: p=5 in T, 5 | 2D=311040
example (xprod : ℕ) (h : 267995 * xprod = 2 * 155520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 267995 155520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 23, 29] m=8: p=7 in T, 7 | 2D=354816
example (xprod : ℕ) (h : 303485 * xprod = 2 * 177408 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 303485 177408 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 23, 31] m=8: p=5 in T, 5 | 2D=380160
example (xprod : ℕ) (h : 324415 * xprod = 2 * 190080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 324415 190080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 29, 31] m=8: p=5 in T, 5 | 2D=483840
example (xprod : ℕ) (h : 409045 * xprod = 2 * 241920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 409045 241920 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 29, 37] m=8: p=7 in T, 7 | 2D=580608
example (xprod : ℕ) (h : 488215 * xprod = 2 * 290304 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 488215 290304 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 31, 37] m=8: p=5 in T, 5 | 2D=622080
example (xprod : ℕ) (h : 521885 * xprod = 2 * 311040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 521885 311040 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 29] m=8: p=7 in T, 7 | 2D=387072
example (xprod : ℕ) (h : 327845 * xprod = 2 * 193536 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 327845 193536 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 31] m=8: p=5 in T, 5 | 2D=414720
example (xprod : ℕ) (h : 350455 * xprod = 2 * 207360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 350455 207360 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 23, 29] m=8: p=7 in T, 7 | 2D=473088
example (xprod : ℕ) (h : 396865 * xprod = 2 * 236544 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 396865 236544 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 23, 31] m=8: p=5 in T, 5 | 2D=506880
example (xprod : ℕ) (h : 424235 * xprod = 2 * 253440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 424235 253440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 29, 31] m=8: p=5 in T, 5 | 2D=645120
example (xprod : ℕ) (h : 534905 * xprod = 2 * 322560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 534905 322560 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 29, 37] m=8: p=7 in T, 7 | 2D=774144
example (xprod : ℕ) (h : 638435 * xprod = 2 * 387072 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 638435 387072 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 31, 37] m=8: p=5 in T, 5 | 2D=829440
example (xprod : ℕ) (h : 682465 * xprod = 2 * 414720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 682465 414720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 23, 29] m=8: p=7 in T, 7 | 2D=532224
example (xprod : ℕ) (h : 443555 * xprod = 2 * 266112 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 443555 266112 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 23, 31] m=8: p=5 in T, 5 | 2D=570240
example (xprod : ℕ) (h : 474145 * xprod = 2 * 285120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 474145 285120 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 29, 31] m=8: p=5 in T, 5 | 2D=725760
example (xprod : ℕ) (h : 597835 * xprod = 2 * 362880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 597835 362880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19] m=8: p=5 in T, 5 | 2D=276480
example (xprod : ℕ) (h : 230945 * xprod = 2 * 138240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 230945 138240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23] m=8: p=5 in T, 5 | 2D=337920
example (xprod : ℕ) (h : 279565 * xprod = 2 * 168960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 279565 168960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23] m=8: p=5 in T, 5 | 2D=380160
example (xprod : ℕ) (h : 312455 * xprod = 2 * 190080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 312455 190080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 19] m=7: p=5 in T, 5 | 2D=1658880
example (xprod : ℕ) (h : 1616615 * xprod = 2 * 829440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1616615 829440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 23] m=7: p=5 in T, 5 | 2D=2027520
example (xprod : ℕ) (h : 1956955 * xprod = 2 * 1013760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 1956955 1013760 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 29] m=7: p=5 in T, 5 | 2D=2580480
example (xprod : ℕ) (h : 2467465 * xprod = 2 * 1290240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2467465 1290240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 31] m=7: p=5 in T, 5 | 2D=2764800
example (xprod : ℕ) (h : 2637635 * xprod = 2 * 1382400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2637635 1382400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 37] m=7: p=5 in T, 5 | 2D=3317760
example (xprod : ℕ) (h : 3148145 * xprod = 2 * 1658880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3148145 1658880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 23] m=7: p=5 in T, 5 | 2D=2280960
example (xprod : ℕ) (h : 2187185 * xprod = 2 * 1140480 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2187185 1140480 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 29] m=7: p=5 in T, 5 | 2D=2903040
example (xprod : ℕ) (h : 2757755 * xprod = 2 * 1451520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2757755 1451520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 31] m=7: p=5 in T, 5 | 2D=3110400
example (xprod : ℕ) (h : 2947945 * xprod = 2 * 1555200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2947945 1555200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 37] m=7: p=5 in T, 5 | 2D=3732480
example (xprod : ℕ) (h : 3518515 * xprod = 2 * 1866240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3518515 1866240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 29] m=7: p=5 in T, 5 | 2D=3548160
example (xprod : ℕ) (h : 3338335 * xprod = 2 * 1774080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3338335 1774080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 31] m=7: p=5 in T, 5 | 2D=3801600
example (xprod : ℕ) (h : 3568565 * xprod = 2 * 1900800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3568565 1900800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 37] m=7: p=5 in T, 5 | 2D=4561920
example (xprod : ℕ) (h : 4259255 * xprod = 2 * 2280960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4259255 2280960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 29, 31] m=7: p=5 in T, 5 | 2D=4838400
example (xprod : ℕ) (h : 4499495 * xprod = 2 * 2419200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4499495 2419200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 29, 37] m=7: p=5 in T, 5 | 2D=5806080
example (xprod : ℕ) (h : 5370365 * xprod = 2 * 2903040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5370365 2903040 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 31, 37] m=7: p=5 in T, 5 | 2D=6220800
example (xprod : ℕ) (h : 5740735 * xprod = 2 * 3110400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5740735 3110400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 23] m=7: p=5 in T, 5 | 2D=3041280
example (xprod : ℕ) (h : 2860165 * xprod = 2 * 1520640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 2860165 1520640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 29] m=7: p=5 in T, 5 | 2D=3870720
example (xprod : ℕ) (h : 3606295 * xprod = 2 * 1935360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3606295 1935360 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 31] m=7: p=5 in T, 5 | 2D=4147200
example (xprod : ℕ) (h : 3855005 * xprod = 2 * 2073600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3855005 2073600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 37] m=7: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4601135 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4601135 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 29] m=7: p=5 in T, 5 | 2D=4730880
example (xprod : ℕ) (h : 4365515 * xprod = 2 * 2365440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4365515 2365440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 31] m=7: p=5 in T, 5 | 2D=5068800
example (xprod : ℕ) (h : 4666585 * xprod = 2 * 2534400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4666585 2534400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 37] m=7: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5569795 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5569795 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 29, 31] m=7: p=5 in T, 5 | 2D=6451200
example (xprod : ℕ) (h : 5883955 * xprod = 2 * 3225600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5883955 3225600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 29, 37] m=7: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 7022785 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7022785 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 31, 37] m=7: p=5 in T, 5 | 2D=8294400
example (xprod : ℕ) (h : 7507115 * xprod = 2 * 4147200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7507115 4147200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 29] m=7: p=5 in T, 5 | 2D=5322240
example (xprod : ℕ) (h : 4879105 * xprod = 2 * 2661120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4879105 2661120 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 31] m=7: p=5 in T, 5 | 2D=5702400
example (xprod : ℕ) (h : 5215595 * xprod = 2 * 2851200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5215595 2851200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 37] m=7: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6225065 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6225065 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 29, 31] m=7: p=5 in T, 5 | 2D=7257600
example (xprod : ℕ) (h : 6576185 * xprod = 2 * 3628800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6576185 3628800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 29, 37] m=7: p=5 in T, 5 | 2D=8709120
example (xprod : ℕ) (h : 7848995 * xprod = 2 * 4354560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7848995 4354560 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 31, 37] m=7: p=5 in T, 5 | 2D=9331200
example (xprod : ℕ) (h : 8390305 * xprod = 2 * 4665600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8390305 4665600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 29, 31] m=7: p=5 in T, 5 | 2D=8870400
example (xprod : ℕ) (h : 7960645 * xprod = 2 * 4435200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7960645 4435200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 29, 37] m=7: p=5 in T, 5 | 2D=10644480
example (xprod : ℕ) (h : 9501415 * xprod = 2 * 5322240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9501415 5322240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 31, 37] m=7: p=5 in T, 5 | 2D=11404800
example (xprod : ℕ) (h : 10156685 * xprod = 2 * 5702400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10156685 5702400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 29, 31, 37] m=7: p=5 in T, 5 | 2D=14515200
example (xprod : ℕ) (h : 12806255 * xprod = 2 * 7257600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12806255 7257600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 29] m=7: p=7 in T, 7 | 2D=4644864
example (xprod : ℕ) (h : 4261985 * xprod = 2 * 2322432 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4261985 2322432 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 31] m=7: p=5 in T, 5 | 2D=4976640
example (xprod : ℕ) (h : 4555915 * xprod = 2 * 2488320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4555915 2488320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 23, 29] m=7: p=7 in T, 7 | 2D=5677056
example (xprod : ℕ) (h : 5159245 * xprod = 2 * 2838528 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5159245 2838528 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 23, 31] m=7: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5515055 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5515055 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 29, 31] m=7: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 6953765 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6953765 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 29, 37] m=7: p=7 in T, 7 | 2D=9289728
example (xprod : ℕ) (h : 8299655 * xprod = 2 * 4644864 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8299655 4644864 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 31, 37] m=7: p=5 in T, 5 | 2D=9953280
example (xprod : ℕ) (h : 8872045 * xprod = 2 * 4976640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8872045 4976640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 23, 29] m=7: p=7 in T, 7 | 2D=6386688
example (xprod : ℕ) (h : 5766215 * xprod = 2 * 3193344 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5766215 3193344 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 23, 31] m=7: p=5 in T, 5 | 2D=6842880
example (xprod : ℕ) (h : 6163885 * xprod = 2 * 3421440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6163885 3421440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 29, 31] m=7: p=5 in T, 5 | 2D=8709120
example (xprod : ℕ) (h : 7771855 * xprod = 2 * 4354560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7771855 4354560 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 29, 37] m=7: p=7 in T, 7 | 2D=10450944
example (xprod : ℕ) (h : 9276085 * xprod = 2 * 5225472 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9276085 5225472 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 31, 37] m=7: p=5 in T, 5 | 2D=11197440
example (xprod : ℕ) (h : 9915815 * xprod = 2 * 5598720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9915815 5598720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 23, 29, 31] m=7: p=5 in T, 5 | 2D=10644480
example (xprod : ℕ) (h : 9408035 * xprod = 2 * 5322240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9408035 5322240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 23, 29, 37] m=7: p=7 in T, 7 | 2D=12773376
example (xprod : ℕ) (h : 11228945 * xprod = 2 * 6386688 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11228945 6386688 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 23, 31, 37] m=7: p=5 in T, 5 | 2D=13685760
example (xprod : ℕ) (h : 12003355 * xprod = 2 * 6842880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12003355 6842880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 29, 31, 37] m=7: p=5 in T, 5 | 2D=17418240
example (xprod : ℕ) (h : 15134665 * xprod = 2 * 8709120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 15134665 8709120 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 23, 29] m=7: p=7 in T, 7 | 2D=8515584
example (xprod : ℕ) (h : 7540435 * xprod = 2 * 4257792 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7540435 4257792 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 23, 31] m=7: p=5 in T, 5 | 2D=9123840
example (xprod : ℕ) (h : 8060465 * xprod = 2 * 4561920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8060465 4561920 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 29, 31] m=7: p=5 in T, 5 | 2D=11612160
example (xprod : ℕ) (h : 10163195 * xprod = 2 * 5806080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10163195 5806080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 29, 37] m=7: p=7 in T, 7 | 2D=13934592
example (xprod : ℕ) (h : 12130265 * xprod = 2 * 6967296 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12130265 6967296 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 31, 37] m=7: p=5 in T, 5 | 2D=14929920
example (xprod : ℕ) (h : 12966835 * xprod = 2 * 7464960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12966835 7464960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 23, 29, 31] m=7: p=5 in T, 5 | 2D=14192640
example (xprod : ℕ) (h : 12302815 * xprod = 2 * 7096320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12302815 7096320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 23, 29, 37] m=7: p=7 in T, 7 | 2D=17031168
example (xprod : ℕ) (h : 14684005 * xprod = 2 * 8515584 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 14684005 8515584 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 23, 31, 37] m=7: p=5 in T, 5 | 2D=18247680
example (xprod : ℕ) (h : 15696695 * xprod = 2 * 9123840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 15696695 9123840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 29, 31, 37] m=7: p=5 in T, 5 | 2D=23224320
example (xprod : ℕ) (h : 19791485 * xprod = 2 * 11612160 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 19791485 11612160 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 23, 29, 31] m=7: p=5 in T, 5 | 2D=15966720
example (xprod : ℕ) (h : 13750205 * xprod = 2 * 7983360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 13750205 7983360 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 23, 29, 37] m=7: p=7 in T, 7 | 2D=19160064
example (xprod : ℕ) (h : 16411535 * xprod = 2 * 9580032 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 16411535 9580032 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 23, 31, 37] m=7: p=5 in T, 5 | 2D=20528640
example (xprod : ℕ) (h : 17543365 * xprod = 2 * 10264320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 17543365 10264320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 29, 31, 37] m=7: p=5 in T, 5 | 2D=26127360
example (xprod : ℕ) (h : 22119895 * xprod = 2 * 13063680 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 22119895 13063680 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23] m=7: p=5 in T, 5 | 2D=6082560
example (xprod : ℕ) (h : 5311735 * xprod = 2 * 3041280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5311735 3041280 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 29] m=7: p=5 in T, 5 | 2D=7741440
example (xprod : ℕ) (h : 6697405 * xprod = 2 * 3870720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6697405 3870720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 31] m=7: p=5 in T, 5 | 2D=8294400
example (xprod : ℕ) (h : 7159295 * xprod = 2 * 4147200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7159295 4147200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 37] m=7: p=5 in T, 5 | 2D=9953280
example (xprod : ℕ) (h : 8544965 * xprod = 2 * 4976640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8544965 4976640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 29] m=7: p=5 in T, 5 | 2D=9461760
example (xprod : ℕ) (h : 8107385 * xprod = 2 * 4730880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8107385 4730880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 31] m=7: p=5 in T, 5 | 2D=10137600
example (xprod : ℕ) (h : 8666515 * xprod = 2 * 5068800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8666515 5068800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 37] m=7: p=5 in T, 5 | 2D=12165120
example (xprod : ℕ) (h : 10343905 * xprod = 2 * 6082560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10343905 6082560 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 29, 31] m=7: p=5 in T, 5 | 2D=12902400
example (xprod : ℕ) (h : 10927345 * xprod = 2 * 6451200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10927345 6451200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 29, 37] m=7: p=5 in T, 5 | 2D=15482880
example (xprod : ℕ) (h : 13042315 * xprod = 2 * 7741440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 13042315 7741440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 29] m=7: p=5 in T, 5 | 2D=10644480
example (xprod : ℕ) (h : 9061195 * xprod = 2 * 5322240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9061195 5322240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 31] m=7: p=5 in T, 5 | 2D=11404800
example (xprod : ℕ) (h : 9686105 * xprod = 2 * 5702400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9686105 5702400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 37] m=7: p=5 in T, 5 | 2D=13685760
example (xprod : ℕ) (h : 11560835 * xprod = 2 * 6842880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 11560835 6842880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 29, 31] m=7: p=5 in T, 5 | 2D=14515200
example (xprod : ℕ) (h : 12212915 * xprod = 2 * 7257600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 12212915 7257600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 23, 29] m=6: p=5 in T, 5 | 2D=56770560
example (xprod : ℕ) (h : 56751695 * xprod = 2 * 28385280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 56751695 28385280 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 23, 31] m=6: p=5 in T, 5 | 2D=60825600
example (xprod : ℕ) (h : 60665605 * xprod = 2 * 30412800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 60665605 30412800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 23, 37] m=6: p=5 in T, 5 | 2D=72990720
example (xprod : ℕ) (h : 72407335 * xprod = 2 * 36495360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 72407335 36495360 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 29, 31] m=6: p=5 in T, 5 | 2D=77414400
example (xprod : ℕ) (h : 76491415 * xprod = 2 * 38707200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 76491415 38707200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 29, 37] m=6: p=5 in T, 5 | 2D=92897280
example (xprod : ℕ) (h : 91296205 * xprod = 2 * 46448640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 91296205 46448640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 17, 31, 37] m=6: p=5 in T, 5 | 2D=99532800
example (xprod : ℕ) (h : 97592495 * xprod = 2 * 49766400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 97592495 49766400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 23, 29] m=6: p=5 in T, 5 | 2D=63866880
example (xprod : ℕ) (h : 63428365 * xprod = 2 * 31933440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 63428365 31933440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 23, 31] m=6: p=5 in T, 5 | 2D=68428800
example (xprod : ℕ) (h : 67802735 * xprod = 2 * 34214400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 67802735 34214400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 23, 37] m=6: p=5 in T, 5 | 2D=82114560
example (xprod : ℕ) (h : 80925845 * xprod = 2 * 41057280 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 80925845 41057280 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 29, 31] m=6: p=5 in T, 5 | 2D=87091200
example (xprod : ℕ) (h : 85490405 * xprod = 2 * 43545600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 85490405 43545600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 29, 37] m=6: p=5 in T, 5 | 2D=104509440
example (xprod : ℕ) (h : 102036935 * xprod = 2 * 52254720 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 102036935 52254720 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 19, 31, 37] m=6: p=5 in T, 5 | 2D=111974400
example (xprod : ℕ) (h : 109073965 * xprod = 2 * 55987200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 109073965 55987200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 29, 31] m=6: p=5 in T, 5 | 2D=106444800
example (xprod : ℕ) (h : 103488385 * xprod = 2 * 53222400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 103488385 53222400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 29, 37] m=6: p=5 in T, 5 | 2D=127733760
example (xprod : ℕ) (h : 123518395 * xprod = 2 * 63866880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 123518395 63866880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 31, 37] m=6: p=5 in T, 5 | 2D=136857600
example (xprod : ℕ) (h : 132036905 * xprod = 2 * 68428800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132036905 68428800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 29, 31, 37] m=6: p=5 in T, 5 | 2D=174182400
example (xprod : ℕ) (h : 166481315 * xprod = 2 * 87091200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 166481315 87091200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 23, 29] m=6: p=5 in T, 5 | 2D=85155840
example (xprod : ℕ) (h : 82944785 * xprod = 2 * 42577920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 82944785 42577920 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 23, 31] m=6: p=5 in T, 5 | 2D=91238400
example (xprod : ℕ) (h : 88665115 * xprod = 2 * 45619200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 88665115 45619200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 23, 37] m=6: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 105826105 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 105826105 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 29, 31] m=6: p=5 in T, 5 | 2D=116121600
example (xprod : ℕ) (h : 111795145 * xprod = 2 * 58060800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 111795145 58060800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 29, 37] m=6: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 133432915 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 133432915 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 31, 37] m=6: p=5 in T, 5 | 2D=149299200
example (xprod : ℕ) (h : 142635185 * xprod = 2 * 74649600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 142635185 74649600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 29, 31] m=6: p=5 in T, 5 | 2D=141926400
example (xprod : ℕ) (h : 135330965 * xprod = 2 * 70963200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 135330965 70963200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 29, 37] m=6: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 161524055 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 161524055 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 31, 37] m=6: p=5 in T, 5 | 2D=182476800
example (xprod : ℕ) (h : 172663645 * xprod = 2 * 91238400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 172663645 91238400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 29, 31, 37] m=6: p=5 in T, 5 | 2D=232243200
example (xprod : ℕ) (h : 217706335 * xprod = 2 * 116121600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 217706335 116121600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 29, 31] m=6: p=5 in T, 5 | 2D=159667200
example (xprod : ℕ) (h : 151252255 * xprod = 2 * 79833600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 151252255 79833600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 29, 37] m=6: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 180526885 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 180526885 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 31, 37] m=6: p=5 in T, 5 | 2D=205286400
example (xprod : ℕ) (h : 192977015 * xprod = 2 * 102643200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 192977015 102643200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 29, 31, 37] m=6: p=5 in T, 5 | 2D=261273600
example (xprod : ℕ) (h : 243318845 * xprod = 2 * 130636800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 243318845 130636800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 23, 29, 31, 37] m=6: p=5 in T, 5 | 2D=319334400
example (xprod : ℕ) (h : 294543865 * xprod = 2 * 159667200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 294543865 159667200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 23, 29] m=6: p=7 in T, 7 | 2D=102187008
example (xprod : ℕ) (h : 98025655 * xprod = 2 * 51093504 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 98025655 51093504 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 23, 31] m=6: p=5 in T, 5 | 2D=109486080
example (xprod : ℕ) (h : 104786045 * xprod = 2 * 54743040 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 104786045 54743040 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 29, 31] m=6: p=5 in T, 5 | 2D=139345920
example (xprod : ℕ) (h : 132121535 * xprod = 2 * 69672960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 132121535 69672960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 29, 37] m=6: p=7 in T, 7 | 2D=167215104
example (xprod : ℕ) (h : 157693445 * xprod = 2 * 83607552 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 157693445 83607552 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 31, 37] m=6: p=5 in T, 5 | 2D=179159040
example (xprod : ℕ) (h : 168568855 * xprod = 2 * 89579520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 168568855 89579520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 23, 29, 31] m=6: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 159936595 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 159936595 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 23, 29, 37] m=6: p=7 in T, 7 | 2D=204374016
example (xprod : ℕ) (h : 190892065 * xprod = 2 * 102187008 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 190892065 102187008 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 23, 31, 37] m=6: p=5 in T, 5 | 2D=218972160
example (xprod : ℕ) (h : 204057035 * xprod = 2 * 109486080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 204057035 109486080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 29, 31, 37] m=6: p=5 in T, 5 | 2D=278691840
example (xprod : ℕ) (h : 257289305 * xprod = 2 * 139345920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 257289305 139345920 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 23, 29, 31] m=6: p=5 in T, 5 | 2D=191600640
example (xprod : ℕ) (h : 178752665 * xprod = 2 * 95800320 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 178752665 95800320 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 23, 29, 37] m=6: p=7 in T, 7 | 2D=229920768
example (xprod : ℕ) (h : 213349955 * xprod = 2 * 114960384 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 213349955 114960384 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 23, 31, 37] m=6: p=5 in T, 5 | 2D=246343680
example (xprod : ℕ) (h : 228063745 * xprod = 2 * 123171840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 228063745 123171840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 29, 31, 37] m=6: p=5 in T, 5 | 2D=313528320
example (xprod : ℕ) (h : 287558635 * xprod = 2 * 156764160 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 287558635 156764160 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 23, 29, 31, 37] m=6: p=5 in T, 5 | 2D=383201280
example (xprod : ℕ) (h : 348097295 * xprod = 2 * 191600640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 348097295 191600640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 23, 29, 31] m=6: p=5 in T, 5 | 2D=255467520
example (xprod : ℕ) (h : 233753485 * xprod = 2 * 127733760 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 233753485 127733760 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 23, 29, 37] m=6: p=7 in T, 7 | 2D=306561024
example (xprod : ℕ) (h : 278996095 * xprod = 2 * 153280512 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 278996095 153280512 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 23, 31, 37] m=6: p=5 in T, 5 | 2D=328458240
example (xprod : ℕ) (h : 298237205 * xprod = 2 * 164229120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 298237205 164229120 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 29, 31, 37] m=6: p=5 in T, 5 | 2D=418037760
example (xprod : ℕ) (h : 376038215 * xprod = 2 * 209018880 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 376038215 209018880 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 23, 29, 31, 37] m=6: p=5 in T, 5 | 2D=510935040
example (xprod : ℕ) (h : 455204155 * xprod = 2 * 255467520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 455204155 255467520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 19, 23, 29, 31, 37] m=6: p=5 in T, 5 | 2D=574801920
example (xprod : ℕ) (h : 508757585 * xprod = 2 * 287400960 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 508757585 287400960 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 29] m=6: p=5 in T, 5 | 2D=170311680
example (xprod : ℕ) (h : 154040315 * xprod = 2 * 85155840 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 154040315 85155840 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 31] m=6: p=5 in T, 5 | 2D=182476800
example (xprod : ℕ) (h : 164663785 * xprod = 2 * 91238400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 164663785 91238400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 37] m=6: p=5 in T, 5 | 2D=218972160
example (xprod : ℕ) (h : 196534195 * xprod = 2 * 109486080 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 196534195 109486080 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 29, 31] m=6: p=5 in T, 5 | 2D=232243200
example (xprod : ℕ) (h : 207619555 * xprod = 2 * 116121600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 207619555 116121600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 29, 37] m=6: p=5 in T, 5 | 2D=278691840
example (xprod : ℕ) (h : 247803985 * xprod = 2 * 139345920 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 247803985 139345920 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 31, 37] m=6: p=5 in T, 5 | 2D=298598400
example (xprod : ℕ) (h : 264893915 * xprod = 2 * 149299200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 264893915 149299200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 29, 31] m=6: p=5 in T, 5 | 2D=283852800
example (xprod : ℕ) (h : 251328935 * xprod = 2 * 141926400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 251328935 141926400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 29, 37] m=6: p=5 in T, 5 | 2D=340623360
example (xprod : ℕ) (h : 299973245 * xprod = 2 * 170311680 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 299973245 170311680 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 31, 37] m=6: p=5 in T, 5 | 2D=364953600
example (xprod : ℕ) (h : 320661055 * xprod = 2 * 182476800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 320661055 182476800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 29, 31, 37] m=6: p=5 in T, 5 | 2D=464486400
example (xprod : ℕ) (h : 404311765 * xprod = 2 * 232243200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 404311765 232243200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 29, 31] m=6: p=5 in T, 5 | 2D=319334400
example (xprod : ℕ) (h : 280897045 * xprod = 2 * 159667200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 280897045 159667200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 29, 37] m=6: p=5 in T, 5 | 2D=383201280
example (xprod : ℕ) (h : 335264215 * xprod = 2 * 191600640 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 335264215 191600640 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 31, 37] m=6: p=5 in T, 5 | 2D=410572800
example (xprod : ℕ) (h : 358385885 * xprod = 2 * 205286400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 358385885 205286400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 29, 31, 37] m=6: p=5 in T, 5 | 2D=522547200
example (xprod : ℕ) (h : 451877855 * xprod = 2 * 261273600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 451877855 261273600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 17, 19, 23, 29, 31] m=6: p=5 in T, 5 | 2D=425779200
example (xprod : ℕ) (h : 367326905 * xprod = 2 * 212889600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 367326905 212889600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 13, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=3832012800
example (xprod : ℕ) (h : 3829070245 * xprod = 2 * 1916006400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3829070245 1916006400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 23, 31, 37] m=5: p=5 in T, 5 | 2D=3284582400
example (xprod : ℕ) (h : 3280609255 * xprod = 2 * 1642291200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3280609255 1642291200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 19, 29, 31, 37] m=5: p=5 in T, 5 | 2D=4180377600
example (xprod : ℕ) (h : 4136420365 * xprod = 2 * 2090188800 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4136420365 2090188800 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 17, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=5109350400
example (xprod : ℕ) (h : 5007245705 * xprod = 2 * 2554675200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5007245705 2554675200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 11, 19, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=5748019200
example (xprod : ℕ) (h : 5596333435 * xprod = 2 * 2874009600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5596333435 2874009600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 23, 29, 31] m=5: p=5 in T, 5 | 2D=3065610240
example (xprod : ℕ) (h : 3038795305 * xprod = 2 * 1532805120 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3038795305 1532805120 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 23, 29, 37] m=5: p=7 in T, 7 | 2D=3678732288
example (xprod : ℕ) (h : 3626949235 * xprod = 2 * 1839366144 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3626949235 1839366144 7 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 23, 31, 37] m=5: p=5 in T, 5 | 2D=3941498880
example (xprod : ℕ) (h : 3877083665 * xprod = 2 * 1970749440 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 3877083665 1970749440 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 19, 29, 31, 37] m=5: p=5 in T, 5 | 2D=5016453120
example (xprod : ℕ) (h : 4888496795 * xprod = 2 * 2508226560 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4888496795 2508226560 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 17, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=6131220480
example (xprod : ℕ) (h : 5917654015 * xprod = 2 * 3065610240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5917654015 3065610240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 13, 19, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=6897623040
example (xprod : ℕ) (h : 6613848605 * xprod = 2 * 3448811520 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6613848605 3448811520 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 7, 17, 19, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=9196830720
example (xprod : ℕ) (h : 8648878945 * xprod = 2 * 4598415360 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 8648878945 4598415360 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 29, 31] m=5: p=5 in T, 5 | 2D=5109350400
example (xprod : ℕ) (h : 4775249765 * xprod = 2 * 2554675200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 4775249765 2554675200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 29, 37] m=5: p=5 in T, 5 | 2D=6131220480
example (xprod : ℕ) (h : 5699491655 * xprod = 2 * 3065610240 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 5699491655 3065610240 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 31, 37] m=5: p=5 in T, 5 | 2D=6569164800
example (xprod : ℕ) (h : 6092560045 * xprod = 2 * 3284582400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 6092560045 3284582400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 29, 31, 37] m=5: p=5 in T, 5 | 2D=8360755200
example (xprod : ℕ) (h : 7681923535 * xprod = 2 * 4180377600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 7681923535 4180377600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=10218700800
example (xprod : ℕ) (h : 9299170595 * xprod = 2 * 5109350400 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 9299170595 5109350400 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 19, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=11496038400
example (xprod : ℕ) (h : 10393190665 * xprod = 2 * 5748019200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 10393190665 5748019200 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 17, 19, 23, 29, 31, 37] m=5: p=5 in T, 5 | 2D=15328051200
example (xprod : ℕ) (h : 13591095485 * xprod = 2 * 7664025600 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 13591095485 7664025600 5 xprod (by decide) (by decide) (by decide) h

-- omega=13 T=[5, 11, 13, 17, 19, 23, 29, 31, 37] m=4: p=5 in T, 5 | 2D=183936614400
example (xprod : ℕ) (h : 176684241305 * xprod = 2 * 91968307200 * (xprod - 1) + 1) : False :=
  bandC_death_pair_kill 176684241305 91968307200 5 xprod (by decide) (by decide) (by decide) h

-- cap-dead omega=10 T=[5, 7, 13, 17, 19] m=5 level=1: x=41 already fails the monotone cap
example : ¬ (41^1 * 43^4 * 146965 > 40^1 * 42^4 * 165888) := by decide

-- cap-dead omega=11 T=[5, 7, 13, 17, 37] m=6 level=1: x=41 already fails the monotone cap
example : ¬ (41^1 * 43^5 * 286195 > 40^1 * 42^5 * 331776) := by decide

-- cap-dead omega=12 T=[5, 7, 13, 23] m=8 level=1: x=41 already fails the monotone cap
example : ¬ (41^1 * 43^7 * 10465 > 40^1 * 42^7 * 12672) := by decide

-- cap-dead omega=13 T=[5, 7, 19, 23] m=9 level=1: x=41 already fails the monotone cap
example : ¬ (41^1 * 43^8 * 15295 > 40^1 * 42^8 * 19008) := by decide

-- cap-dead omega=13 T=[5, 7, 19, 23, 37] m=8 level=1: x=41 already fails the monotone cap
example : ¬ (41^1 * 43^7 * 565915 > 40^1 * 42^7 * 684288) := by decide

