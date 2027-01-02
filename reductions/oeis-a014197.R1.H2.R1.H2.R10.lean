import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R9
import Mathlib

/-!
# R10 for step oeis-a014197.R1.H2.R1.H2 (t402): SWAP-1873 closes the
[2029 || x, 13^3 || x, 157 || x, 342733 || x, 1873 never | x] world;
the 1873 | x worlds are the honest residual (forced-gate chase,
exhaustively blocked).

Credit: @El-Mallakh.

NEW unitary phi-twin (exhaustive inverse-totient enumeration,
.oma/scratch/t402_probe.py; every candidate gate prime q with q-1 |
phi(base) scanned via a fixed controlled-set DFS):

  phi(13^5 * 1873 * 342733) = phi(2029 * 13^3 * 157 * 342733)
                            = 219894898998528

Base B = B4 = 2029 * 13^3 * 157 * 342733 = 239865439891753, twin
T = 13^5 * 1873 * 342733 = 238347423339337. T's primes are
{13, 1873, 342733}; every one except 1873 is provably C-free in the
wiring world [2029 || x, 13^3 || x, 157 || x, 342733 || x]
(C = x / B), so the swap needs the single extra hypothesis 1873
never | x. KEY DESIGN POINT: the base deliberately EXCLUDES 24337 -
any 24337-power of x stays inside C and is harmless, because
swap_general only needs Coprime B C and Coprime T C plus the phi
identity; phi(B * C) = phi(B) * phi(C) and phi(T * C) = phi(T) *
phi(C) then agree. (An earlier B5-based draft wrongly required
Coprime (B4 * 24337) C, which 24337^2 | x would break.)

WHAT t402 PROBES ESTABLISH (all re-runnable in t402_probe.py):
* The 1873 | x worlds are swap-blocked at the controlled level: for
  bases B4 * 1873^e (e = 1, 2, 3, 4) and B5 * 1873^e (e = 1, 2, 3;
  B5 = B4 * 24337) there are ZERO odd twins with primes inside the
  controlled set (DFS over the controlled primes; an earlier DFS
  variant had an accumulation bug - fixed and sanity-checked against
  phi(27) = 18).
* Single-gate scan: every prime q with q - 1 | phi(base) was tried
  as the sole gate prime (233 candidates for the e = 1 world).
  Only huge gates (>= 6055575553) appear. The gate chase does not
  terminate usefully; the 1873 | x region is parked as an honest
  residual disjunct.
* The other gate-{1873} twins of phi(B4) (13^7*1873*2029,
  13^8*157*1873) also work but are redundant; 13^5*1873*342733 is
  the one kernelized here.

RESIDUAL after R10 (HthirteenDeep4, seven disjuncts): the 2029^2
world, the 13^4 / 24337 / 157^2 worlds (unchanged), the 157^2-and-
342733 corner, the 342733^2 corner, and the NEW honest residual
[2029 || x, 13^3 || x, 1873 | x] (1873-multiplicity unrestricted).
-/ 

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R10

open OMA.R_oeis_a014197_R1_H2_R1_H2_R9

/-- phi(1873) = 1872 (1873 prime, NEW t402). NOTE: `by decide` hits
max recursion depth on totient 1873 (r1 error class); use the
prime rule instead. -/
lemma phi1873 : Nat.totient 1873 = 1872 := by
  rw [Nat.totient_prime (by norm_num : Nat.Prime 1873)]

/-- phi(13^5) = 13^4 * 12 = 342732 (prime-power rule). -/
lemma phi135 : Nat.totient (13 ^ 5) = 342732 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 13)
    (by norm_num : 0 < 5)]
  norm_num

/-- phi(13^5 * 1873) = 342732 * 1872 = 641594304. -/
lemma phi135_1873 : Nat.totient (13 ^ 5 * 1873) = 641594304 := by
  have hc : Nat.Coprime (13 ^ 5) 1873 :=
    (by norm_num : Nat.Prime 1873).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (1873 : ℕ) ∣ 13 ^ 5)
  rw [show (13 ^ 5 * 1873 : ℕ) = 13 ^ 5 * 1873 from rfl,
    Nat.totient_mul hc, phi135, phi1873]

/-- TWIN (NEW t402), partner side: phi(13^5 * 1873 * 342733)
= 641594304 * 342732 = 219894898998528. -/
lemma phiT135_1873_342733 :
    Nat.totient (13 ^ 5 * 1873 * 342733) = 219894898998528 := by
  have hc : Nat.Coprime (13 ^ 5 * 1873) 342733 := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨(by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (342733 : ℕ) ∣ 13 ^ 5),
      (by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (342733 : ℕ) ∣ 1873)⟩
  rw [show (13 ^ 5 * 1873 * 342733 : ℕ)
      = 13 ^ 5 * 1873 * 342733 from rfl,
    Nat.totient_mul hc, phi135_1873, phi342733]

/-- SWAP-1873 PARTNER (TWIN NEW t402): the world
[2029 || x, 13^3 || x, 157 || x, 342733 || x, 1873 never | x] has the
partner y = 13^5 * 1873 * 342733 * (x / (2029 * 13^3 * 157 * 342733)),
via phi(13^5 * 1873 * 342733) = phi(2029 * 13^3 * 157 * 342733) =
219894898998528. No 24337 hypothesis: any 24337-power of x stays in
C and is harmless (the base excludes 24337; the twin avoids it too).
Also covers the 24337-never world (R9's swap24337_partner remains
available but is no longer needed on this branch). -/
lemma swap1873_partner (x : ℕ) (hx : 0 < x) (h2029 : 2029 ∣ x)
    (h2029cu : ¬ 2029 ^ 2 ∣ x) (h13cu : 13 ^ 3 ∣ x) (h13qu : ¬ 13 ^ 4 ∣ x)
    (h157 : 157 ∣ x) (h157cu : ¬ 157 ^ 2 ∣ x) (h342733 : 342733 ∣ x)
    (h342733cu : ¬ 342733 ^ 2 ∣ x) (h1873 : ¬ 1873 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  -- base B = 2029 * 13^3 * 157 * 342733 divides x (unitary chain)
  have hc2029_13 : Nat.Coprime 2029 (13 ^ 3) :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (2029 : ℕ) ∣ 13 ^ 3)
  have h2029_13cu : (2029 * 13 ^ 3 : ℕ) ∣ x :=
    hc2029_13.mul_dvd_of_dvd_of_dvd h2029 h13cu
  have hc157 : Nat.Coprime 157 (2029 * 13 ^ 3) :=
    ((by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (157 : ℕ) ∣ 2029 * 13 ^ 3)).symm
  have h157B : (2029 * 13 ^ 3 * 157 : ℕ) ∣ x :=
    hc157.mul_dvd_of_dvd_of_dvd h157 h2029_13cu
  have hc342733 : Nat.Coprime 342733 (2029 * 13 ^ 3 * 157) :=
    ((by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (342733 : ℕ) ∣ 2029 * 13 ^ 3 * 157)).symm
  have hB : (2029 * 13 ^ 3 * 157 * 342733 : ℕ) ∣ x :=
    hc342733.mul_dvd_of_dvd_of_dvd h342733 h157B
  obtain ⟨C, hxC⟩ := hB
  -- C-freeness (witness = x / (modulus * u), computed symbolically)
  have h13C : ¬ 13 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h13qu ⟨2029 * 157 * 342733 * u,
      by rw [hxC, hu]; ring⟩
  have h157C : ¬ 157 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h157cu ⟨2029 * 13 ^ 3 * 342733 * u,
      by rw [hxC, hu]; ring⟩
  have h342733C : ¬ 342733 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h342733cu ⟨2029 * 13 ^ 3 * 157 * u,
      by rw [hxC, hu]; ring⟩
  have h2029C : ¬ 2029 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h2029cu ⟨13 ^ 3 * 157 * 342733 * u,
      by rw [hxC, hu]; ring⟩
  have h1873C : ¬ 1873 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h1873 ⟨2029 * 13 ^ 3 * 157 * 342733 * u,
      by rw [hxC, hu]; ring⟩
  -- coprimality chains
  have c13 : Nat.Coprime 13 C :=
    (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr h13C
  have c13qu : Nat.Coprime (13 ^ 5) C := c13.pow_left 5
  have c157 : Nat.Coprime 157 C :=
    (by norm_num : Nat.Prime 157).coprime_iff_not_dvd.mpr h157C
  have c1873 : Nat.Coprime 1873 C :=
    (by norm_num : Nat.Prime 1873).coprime_iff_not_dvd.mpr h1873C
  have c2029 : Nat.Coprime 2029 C :=
    (by norm_num : Nat.Prime 2029).coprime_iff_not_dvd.mpr h2029C
  have c342733 : Nat.Coprime 342733 C :=
    (by norm_num : Nat.Prime 342733).coprime_iff_not_dvd.mpr h342733C
  have hc : Nat.Coprime (2029 * 13 ^ 3 * 157 * 342733) C :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.mul_left c2029 (c13.pow_left 3)) c157)
      c342733
  have hc' : Nat.Coprime (13 ^ 5 * 1873 * 342733) C :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left c13qu c1873) c342733
  have hphi : Nat.totient (2029 * 13 ^ 3 * 157 * 342733)
      = Nat.totient (13 ^ 5 * 1873 * 342733) := by
    rw [phi2029_13cu_157_342733, phiT135_1873_342733]
  exact OMA.R_oeis_a014197_R1_H2_R1_H2_R6.swap_general
    x (2029 * 13 ^ 3 * 157 * 342733) (13 ^ 5 * 1873 * 342733) C hxC hx
    hc hc' hphi (by norm_num)

/-- HthirteenDeep4: the seven-disjunct residual after SWAP-1873. The
fifth disjunct is the 157^2-and-342733 corner, the sixth the 342733^2
corner, the seventh the NEW honest residual [2029 || x, 13^3 || x,
1873 | x] (1873-multiplicity unrestricted - the forced-gate chase is
exhaustively blocked at the controlled level, t402 probes). -/
def HthirteenDeep4 : Prop :=
  ∀ x : ℕ, 0 < x →
    (2029 ^ 2 ∣ x
     ∨ 13 ^ 4 ∣ x
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ^ 2 ∣ x ∧ 342733 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 342733 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 1873 ∣ x) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- THE WIRE: HthirteenDeep4 implies R5's HthirteenDeep2. Disjuncts
one to four of HthirteenDeep2 feed HthirteenDeep4 directly (13^4,
24337, 157^2). The second disjunct (2029 | x and 13^3 | x) is
case-split: 13^4 | x routes to the second disjunct of HthirteenDeep4;
otherwise 13^3 is exact, and:
  * 2029^2 | x -> HthirteenDeep4 first disjunct;
  * 2029 || x, 157 never | x -> R9's SWAP-157cu;
  * 2029 || x, 157 | x, 342733 never | x -> R9's SWAP-342733;
  * 2029 || x, 157 | x, 157^2 | x -> HthirteenDeep4 fifth disjunct;
  * 2029 || x, 157 | x, 157^2 never, 342733^2 | x -> HthirteenDeep4
    sixth disjunct;
  * 2029 || x, 157 || x, 342733 || x, 1873 never | x -> R10's
    SWAP-1873 (NEW; no 24337 split needed - the 24337-power of x
    stays in C either way, so this also covers the 24337-never world
    that R9's swap24337_partner used to close);
  * 2029 || x, 157 || x, 342733 || x, 1873 | x -> HthirteenDeep4
    seventh disjunct. -/
theorem thirteen7_of_deep4 (h : HthirteenDeep4) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 := by
  intro x hx hd
  rcases hd with h13qu | h2029h13cu | h24337 | h157sq
  · exact h x hx (Or.inr (Or.inl h13qu))
  · obtain ⟨h2029, h13cu⟩ := h2029h13cu
    by_cases h13qu' : 13 ^ 4 ∣ x
    · exact h x hx (Or.inr (Or.inl h13qu'))
    · by_cases h2029cu : 2029 ^ 2 ∣ x
      · exact h x hx (Or.inl h2029cu)
      · by_cases h157 : 157 ∣ x
        · by_cases h342733 : 342733 ∣ x
          · by_cases h157cu : 157 ^ 2 ∣ x
            · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h2029, h2029cu, h13cu, h13qu', h157cu, h342733⟩)))))
            · by_cases h342733cu : 342733 ^ 2 ∣ x
              · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨h2029, h2029cu, h13cu, h13qu', h342733cu⟩))))))
              · by_cases h1873 : 1873 ∣ x
                · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨h2029, h2029cu, h13cu, h13qu', h1873⟩))))))
                · exact swap1873_partner x hx h2029 h2029cu h13cu h13qu'
                    h157 h157cu h342733 h342733cu h1873
          · exact swap342733_partner x hx h2029 h2029cu h13cu h13qu' h342733
        · exact swap157cu_partner x hx h2029 h2029cu h13cu h13qu' h157
  · exact h x hx (Or.inr (Or.inr (Or.inl h24337)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl h157sq))))

/-- The wire: HthirteenDeep4 upgrades R5's HthirteenDeep2 (via
thirteen7_of_deep4), which R5.main feeds together with R3's Hdeep into
the parent H2. -/
theorem main10 : HthirteenDeep4 →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h4 hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R5.main
      hdeep (thirteen7_of_deep4 h4)

end OMA.R_oeis_a014197_R1_H2_R1_H2_R10
