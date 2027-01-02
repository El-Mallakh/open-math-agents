import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R3

/-!
# Leaf for step oeis-a014197.R1.H2.R1.H2: gated world (rewired to R3, t395)

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared -> partner y != x with phi(y) = phi(x).
(Carmichael's totient conjecture.)

STATUS (t395): this leaf is rewired onto the kernel-verified reduction #3
(reductions/oeis-a014197.R1.H2.R1.H2.R3.lean, t394, RC=0, zero sorry), which
supersedes the t387 wiring wholesale:

* the t387 910224 swap (1764 * 43^a k <-> 127 * 173 * 43^(a-1) k) and all
  its 127/173/43 machinery are RETIRED - R3's SWAP-1 (phi 36 = phi 13 = 12,
  y = 13 * (x/36)) closes the old 127/173-gated world with no gate-prime
  conditions at all, kernel-proven as swap1_partner in R3;
* R3's SWAP-2 (phi 4*9*13^2 = phi 2*37*53 = 1872) kills the first layer of
  the 13-world, kernel-proven as swap2_partner in R3;
* what remains open are exactly the two residual worlds R3.main takes as
  hypotheses: Hdeep (27 | x or 343 | x, carried unchanged since R2) and the
  NEW Hthirteen (13 | x with 13^3 | x, or 37 | x, or 53 | x).

The two sorry stubs below are literally R3's Hdeep and Hthirteen. Do NOT
submit this leaf until both are closed; the wire itself is done and
kernel-checked in R3.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2

/-- OPEN (R3 desk step Hdeep): the deep world - 27 | x or 343 | x.
Statement matches OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep exactly. -/
lemma deep_world (x : ℕ) (hx : 0 < x) (hd : 1806 ^ 2 ∣ x) (h8 : ¬ 8 ∣ x)
    (h : 27 ∣ x ∨ 343 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  sorry

/-- OPEN (R3 desk step Hthirteen): the 13-gated residual world. Statement
matches OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hthirteen exactly. -/
lemma thirteen_world (x : ℕ) (hx : 0 < x) (hd : 1806 ^ 2 ∣ x) (h8 : ¬ 8 ∣ x)
    (h27 : ¬ 27 ∣ x) (h343 : ¬ 343 ∣ x)
    (hgate : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ x → p ^ 2 ∣ x)
    (h13 : 13 ∣ x) (h : 13 ^ 3 ∣ x ∨ 37 ∣ x ∨ 53 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  sorry

theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  OMA.R_oeis_a014197_R1_H2_R1_H2_R3.main deep_world thirteen_world

end OMA.R_oeis_a014197_R1_H2_R1_H2
