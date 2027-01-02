import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R8

/-!
# Leaf for step oeis-a014197.R1.H2.R1.H2: gated world (rewired to R8, t400)

Credit: @El-Mallakh.

STATUS (t400): rewired onto kernel-verified reduction #8
(reductions/oeis-a014197.R1.H2.R1.H2.R8.lean, t400), which adds the NEW
unitary phi-twin swap SWAP-163sq (phi(27*19*163^2) = phi(3^4*7*163^2) =
8555544; core twin phi(513) = phi(567) = 324), killing the region
27^exact 19^exact 163^2 (7-never, 163^3-never) inside Hdeep3's second
disjunct. The open stub is now the six-disjunct Hdeep4; t400 analysis
also shows the 52489 corner is structurally swap-blocked at the
exact-multiplicity level (2-exponent obstruction) and the 157^2 world of
HthirteenDeep2 is parity-dead (phi^-1(24492) has no odd twin).

STATUS (t399): rewired onto kernel-verified reduction #7
(reductions/oeis-a014197.R1.H2.R1.H2.R7.lean, t399), which adds the NEW
unitary phi-twin swap SWAP-52489 (83619 = 27*19*163 and prime 52489 share
phi = 52488) and WIRES the banked SWAP-9237, shrinking Hdeep2 to the
four-disjunct Hdeep3:
  81 | x, or (27 and 19 and 163 and (163^2 or 52489)) | x,
  or (27 and 361 and (19^3 or 3079)) | x, or 343 | x.
T399 negative results (exhaustive inverse-totient enumeration, corrected
stack DFS): the v_19 >= 3 world (phi^-1(116964) = {185193, 370386}) and
the 3079-prime world (phi^-1(3078) = {3079, 6158}) have NO odd phi-twins -
both remaining pieces of the third disjunct are swap-dead at the base.

STATUS (t398): rewired onto kernel-verified reduction #6
(reductions/oeis-a014197.R1.H2.R1.H2.R6.lean, t398), which adds SWAP-19
(phi(27) = 18, q = 19 prime) and the first UNITARY phi-twin swaps
(489 = 3*163 vs B = 513; 9237 = 3*3079 vs B = 9747, banked) on top of R5,
shrinking R3's Hdeep (27 | x or 343 | x) to the four-disjunct bare
Hdeep2: 81 | x, or (27 and 19 and 163) | x, or (27 and 361) | x,
or 343 | x.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared -> partner y != x with phi(y) = phi(x).
(Carmichael's totient conjecture.)

STATUS (t397): rewired onto kernel-verified reduction #5
(reductions/oeis-a014197.R1.H2.R1.H2.R5.lean, t397), which adds SWAP-5
(B = 157*169 = 26533, phi = 24336, q = 24337 prime) on top of R4 and
shrinks the 13-world residual to the four-disjunct HthirteenDeep2:
13^4 | x, or (2029 | x and 13^3 | x), or 24337 | x, or 157^2 | x.

Status history (t396): rewired onto kernel-verified reduction #4
(reductions/oeis-a014197.R1.H2.R1.H2.R4.lean, t396, RC=0, zero sorry), which
supersedes reduction #3's Hthirteen via SWAP-3/SWAP-4 (phi 169 = 156,
q = 157 prime; phi 2197 = 2028, q = 2029 prime): every x with 13^2 || x or
13^3 || x has a partner unless 157 | x resp. 2029 | x, so the whole
13-world collapses to the single bare residual HthirteenDeep
(157 | x or 2029 | x or 13^4 | x -> partner), with NO 37/53 branch
structure and no gate hypotheses at all.

Status history (t395): rewired onto kernel-verified reduction #3
(reductions/oeis-a014197.R1.H2.R1.H2.R3.lean, t394, RC=0, zero sorry), which
supersedes the t387 wiring wholesale:

* the t387 910224 swap (1764 * 43^a k <-> 127 * 173 * 43^(a-1) k) and all
  its 127/173/43 machinery are RETIRED - R3's SWAP-1 (phi 36 = phi 13 = 12,
  y = 13 * (x/36)) closes the old 127/173-gated world with no gate-prime
  conditions at all, kernel-proven as swap1_partner in R3;
* R3's SWAP-2 (phi 4*9*13^2 = phi 2*37*53 = 1872) kills the first layer of
  the 13-world, kernel-proven as swap2_partner in R3;
* what remained open after R3 were the two residual worlds: Hdeep
  (27 | x or 343 | x, carried unchanged since R2) and Hthirteen (13 | x
  with 13^3 | x, or 37 | x, or 53 | x). R4 has now crushed Hthirteen down
  to HthirteenDeep below; Hdeep is the other open world.

The two sorry stubs below are literally R4's Hdeep and HthirteenDeep.
Do NOT submit this leaf until both are closed; the wire itself is done and
kernel-checked in R4.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2

/-- OPEN (R8 desk step Hdeep4): the six-disjunct bare residual after
SWAP-163sq. Statement matches
OMA.R_oeis_a014197_R1_H2_R1_H2_R8.Hdeep4 exactly: no 1806^2, no 8-never,
no gate. -/
lemma deep4_world (x : ℕ) (hx : 0 < x)
    (h : 81 ∣ x
      ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x ∧ ¬ 361 ∣ x ∧ 163 ^ 3 ∣ x
      ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x ∧ ¬ 361 ∣ x ∧ 163 ^ 2 ∣ x ∧ 7 ∣ x
      ∨ 27 ∣ x ∧ 19 ∣ x ∧ 163 ∣ x ∧ 52489 ∣ x
      ∨ 27 ∣ x ∧ 361 ∣ x ∧ (19 ^ 3 ∣ x ∨ 3079 ∣ x)
      ∨ 343 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  sorry

/-- OPEN (R5 desk step HthirteenDeep2): the four-disjunct bare residual after
SWAP-3/4/5. Statement matches
OMA.R_oeis_a014197_R1_H2_R1_H2_R5.HthirteenDeep2 exactly: no 1806^2,
no 8-never, no gate, no 37/53 branches. -/
lemma thirteen_deep2_world (x : ℕ) (hx : 0 < x)
    (h : 13 ^ 4 ∣ x ∨ 2029 ∣ x ∧ 13 ^ 3 ∣ x ∨ 24337 ∣ x ∨ 157 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  sorry

theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  OMA.R_oeis_a014197_R1_H2_R1_H2_R8.main8 deep4_world thirteen_deep2_world

end OMA.R_oeis_a014197_R1_H2_R1_H2
