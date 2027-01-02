import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R14
import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R15

/-!
# Leaf for step oeis-a014197.R1.H2.R1.H2: gated world (rewired to R14, t407)

Credit: @El-Mallakh.

STATUS (t407): rewired onto kernel-verified reduction #14
(reductions/oeis-a014197.R1.H2.R1.H2.R14.lean, t406+t407, RC=0
zero-sorry zero-warning): the 13^4-WORLD COLLAPSE. Given 13^4 | x and
4 | x (deep134_split, 20 branches), either x lands in one of the five
residual corners resid134 (R1 13183^2 | x; R2 13183||x, 7|x, 79|x;
R3 9||x, 7|x, (49|x or 37|x); R4 27||x, 19|x; R5 (13^6|x or
(13^5|x and 342733|x)), (3-never or 81|x), 13183-never), or a partner
exists via one of ten unitary swaps (the doubling swap D, C0e4
13^4<->3*13183, C0e5/C4e5 13^5<->342733, C4e4 13^4<->2*13183, C1
3-freeze, C2 7<->9, C2b 63<->37, C3 19<->27, K1 13^e*13183<->
7*13^(e+3) or 79*13^(e+2)); the neg4|x world closes by doubling_partner.
The new gate HthirteenDeep7p replaces the bare 13^4 disjunct by
(13^4 | x, 4 | x, resid134 x); the remaining gap is exactly the five
residual corners.

STATUS (t405): rewired onto kernel-verified reduction #13
(reductions/oeis-a014197.R1.H2.R1.H2.R13.lean, t405), the R4' 7-SPLIT +
the R2corner kill: the residual R2corner [4∣x, ¬3∣x, 49∣x] closes
UNIFORMLY in k = v7(x) via the NEW family
phi(2^a·7^k·13³·157) = phi(2^(a-1)·3·7^k·13³·157) (the twin's 3 is the
world-never-prime). R4' splits on 7∣x: the 7-free half closes via
F3 (c=1) and the UNIFIED F11 (a >= 2, c >= 2 - absorbs G6/F10a/F10b);
the 7|x half folds g = v7(x) into B and closes via G8 (e=1), G9 (the
S1-core lift phi(13²) = phi(157), the whole e=2 world), and G7 (e=3,
a >= 3, c >= 2) - except the honest residual R4'' = [7∣x, 13³∣x,
(¬8∣x ∨ ¬9∣x)] corner where every safe-prime twin is dead (19/37 are
not world-excluded, so they may divide the cofactor C; 157/24337 poison
the 13-exponent). The stub drops from TEN disjuncts to NINE
(HthirteenDeep7). R3corner is unchanged (the (v2=2, v3>=3) corner is
safe-prime-dead: the t405 G4/G5 twins use 19/37, the same
discipline failure that parked R1').

STATUS (t404): rewired onto kernel-verified reduction #12
(reductions/oeis-a014197.R1.H2.R1.H2.R12.lean, t404), the PARITY
SHRINK + corner kills: R11's residuals R5/R6 both carried `¬ 4 ∣ x`,
and partner_double/partner_half close EVERY ¬4∣x world by a parity
case split - so R5/R6 vanish and the stub drops from twelve disjuncts
to TEN (HthirteenDeep6). The R2 gate-residual splits: the 3∣x half
closes for every c via the NEW unitary family
φ(2^a·3^c·13³·157) = φ(2^(a+2)·3^(c+1)·13⁴) (a ≥ 2, c ≥ 1), and the
7-only half closes for 7∣∣x via φ(2^a·7·13³·157) =
φ(2^(a-1)·157·24337); the R3 residual sharpens to the single
(v2 = 2, v3 ≥ 3) corner via the 2-adic swaps φ(2^a·3) = φ(2^(a+1)),
φ(2²·3²) = φ(13), φ(2^a·3^c) = φ(2^(a-2)·13·3^(c-1)). R1/R4 sharpen
with `∧ 4 ∣ x`. The ten residuals: old six + R1' + R2corner[4∣x,
¬3∣x, 49∣x] + R3corner[¬8∣x, 27∣x] + R4'.

STATUS (t403): rewired onto kernel-verified reduction #11
(reductions/oeis-a014197.R1.H2.R1.H2.R11.lean, t403), which crushes
the bare 2029^2-world of HthirteenDeep4 into a FULL case tree. The
key structural realisation: the leaf stubs are BARE (no 1806^2 /
8-never hypotheses), so the t401-banked {3, 7}-gated twin
phi(3*7*13^4) = phi(13^3*157) is USABLE here. Nine kernelized
closures (all lift by a common phi(2029^m) factor, m =
padicValNat 2029 x):
  S1/S10: phi(13^2) = phi(157) = 156 (unconditional on their worlds);
  S2: phi(13*157) = phi(1873) = 1872 (gate 1873 never | x);
  S3: phi(13^2*157) = phi(24337) = 24336 (gate 24337 never | x);
  S4: phi(13^3*157) = phi(3*7*13^4) = 316368 (gates 3, 7 never | x);
  S9: phi(13) = phi(21) = 12 (gates 3, 7 never | x);
  S6/S7: phi(2m) = phi(m) odd (y = 2x / y = x/2, unconditional);
  S8: phi(3*2^(a-1)) = phi(2^a), a >= 2 (gate 3 never | x).
A Python routing simulation over the full flag grid verifies every
2029^2-world routes to a closure or a residual: 126 of 192 worlds
close (65.6%). The open stub is upgraded from the seven-disjunct
HthirteenDeep4 to the twelve-disjunct HthirteenDeep5 (old six +
the six honest residuals R1-R6 of the 2029^2-world).

STATUS (t402): rewired onto kernel-verified reduction #10
(reductions/oeis-a014197.R1.H2.R1.H2.R10.lean, t402), which adds the
NEW unitary phi-twin swap SWAP-1873 (phi(13^5*1873*342733) =
phi(2029*13^3*157*342733) = 219894898998528), closing the world
[2029 || x, 13^3 || x, 157 || x, 342733 || x, 1873 never | x] with NO
24337 hypothesis (any 24337-power of x stays in the cofactor C and is
harmless; the base deliberately excludes 24337). t402 probes also
establish (exhaustively, fixed controlled-set DFS + full single-gate
scan over every prime q with q-1 | phi(base)) that the 1873 | x worlds
are swap-blocked at the controlled level - the forced-gate chase does
not terminate usefully - so they are parked as the new honest residual
disjunct [2029 || x, 13^3 || x, 1873 | x]. The open stub is upgraded
from the five-disjunct HthirteenDeep3 to the seven-disjunct
HthirteenDeep4 (the old bare corner splits into the 157^2-corner,
the 342733^2-corner, and the 1873 residual).

STATUS (t401): rewired onto kernel-verified reduction #9
(reductions/oeis-a014197.R1.H2.R1.H2.R9.lean, t401), which adds THREE new
unitary phi-twin swaps on the 2029-world (2029 | x, 13^3 | x):
  * SWAP-157cu: phi(157*13^4) = phi(2029*13^3) = 4112784 (banked t400);
  * SWAP-342733 (NEW): phi(13*342733) = phi(2029*13^3) = 4112784;
  * SWAP-24337 (NEW): phi(13^4*24337*342733) =
    phi(2029*13^3*157*342733) = 219894898998528 (core twin
    phi(2029*13^3*157) = phi(13^4*24337) = 641594304).
The 2029-world closes THREE of its four sub-cases; the honest residual
HthirteenDeep3 carries the 2029^2 world (new), the unchanged 13^4 /
24337 / 157^2 worlds, and the (157 | x, 342733 | x) corner where every
unitary twin has a gate prime outside the controlled set (min-gate twin
13^5*1873*24337, gate {1873}). The open stub is upgraded from the
four-disjunct HthirteenDeep2 to the five-disjunct HthirteenDeep3.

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

/-- OPEN (R15 desk step HthirteenDeep8, t410): the gate after the R1-corner
refinement - the bare 13183^2 | x corner of resid134 is replaced by
residR1free, the honest residual after ALL kernel kills (q3=381790938283
family-A j=3, q4=4963282197667 family-A j=4, r3=347556613 family-A' via
kdeep). r1_corner (R15, kernel-proven RC=0) shows 13^4|x, 4|x, 13183^2|x,
NOT residR1free x forces a phi-twin partner, so the only open R1 worlds are
exactly residR1free. Remaining gap: residR1free (k=2 with q3|x and the
(e=4 -> r3|x)/(e>=5 -> q4|x) guards; k>=3 with e>=5 or r3|x) plus R2-R5 of
resid134 and the eight untouched 2029/24337/157 disjuncts. -/
lemma thirteen_deep8_world :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R15.HthirteenDeep8 := by
  sorry

theorem OMA.solution : OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  OMA.R_oeis_a014197_R1_H2_R1_H2_R8.main8 deep4_world
    (OMA.R_oeis_a014197_R1_H2_R1_H2_R11.thirteen8_of_deep5
      (OMA.R_oeis_a014197_R1_H2_R1_H2_R12.shrink
        (OMA.R_oeis_a014197_R1_H2_R1_H2_R13.shrink13
          (OMA.R_oeis_a014197_R1_H2_R1_H2_R14.shrink14
            (OMA.R_oeis_a014197_R1_H2_R1_H2_R15.shrink15
              thirteen_deep8_world)))))

end OMA.R_oeis_a014197_R1_H2_R1_H2
