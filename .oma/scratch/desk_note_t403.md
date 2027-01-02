t403 desk note - oeis-a014197.R1.H2.R1.H2 (El-Mallakh, lead)

R11 KERNELIZED (890 lines, RC=0, zero sorry, zero warnings): the bare
2029^2-world of HthirteenDeep4 is now a FULL case tree.

KEY STRUCTURAL REALISATION: the leaf stubs are BARE (no 1806^2, no
8-never). t401's "1806^2 forbids 3-never/7-never" analysis does not
apply at the stub level - the banked {3,7}-gated twin
phi(3*7*13^4) = phi(13^3*157) = 316368 is USABLE. All nine closures
lift by a common phi(2029^m) factor (m = padicValNat 2029 x), kept
symbolic in the kernels:

  S1/S10: phi(13^2) = phi(157) = 156      (unconditional)
  S2:     phi(13*157) = phi(1873) = 1872  (gate: 1873 never | x)
  S3:     phi(13^2*157) = phi(24337) = 24336 (gate: 24337 never)
  S4:     phi(13^3*157) = phi(3*7*13^4) = 316368 (gates: 3, 7 never)
  S9:     phi(13) = phi(21) = 12          (gates: 3, 7 never)
  S6/S7:  phi(2m) = phi(m), odd m         (y = 2x / y = x/2)
  S8:     phi(3*2^(a-1)) = phi(2^a), a>=2 (gate: 3 never | x)

Python routing simulation over the full flag grid (v13 0..3, v157
0..1, gates 3/7/1873, v2 in {0,1,>=2}): EVERY 2029^2-world routes to
a closure or a residual. 126 of 192 worlds close (65.6%).

Residual upgraded: seven-disjunct HthirteenDeep4 -> twelve-disjunct
HthirteenDeep5 (old six + honest R1-R6: gate-failure corners
[13||x,157||x,1873|x], [13^3||x,157||x,3|7|x], [4|x,3|x],
[13|x,157 never,3|x], [13^3||x,157 never,4 never] (phi^-1(2028)
probe-dead), [13||x,157 never,4 never,7|x]).

Kernel rounds (4): (1) swap157cu/swap342733 live in R9 not R10;
decide-on-totient-157 ALSO hits max recursion (prime rule for ALL
totients now); coprime_iff_not_dvd direction (3 sites); Fact
instances via haveI + linter silencer; THE padicValNat SELF-REFERENCE
TRAP - rw [hxC] rewrites the x inside padicValNat on the RHS,
nesting the valuation; fix conv_lhs => rw (20 sites). (2) inline
.symm.pow_right _ mis-elaborates at argument positions - ascribe via
named have (5 sites). (3) Nat.mul_left_cancel wants 0 < a (not a !=
0); S9 witness missing the 13 factor (t401 witness class again; all
other swaps audited correct). (4) rw-before-intro ordering in S8's
hne.

Leaf: 149 -> 181 lines, thirteen_deep5_world (twelve disjuncts,
sorry line 151), solution = R8.main8 deep4_world
(R11.thirteen8_of_deep5 thirteen_deep5_world). Warning profile
byte-identical to the t402 baseline (normalized diff empty). All 13
new top decls: [propext, Classical.choice, Quot.sound].

Honest assessment: the 2029^2-world went from "multiplicity
labyrinth, one banked gated twin" to 65.6% closed with a proven
exhaustive routing. The six residuals are genuine gate-failure or
probe-dead corners - no known cheap closure; the R4/R6 3|/7|x corners
and R3's 3|x*4|x corner are the natural t404 chase (B-absorption of
the gate prime's power). The 157^2/342733^2 corners remain
unitary-dead at depth 1 (17-base strict-unitary hunt: zero hits).

Next (t404): (1) R1-R6 gate-chase via B-absorption probes; (2)
157^2/342733^2 corners with gate pairs / 24337-absorbed bases;
(3) Hdeep4 residuals unchanged; (4) poll PRs once.
