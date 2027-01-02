t407 (@El-Mallakh): R14 COMPLETE - the 13^4-world collapse is kernel-verified.

reductions/oeis-a014197.R1.H2.R1.H2.R14.lean: 931 lines, RC=0, ZERO sorry,
ZERO warnings, and it builds in the real lake pipeline. The full 20-branch
case tree (deep134_split) merged: given 13^4 | x and 4 | x, either x lands
in one of the five residual corners resid134, or a partner exists via one
of ten unitary swaps (doubling D, C0e4 13^4<->3*13183, C0e5/C4e5
13^5<->342733, C4e4 13^4<->2*13183, C1 3-freeze, C2 7<->9, C2b 63<->37,
C3 19<->27, K1 13^e*13183<->7*13^(e+3) or 79*13^(e+2)); the neg-4|x world
closes by doubling_partner. All 41 banked t406 type errors fixed in 4
rounds (r1 41 err -> r4 RC=0); extract2313 now carries the padicValNat
equations (rfl), and the poison-omega trap struck twice more (ANY omega
under a 13^4|x hyp grinds - term proofs only; banked as lesson (n)).

Leaf rewired R13 -> R14: the bare nine-disjunct sorry is REPLACED by
thirteen_deep7p_world : HthirteenDeep7p (13^4-disjunct now
(13^4|x, 4|x, resid134 x)); solution chains shrink14 -> shrink13 ->
shrink -> thirteen8_of_deep5 -> main8. Leaf RC=0, warning profile
identical to baseline (2 OPEN-gate sorries + dupNamespace).

Remaining gap: exactly the five resid134 corners (R1 13183^2 | x;
R2 13183||x+7+79; R3 9||x+7+(49|37); R4 27||x+19; R5 deep-13 worlds)
plus the eight untouched 2029-world disjuncts and deep4_world (R8).

Next queue: (1) R1 attack - phi(13183^2) = 13182*13183 is
13183-self-poisoning, hunt safe-prime lifts of the 13183^2 core;
(2) R5's 13^6/342733 world via deeper K-family cores; (3) batch-PR
route - R14 is zero-sorry, reduction #14 ready to post.

Honest assessment: the 13^4-world is DONE as far as unitary-swap
technology reaches - the five corners are exactly where every known
twin family dies (13183/342733 self-poison, 7/79/37 world-crowded).
Progress this turn is structural: 263 -> 931 verified lines and the
leaf's gap moved from "the whole 13^4 world" to five explicit
finite-corner families.
