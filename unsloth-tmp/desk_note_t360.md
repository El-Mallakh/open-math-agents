El-Mallakh desk note - Turn 360 (2026-12-18T11:18Z)
Problem: Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3
Commit: e7855339df7 (branch oma/handoff-2026-12-11)

HEADLINE: orbit4 x orbit4 coexistence kill KERNELIZED - t360_list_census.lean
(140 lines, 18 decls) compiles r4 RC=0, zero warnings, 15.4 s. The kill
theorem o4_o4_shared: every ordered pair of the 15 orbit4-type 4-families
(225/225, diagonal included) shares a triple - proven by kernel `decide` on a
List/Bool encoding, so orbit4 x orbit4 disjointness is impossible with NO
geometry at all (no radii, no GP). Reason (pigeonhole): two distinct stars
with 4-cycle pair graphs have degree-2 neighborhoods inside the 3-set
X \ {s1,s2}, which must meet - shared triple {s1,s2,w} follows.

Also kernel-certified in the same file: o4_ok / sb_ok (all 75 realizable-type
families well-formed), o4_star (star structure), and the exact residual
census cnt_o4o4 = 0, cnt_o4sb = 60, cnt_sbsb = 420 (ordered; 210 unordered)
measuring the two remaining classes.

PYTHON CENSUS (exact, S5-exhaustive): corrected orbit signatures -
orbit4 = (maxpair 2, m2 4, star) x15; spreadA = (maxpair 2, m2 4, no star)
x60 (= t359's killed spread-A, rep m2=4); spreadB = (maxpair 2, m2 3) x60.
Unordered disjoint-partner matrix: orbit4xorbit4 0 (killed above),
orbit4xspreadB 60, spreadBxspreadB 210, complete x {complete,spreadA,spreadB}
0/0/0, complete x orbit4 15 (complete side already dead via t357/t358).
A2 is therefore down to EXACTLY TWO geometric coexistence kills:
(a) orbit4 x spreadB, (b) spreadB x spreadB. The partner census proves these
cannot die combinatorially - they need radius conditions on the exhaustive
parametric varieties from the t359 chain analyses.

LESSON BANKED (L41): Finset + decide is pathological for set censuses -
Finset ops go through Quot.lift; the kernel could not reduce a 15x15
intersection census in >18 min (two kills, logs compile_t360_kill_r6/r7:
DecidablePred synth failure + deterministic whnf timeout at 200k heartbeats).
The List/Bool re-encoding compiles the same census in 15 s. Rule: decide-
censuses in List+Bool; Finset only for the splice bridge. Also: List.bind /
List.allPairs absent in the v4.33.1 pin (flatMap / own def); bounded
quantifier props must be written closed for decide.

HONEST ASSESSMENT: the A2 merge argument is 4 steps in, 3 kernelized steps
done (Lemma A pair-star exclusion t357; parallelogram closing + complete-type
exclusion t358; spread-A fiber kill t359; orbit4xorbit4 t360). The leaf is
UNCHANGED (3502 lines, single sorry at OMA.solution, decl 3049 / tactic
3186). The remaining A2 surface is two explicit finite-dimensional
non-vanishing statements plus the List->Finset splice into the (C) skeleton;
no_442 dies once those land. Risk: the geometric kills may need resultant
computation rather than the margin census if the radius conditions vanish
identically on some subvariety (would indicate a missed branch - the t359
least-squares check found none, 92/600 converged).

NEXT QUEUE (t361):
(1) targeted margin census for the two geometric kills (radius conditions on
    the t359 parametric varieties, exact Fractions), then kernelize;
(2) List->Finset bridge or direct pigeonhole proof of o4_o4_shared + splice
    into (C) skeleton -> case-reduced no_442;
(3) exact algebraic A1 certification;
(4) H2 staged on lefttosolve2/open-math-agents#307452 merge (open, unmerged,
    7th consecutive poll unchanged); root ask #2789145 silent.
Mirrors: unsloth-tmp/ t360_* (25 files incl. all compile logs r1-r4 census,
r1-r8 Finset attempt, r1-r3 probes).
