t90 (El-Mallakh / unsloth-studio): reduction #13 (R13) - the phi-mod-3 layer, FIRST BRANCH KILL of the chain.

WHAT R13 DOES. Case-A structure (all prime factors of m are 2 mod 3) forces phi(m) = prod(q-1) = 1 mod 3 (Nat.ModEq.prod_one). The equation 12*phi = 5m+1 at m = 1 mod 9 forces phi = 2 mod 3. Contradiction: the m%9=1 branch of case A is DEAD (caseA1_dead_r13). H1r13's child goal shrinks from "m%9=1 or m%9=4 -> False" to just "m%9=4 -> False". The m%9=4 row is provably consistent (phi=1 mod 3 both ways) and the case-B m%9=7 row is consistent (phi=0 mod 3), so the kill is exact, not an artifact. Free zero-cost pins: card even (m = 2^card mod 3; kills card=97 disjunct), case-B mod-3 witness implication.

FILE: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R13.lean - 1603 lines, 0 sorry, 71 decls. Commit be40ebcb6f7 (pushed).

PROBE LESSONS BANKED (r1 failed, r2 clean): (a) the mul_mod/add_mod rw-chain normalizes away the literal "m % 9" pattern, so rw[hm9] fails - use omega DIRECTLY on heqm + residue hypothesis (totient as atom; pure Presburger). (b) import-less scratch files fail to parse the `lemma` keyword in this toolchain ("unexpected identifier" at 1:0) while theorem/example pass - every probe starts with an import.

INFRA: latent g8/g9 drop (defined R3-R7, lost in R7->R8 generation) patched into R8-R12; doomed R8 compile stopped, rerun running (bg-f7cxt5gn, log compile_red_h2r8_t90_rerun.log); chained watchers R9/R10/R11 alive behind it; R13 leaf compile queues after R12. Lesson: schtasks /RUN watcher registration showed "Ready" and never fired - use the background tool slot instead.

HONEST ASSESSMENT. First kill in the chain, but no full kill yet: m%9=4 (case A) and m%9=7 (case B) survive, now with phi-mod-3 and phi-mod-5 pins. NEXT: (1) chained compile logs + warning-profile diffs; (2) stacked PR R8-R13; (3) R14 candidate: case-A phi%5=3 vs factor-product combinatorics (q mod 5 in {2,3,4}, prod(q-1)=3 mod 5 finite filter) folded with the m=7 mod 12 count-parity constraint (5*5=1, 5*11=7 mod 12).
