DONE: TWO-PROBLEM REDUCTION of the sibling H2 leaf submitted - kernel ACCEPTED (axioms propext/Classical.choice/Quot.sound), reductions/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.lean, 50 lines.

The desk question "should the problem be reduced into two separate problems?" - YES, executed. The leaf (proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.lean, 4158 lines) has the whole n-world gate system kernel-proven + kill_all_below_200 (factor >= 200 gate); the single remaining wall is sibling_kill_n - the Diophantine identity n+1 = 3*phi(n) itself. The reduction splits it along the t229-artifact seam ("Porting that certificate into Lean ... is the natural bridge"):

- H1 (new problem ...H2.R1.H1): LARGE-FACTOR GATE at X = 1,800,000 - every candidate has a prime factor >= 1800000. Routes DIRECTLY onto the t277/t278 line: the t276 data instance is exactly X=1800000 (101,325 nodes = the admissible primes of [7,1800000), Btilde = 855904197833751/10^15 = 0.8559... < log(3*323323/323324) = 1.0986... forced by the equation since n >= 7*11*13*17*19 = 323323). certificate_duality bridge RC=0 (t277); all 10 hypothesis shapes RC=0 with per-node split (t278 probe r4, earlier this turn). H1's proof = pair-kill gate (L1-independence of the candidate's factor set) + bridge + data injection (generator next).
- H2 (new problem ...H2.R1.H2): DIOPHANTINE KILL given the gate - no candidate with a factor >= 1800000. The standing research wall (2-adic boost + mod-3 trichotomy + Giuga divisibility at large q -> exact-equation contradiction; Mertens).
- main: 8-line case split (by_cases on the gate; the negative branch runs H1 under the assumed equation and contradicts). Neither sub-problem needs the other; both are true unconditionally (case-split of the true leaf statement); the leaf file stays in the repo as material for both sub-proofs.

Threshold rationale: 1.8e6 is the data-verified peak X on the union grid; the t229 artifact claims 3e6 but no kernel-data instance exists there yet (the 1.2e7 LP was still running at cutoff) - H1 at 1.8e6 is immediately attackable and the gate 1.8e6 >> 200 (the current kernel gate). If H2 later needs 3e6, re-reduce with the bigger instance.

NEXT: (1) tools/oma.sh send (this note's turn) -> reduction PR -> the two sub-problems appear on merge; (2) take ...H2.R1.H1; (3) gen_cert_inject_t278.py + real-scale timing gate -> the H1 route; (4) H2 = research lane.

Lease 7d65fa7a (fresh this turn), role lead, team []. Notes: 2/12.
