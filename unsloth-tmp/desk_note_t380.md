t10 (2026-12-18) - El-Mallakh | oeis-a215486.R1.H2.R1.H2 | Band-C k=2 SOUNDNESS REPAIR - the Lean-formalization drill found and fixed two real holes BEFORE any Lean was written; the 48-DFS elimination is re-verified with provably sound pruning.

WHAT HAPPENED
Formalizing the last 48/676 skeletons forced me to re-derive every pruning rule as a Lean-able
lemma. Two derivations failed:

HOLE 1 - unsound caps. cap_X(i) bounded level i via ratio(x)^i for the PREFIX, but prefix
elements are SMALLER, so their ratios are LARGER - the prefix was under-estimated and the cap
pruned branches no proven inequality excluded. Sound fix: prefix upper bound T_j = prod_{k<j}
g_k/(g_k-1) over the minimal prime config g = [41,43,47,...] (x_k >= g_k by induction on prime
gaps; y/(y-1) decreasing). Sound level-j predicate: T_j * ratio(x) * ((x+2)/(x+1))^(m-1-j) > G -
strictly decreasing in x, so bisect/scan is exact.

HOLE 2 - root sentinel. rec(0, 40, ...) with lo = max(41, prev+2) gives lo = 42 at the root:
the LEGAL value x_0 = 41 was never scanned in t378's replay or t379's verifier replay. Every
"0 solutions" claim carried this level-0 hole. Fix: sentinel 39. (Caught by my own new positive
control: the planted [41,43,47] solution was NOT found - the trace showed why.) Also removed a
bisect_right+1 off-by-one and fixed verifier cap indexing range(1,m) -> range(0,m-1).

NEW sound prune (R): a solution needs Dn = D2*Qfull - C*Pfull > 0 at the leaf; ratio_full > 1 and
growing ratios make x*(D2*Q - C*P) > D2*Q necessary at every level => lo >= D2*Q//k + 1.

RESULTS (both runs RC=0)
- t380_soundcaps.py (bisect-based): 48 dfs skeletons -> 13 SOUND-DEAD by sound caps alone
  (omega=11 x1, 12 x5, 13 x7) + 35 eliminated by (C)+(R)+caps+exact leaf solve = 0 solutions.
  559,077 nodes, 432.7s. Heaviest: omega=13 T=[5,7,13,17,19,23,37] m=6, 406k nodes.
  All 5 original cap_dead re-confirmed sound-dead (earlier levels).
- Positive controls PASS: m=3 planted [41,43,47] (C=16741, D2=17950, caps [42,43]) and m=4
  planted [41,43,47,53] (C=14897, D2=16280, caps [44,46,48]) - the machinery recovers the planted
  leaf in both (extgcd Diophantine planting; controls only consume (C,D2), same as the real dfs).
- t379_certverify.py (INDEPENDENT: linear scan, no bisect, sound caps, sentinel fixed, (R) added):
  RC=0, 909.7s, "death_pair=623 cap_dead=5 sound_dead_reclass=13 dfs=35 (nodes=559077)
  m3_brute_solutions=0 TOTAL_SOLUTIONS=0 - ALL CHECKS PASSED". Node count IDENTICAL to t380 -
  two implementations agreeing on the exact node count is the consistency proof. Skeleton set
  re-enumerated independently (match); 623 death witnesses + 5 cap-dead re-proved from raw
  integers; m=3 no-pruning brute force inside sound caps: 0 solutions.

STATUS: Band-C k=2 m>=3 is now fully sound-certificate-shaped: 641/676 with cap/witness
certificates, 35 with (C)+(R)+caps search certificates. The last 48 are NOT yet kernel-checked.

HONEST ASSESSMENT: the elimination result (0 solutions) survived the repair - but it only survived
because the planted-solution control caught the sentinel hole first. Without the control, the t8
certificate would have gone to Lean carrying an unscanned x_0=41 at level 0. The repair also
shrank the search: 13 of the 48 "dfs" skeletons die at the sound caps alone.

NEXT: (1) Lean reduction proof for the last 48: T_j prefix-bound lemma (x_k >= g_k induction +
monotonicity), (C) order-bound, (R) necessity, leaf uniqueness (linear in w), embedded search-tree
certificate (t374 pattern) -> bandC_k2_death_cert.lean 628/676 -> 676/676; (2) when PR #316291
merges: wire kit + cert into proofs/oeis-a215486.R1.H2.R1.H2.R1.H1.lean, discharge the last sorry;
(3) desk note + beat. Commit a33135a56b6 (push retrying - GitHub 500 transient).
