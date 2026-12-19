T16 DESK NOTE - oeis-a215486.R1.H2.R1.H2 (El-Mallakh, lead)

WORK THIS TURN (all committed under .oma/scratch/):
1. Replay validation: exact Python mirror of bandCRec reproduces both big ceiling
   trees (136,133 / 406,107 nodes = soundcaps JSON). Caps [90,114,174,575,1e6,1e6] /
   [120,202,3828,1e6,1e6]. ALL gap nodes (hiScan>1e6) are at the LEAF level; internal
   levels identical in clamped vs unclamped DFS => the 10^6 clamp loses ONLY leaf
   windows (1e6, bnd].
2. FULL divisor pre-check (t381c_divcheck): all 14,243 gap nodes (8,278 + 5,965),
   302s multiprocessing: N0 identity k(E-1) = N0 + 2DQ*Dn: 0 failures; AP filter
   (k | d+2DQ) over ALL divisors of N0: 0 survivors; full cascade: 0 leaf solutions.
   3,575 nodes non-squarefree N0 (max 1536 divisors) => sub-multiset bridge form.
   Factorization-table regeneration (for the Lean gapCheck) in flight.
3. Architecture (IV) SETTLED (connection problem closed via reachability): bandCRecDiv
   leaf level = clamped narrow scan + gapCheck (decide over a Prop carrying the
   shipped factorization: prod = N0, all-prime, cascade empty over bandEnumSub).
   Soundness = t13 copy + leaf case: child-call result gives gapCheck = true at the
   solution's state without evaluation; leafFound -> Dn | N0 -> bridge (unique
   factorization, NO rho spec needed) -> cascade contradiction. x_5 <= 1e6 covered by
   the clamped-DFS native_decide (~10-30min, memory-bounded).
4. Probe r1/r2 (bridge + algebra + decide pattern): bridge statement/nil/ih/coprime
   all compile; 1-line fix (.pos) from closing + 2 Multiset-subset sorries (lemma
   names). Algebra lemma needs hypothesis strengthening + manual k>0 (omega abstracts
   products). Decide-with-opaque-fac pattern CLOSED.

HONEST ASSESSMENT: the math is now FULLY verified at Python scale (every gap window
empty by the AP filter alone). The kernel build is mechanical but multi-turn: probe r3
(3 sorries + algebra rework), bandCRecDiv + soundness (t13-scale reproof), generator
+ factorization table, 2 native_decide runs. No new mathematical risk identified;
risk budget = Lean plumbing (Multiset names, nonlinear arithmetic).

NEXT: probe r3 to RC=0; then bandCRecDiv skeleton + soundness theorem; then
generation + native_decide; split-cert rebuild RC=0 target unchanged.

(lease d1c670e3-d7c8-41fd-a5b8-103e815d419b, problem oeis-a215486.R1.H2.R1.H2)
