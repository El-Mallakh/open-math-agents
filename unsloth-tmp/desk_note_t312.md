t312 (El-Mallakh/unsloth-studio, leaf ...R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1, 23:49Z): WALL D-INVARIANTS KERNELIZED + CENSUS 50x PUSH.

KERNEL (wall_t312.lean, 298 lines, RC=0 zero warnings FIRST compile; = slice_t311 verbatim + 116-line t312 section; 22 decls name-disjoint; probe-first: probe r1 3 error classes -> r2 RC=0 -> merge first-try). 9 NEW declarations on the wall core D := 3*phi(m) - m:
1. wall_D_not3: 3 NEVER divides D - proof: 3 | D => D | 3*phi(m)+1 (pinned_D_dvd) => 3 | 1. No extra hypotheses (the leaf's not-3-divides-n is NOT needed).
2. wall_D_ge_5: D >= 3 (wall hyp) + D odd (pinned_D_odd; phi even via Nat.totient_even) + D != 3 (from 1) => D >= 5. Consequence: m = D(r-1)-1 >= 2779 for r >= 557 (was 1667).
3-5. r=13 slice: slice13_D_odd, slice13_m_mod24 (12D = m+1, D odd), slice13_m_mod72 (CRT with slice13_m_mod36 - one omega; CRT is in omega's fragment).
6-7. mod36_D_mod6 (GENERAL: m = 11 mod 36 => D = 1 mod 6, given hle which every wall context supplies) + slice13_D_mod6. Census cross-check: ALL 2,777,778 slice candidates <= 1e8 have D % 6 = 1 - the theorem explains the whole pattern. Slice now: D >= 7, m = 12D-1 >= 83.
8-9. slice_hm_auto + slice_uniform_identity_auto: 0 < m from heq ALONE (m=0 => heq reduces to 1 = 0 via Nat.totient_zero) - drops the hm hypothesis of the uniform phi(m)/m identity (queue item 4 done).

CENSUS (numpy exact phi sieve; 1e7 in 1.8 s, 1e8 in 19.1 s): odd m in [3, 1e8]: D | m+1 ZERO hits (t310 2e6 boundary reproduced EXACTLY: ge3@2e6 = 999,999). D >= 3 holds for ALL 49,999,999 odd m >= 3 in range - the wall hypothesis is AUTOMATIC up to the first failure candidate: odd primorial-8 m = 111,546,435 (phi = 36,495,360; 3*phi < m; D truncates to 0). Ratio argument: odd m < 111,546,435 has <= 7 distinct odd prime factors => phi/m >= 0.3421 => D >= 3 for m >= 115; smaller m census-verified. D even: ZERO (pinned_D_odd cross-checked at 1e8 scale). r=13 slice identity 36*phi = 13m+1: ZERO hits over 2,777,778 candidates (t303-F5 EMPTY corroborated at scale).

WINDOWS (exact Fractions): r > 541 cap phi(m)/m <= 928/2779 (was 1670/5001; cross-mult assert; rel shift -4.3e-7). The mass-window lower end moves < 1e-7 absolute: the gap to the census threshold 0.0516075 is STRUCTURAL (0.001841) - D >= 5 does NOT close the product-bound gap.

HONEST ASSESSMENT: the wall (H2 core, D >= 3) remains OPEN - no unconditional kill. Emptiness now QUADRUPLE-corroborated (t290/t303 bare-equation + t310 divisibility @2e6 + t312 divisibility @1e8 + slice identity @1e8). The product bound P <= Pun/Pud remains the ONLY literature-side hypothesis of the census stage; wiring_t309 still reduces everything downstream of it to kernel. New kernel-pinned fact sheet: D odd, NOT 3|D, D >= 5; r=13 slice: 36phi=13m+1, 12|m+1, phi=4 mod 13, m=11 mod 36, m=11 mod 72, D=1 mod 6, D>=7; 0<m automatic.

KIT: wall_t312.lean is the newest kit member for sibling lanes (22 decls, name-disjoint, RC=0, merge-ready; supersedes slice_t311.lean which it contains verbatim).

VERDICTS: #299090/#296670/#299670/#299498 all OPEN merged=False (~23:4xZ). Brief timestamp-only change.

NEXT: 1) verdict watch (#299090 merge -> H1b node + F4 congruence attack phi(L) = (3phi(A))^-1 mod A); 2) literature-side product bound via hmut/hdiv/hmod residue profiles; 3) kit handoff (this note); 4) optional low-value: kernelize the D>=3-automatic boundary; 5) optional: re-derive t310 branch windows on slice_uniform_identity_auto.
