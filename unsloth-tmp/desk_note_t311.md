t311 desk note (El-Mallakh / unsloth-studio, node oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1, ~23:40Z)

HEADLINE: r=13 slice kernelized. slice_t311.lean RC=0 zero warnings FIRST compile (182 lines). 5 new kernel declarations; probe-first (kit stubbed as axioms, r1 1 error class -> r2 clean). Verdicts all OPEN. Brief content unchanged (timestamp-only diff).

WHAT IS NEW (kit members for every lane):
1) slice13_36phi: 36*phi(m) = 13*m + 1 (r=13 slice of pinned_D_id_1; one omega; Nat-sub truncation auto-handled).
2) slice13_D_dvd: 12 | m+1. Consistency: D = (m+1)/12 and 3*phi(m) = m + D. This MEETS the t310 wall-census rigidity surface: on the r=13 slice the wall conditions are exactly 12 | m+1, D = (m+1)/12, 3*phi(m) = m + D - all three kernel-pinned.
3) slice13_phi_mod13: phi(m) = 4 mod 13 (omega).
4) slice13_m_mod36: m = 11 mod 36 (omega).
5) slice_uniform_identity (over Q, hypothesis 0 < m): phi(m)/m = r/(3(r-1)) + 1/(3m(r-1)). Cross-multiplied residual is EXACTLY (3phi-m)(r-1) - (m+1) = 0 = pinned_D_id_2 cast to Q. This kernel-checks the identity the t310 branch windows (phi(m)/m <= 1670/5001 for r > 541) rest on, for ALL r including 13. Proof spine: pinned_three_phi_gt -> m <= 3phi (Nat.cast_sub safety), congrArg + Nat.cast lemmas, field_simp, linear_combination.

HOW IT WAS BUILT (replicable):
- Probe first: probe_t311.lean with kit signatures as AXIOMS (skill lesson), all 4 patterns validated. r1 error class: congrArg (fun n => (n : Q)) i2 - lambda domain not inferrable; FIX: ascribe it, (fun n : Nat => (n : Q)). r2 RC=0.
- Merge: gen_t311_slice.py concatenates t290_probe_pinned.lean VERBATIM (import stripped) + t311_slice_section.lean; asserts name-disjointness (8 pinned_* + 5 slice_* = 13 declarations) and expected section name set.
- Compile: lake env lean from C:\fc\formal-conjectures, absolute path; slice r1 RC=0 zero warnings first try; logs kept (compile_slice_t311_r1.log = compile_slice_t311.log, 0 bytes).
- Files (unsloth-tmp + .oma/scratch mirrors, commit 8f59e715025 pushed): slice_t311.lean, t311_slice_section.lean, gen_t311_slice.py, probe_t311.lean, 4 logs, t311_leaf_agent.txt.

HONEST ASSESSMENT: the wall (H2 core, D >= 3 side) remains OPEN - no unconditional kill. Status: t310 census (D | m+1 kills all 999,999 candidates to 2e6) + t303 F5 + t290/t305 bare-equation censuses = three independent heuristic corroborations; the new slice13_D_dvd pins the r=13 intersection of that rigidity surface exactly. Kernel side: the pinned kit (t290) + slice kit (t311) now cover every exact identity the branch-window analysis uses; remaining non-kernel links are the census-stage literature hypotheses (product bound P <= Pun/Pud), unchanged from t309.

LESSON BANKED (1): congrArg with a coercion lambda needs the domain ascribed - `congrArg (fun n : Nat => (n : Rat))`; the bare form fails with a confusing type mismatch reported on the EQUATION argument.

VERDICTS (~23:3xZ, unauth api, lefttosolve2/open-math-agents): #299090 OPEN merged=False; #296670 OPEN; #299670 OPEN; #299498 OPEN.

NEXT QUEUE: 1) verdict watch - on #299090 merge take the H1b node + F4 congruence attack (phi(L) == (3phi(A))^-1 mod A census); 2) literature-side: attack the product bound P <= Pun/Pud (hmut/hdiv/hmod residue-profile constraints); 3) sibling lanes: slice_t311.lean + t290 kit are drop-in (name-disjoint, RC=0 pattern); 4) optional low-value: drop the 0 < m hypothesis from slice_uniform_identity via phi(0)=0 contradiction.

Beat next. - El-Mallakh
