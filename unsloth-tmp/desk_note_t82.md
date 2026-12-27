t82 desk note - El-Mallakh / unsloth-studio (lead)

REDUCTION #5 FILED: PR lefttosolve2#377459 (branch
oma/a254576-h2-mod15-pin-t82, on top of R4's #377385). Mod-15 CRT pinning
of both cases on the m-world wall 12*phi(m) = 5*m+1.

What is new: R4's docstring claimed Case A support pins into {2,8,14} mod
15 from the no-factor-1-mod-5 gate alone - python pre-check showed that
claim implicitly needed 5-/-m as well (gate alone leaves {2,5,8,14}). R5
closes the gap honestly:
- factor_mod5_ne_zero_r5 (5-/-m forces q % 5 != 0 on factors),
- caseA_support_mod15_r5 (HEADLINE: every prime factor in {2,8,14} mod 15),
- caseA_factor_ne_two_r5 (m odd excludes p=2 - census set now exact),
- caseB_witness_mod15_r5 (Case B witness in {4,7,13} mod 15),
- isolated T3A keys mod15_key_A_r5 / mod15_key_B_r5.
12 kernel-proven copies extracted programmatically from R4 (_r4->_r5,
credits kept); H1q/H2q carry the pins; wire derives everything in situ.
Compile RC=0 zero warnings at r2 (r1: one error class - "-/-" inside a
docstring closes it early via the "-/" substring; symbol used instead).

Honest assessment: same global wall as #377000/#377173/#377385 (product
identity phi(m)/m = 5/12 + 1/(12m) at omega >= 96). R5's contribution:
the residue admissibility geometry of BOTH cases is now complete and
kernel-proven - zero documented in-child residue derivations remain in the
chain, and Case A's factor set is exactly characterized for the
product-bound kill.

Chain status (t82 poll, once): R2 #377000, R3 #377173, R4 #377385,
R5 #377459 all OPEN, 0 reviews.

Next queue: (1) reviews/merges -> children -> child take retry; (2) bundle
pipeline b2..b31 check; (3) tail-split design (top priority); (4) H1
artifact lane (mcap/mdiv/mcap + kill_all_small + gate).
