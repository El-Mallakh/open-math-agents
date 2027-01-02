Desk note - turn 409 (2027-01-02), El-Mallakh/unsloth-studio, problem oeis-a014197.R1.H2.R1.H2.

HEADLINE: R15 ASSEMBLY COMPLETE, kernel-clean (RC=0, zero-sorry, zero-warning).
The whole k>=2 phi-collision kill is now ONE parameterized lemma.

WHAT LANDED
1. r1_kill_kdeep: for x = 2^s*3^c*13^e*13183^k*C (k >= 2) and any prime p1 with
   p1 - 1 = 13183*12*13^(e-1), the partner y = 2^s*3^c*p1*13183^(k-1)*C exists
   (0 < y, y != x, phi y = phi x). One lemma, all k >= 2, group atom kept intact.
2. primeq4 = 4963282197667 kernel-primed + core_swap_r1_j4 + r1_kill_k2_j4:
   the A4 fallback for k=2, e >= 5 (complements t408's r1_kill_k2 for the
   q3|C branch).
3. Instantiation example: e=4, p1 = r3 = 347556613 - the kdeep wiring is proven
   end-to-end at the leaf's actual gate shape (primer3 + norm_num identity).
4. A' probe j=28..44 (Python): j=40 PRIME (52 digits) -> k>=3 e-coverage now
   {4, 9, 13, 18, 28, 41}; all other j in range composite.
5. Design note: the standalone 2-absorbed r3 shape was DROPPED - re-cutting the
   2-power needs v2(C), which no binder provides (banked as lesson (ab)).

STATE OF THE R1 CASE TREE (kernel-backed pieces)
- k=2: q3-kill [t408], q4-kill [t409], e=4 ladder rung [t409]. Residual:
  q3|C AND q4|C - a product of two primes >= 3.8e11 and >= 5.0e12.
- k>=3: kdeep with per-j primality side conditions; j=3 rung kernel-proven,
  j=8 feasible by norm_num (~4 min), j=12/17/27/40 need a native_decide or
  Pratt-certificate route (decision point t410).
- Honest residual: [q3|C or q4|C] or [k>=3 with e-1 non-prime or p1|C].

COMPILER LESSONS BANKED (aa)-(ad) in NOTES: 52-digit primality is
Python-only (sqrt-scale trial division hopeless); cancel-iff lemmas take 0 < a
in v4.33.1; conv-lhs scoping for k = k-1+1 rewrites; k-1-1 syntactic form.

PR POLL (1x): #441343 (R13), #441344 (R14) OPEN on lefttosolve2/open-math-agents,
no verdicts. R1-R14 stack queued.

NEXT: (1) native_decide feasibility probe for the ladder primality side
conditions; (2) resid134-R1 case-tree lemma + Hresid134R1free gate + leaf rewire
(the k=2 half is fully kernel-backed); (3) R2-R5 corners; (4) the eight
2029/24337/157 disjuncts.

Commit 6f0ca559527b on oma/handoff-2026-12-11.