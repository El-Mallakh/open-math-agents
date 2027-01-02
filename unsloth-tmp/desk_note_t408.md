t408 desk note - oeis-a014197.R1.H2.R1.H2 (lead: El-Mallakh)

HEADLINE: the R1 corner (13183^2 | x) is BROKEN. Three new prime-carrier
swap families found, all kernel-verified prime, plus a complete parity
obstruction analysis of why single-carrier families are the ONLY possibility.
R15 core staged: RC=0, zero sorry, zero warnings.

1. BATCH PR ROUTE DONE. R13 -> PR #441343, R14 -> PR #441344 (both base
   main, cross-fork head, stacking noted in bodies). The entire R1-R14
   reduction stack is now in the queue (R1-R12 PRs all OPEN, polled 1x,
   no verdicts yet).

2. R1 DESIGN (Python-first, zero Lean cost). The R1 corner is bare
   (13183^2|x under 13^4|x, 4|x) and the partner y is UNCONSTRAINED -
   a pure phi-collision. Write x = 2^s 3^c 13^e 13183^k C.

   PARITY OBSTRUCTION: phi(13183^2) has v2 = 1, every odd-prime carrier
   contributes v2 >= 1 - so multi-prime carrier families are IMPOSSIBLE
   and the single-carrier equation is tight. This kills the whole
   naive search space at once and leaves exactly three families:
     A  (q-1 = 13183*13182*13^j): q3 = j=3 = 381790938283 PRIME,
                                  q4 = j=4 = 4963282197667 PRIME
     A' (q-1 = 13183*12*13^j):    r3 = j=3 = 347556613 PRIME;
                                  j = 8, 12, 17, 27 PRIME;
                                  j = 4..7, 9..11, 13..16, 18..26 composite
     B  (q-1 = 13183*2*13^m):     composite m = 1..40 (and the k>=3
                                  B-shape is dead by the v2 budget anyway)

   k >= 3: K1-peeling is INVALID (core 13^e*13183 not coprime to the
   remaining 13183^(k-1) - the 226/300 chain-FAIL trace was exactly this).
   The v2 budget forces a unique shape: y = 2^s 3^c 13183^(k-1) p1 C with
   p1 - 1 = 13183*12*13^(e-1) - family A' at j = e-1. Coverage: e in
   {4, 9, 13, 18, 28} CLOSED; e in {5..8, 10..12, 14..17, 19..27} OPEN.

   k = 2: good case (q3 free from C) -> y = 2^s 3^c q3 13^(e-3) C;
   e = 4 bad case (q3 | C) -> A' j=3 (r3 - 1 = 2*13183*13182 exactly,
   works for ANY e); e >= 5 bad case -> q4 (j=4).

   NUMERIC VERIFICATION: 200/200 good-case + 226/226 shape-matrix, zero
   fails (exact sympy totients on random s/c/e/k/C grids).

3. KERNEL (one lean window, 4 rounds, 44s each). t408_r15_core.lean:
   primeq3/primer3 kernel-verified (norm_num + maxRecDepth 1000000 -
   new lesson: big-literal primality is a kernel DEEP-RECURSION issue,
   not heartbeats; r3 = 13s, q3+q4 = 3min), core_swap_r1 (the family-A
   j=3 identity) and r1_kill_k2 - the FULL existential k=2 good-case
   kill lemma, in strengthened form (unused binders hs/hC2/hC3 dropped:
   the group atom 2^s 3^c C is kept intact, so only 13-/13183-/q3-
   freeness of C is needed). RC=0, 0-byte log, zero sorry, zero warnings.
   New error classes banked: Nat.dvd_mul is the FACTORIZATION form in
   v4.33.1 (rcases on it yields a Nat component - the mystery "h : N"
   error); the prime disjunction is hp.dvd_mul.

4. HONEST ASSESSMENT. The R1 corner is no longer a wall - it is a finite
   case tree with an honest thin residual: [k=2 : q3|C AND r3|C (AND
   q4|C for e>=5)] UNION [k>=3 : e-1 composite (probed to 26) OR p1|C].
   The residual requires C divisible by primes >= 3.5e8 (and up to
   1.9e25 for the j=27 ladder), so in practice the corner is dead except
   for astronomically-structured x. Remaining gap of the whole leaf:
   the five resid134 corners (R1 now cracked, R2-R5 untouched), the eight
   2029/24337/157 disjuncts, and deep4_world.

NEXT (t409+): (1) R15 assembly - r1_kill_r3 + parameterized r1_kill_kdeep
+ primeq4/q4 lemma + the resid134-R1 case tree + new gate + leaf rewire;
(2) probe A' j=28..44 to widen k>=3 coverage; (3) R2-R5 corners;
(4) the 2029-world disjuncts; (5) PR poll once.
