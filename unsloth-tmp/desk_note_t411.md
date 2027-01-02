T411 - THE T409 DROP WAS VOID: 2-absorbed r3 kill kernel-proven; residR1free k=2 residual TIGHTENED (oeis-a014197.R1.H2.R1.H2)

Landed this turn:
- r1_kill_k2_absorbed (R15, ~120 lines): witness y = 2^(s-1)*3^c*13^e*r3*C
  kills EVERY k=2 world with ~r3|C - ANY e >= 1, NO q3/q4 conditions. Core
  identity (s >= 2): phi(2^(s-1))*phi(r3) = 2^(s-2)*(2*13183*13182)
  = phi(2^s)*phi(13183^2), since r3-1 = 2*13183*13182 exactly. y != x is
  unconditional (cancellation reduces to 347556613 = 347582978, false).
  The t409 "needs v2(C), unprovable binder" objection is void: extractR1
  supplies ~2|C (hoisted + threaded this turn) and 4|x gives 2 <= s.
- residR1free k=2 branch TIGHTENED: q3 AND (e=4 -> r3) AND (e>=5 -> q4)
  becomes q3 AND r3 AND (e>=5 -> q4). Removed worlds: exactly
  {k=2, e>=5, q3|C, q4|C, ~r3|C}. k>=3 branch unchanged. The stub
  thirteen_deep8_world burden is strictly smaller; H8/shrink15/leaf text
  untouched (residR1free referenced, not inlined).
- r1_corner Case B rewired: by_cases r3|C first; ~ branch -> absorbed kill;
  + branch -> q3 kill / (e>=5 AND ~q4) -> j4 kill. extractR1 strengthened
  (~2|C added to the return).
- Kernel: R15 r1 = 4 errors (all new-lemma), r2 = RC=0 zero-warning 3m24s.
  Leaf re-verified RC=0, warning profile IDENTICAL to t410 baseline (2 stub
  sorries + dupNamespace, 13s). Python prechecks: absorbed-swap grid 200/200
  + low-e boundary 3/3; family A j=5..12 ALL COMPOSITE; A' j=45..60 ALL
  COMPOSITE (no new carriers; k>=3 e-coverage stays {4,9,13,18,28,41}).
- Lessons banked: (ao) le_of_dvd-absurdity only works for primes >= 5
  (2|3^c -> 2|3 -> 2<=3 is TRUE; use absurd (prime2.dvd_of_dvd_pow h)
  (by norm_num) directly); (ap) h2p leaves 2^(s-1-1), ring sees a different
  atom than 2^(s-2) - normalize exponents with omega first; (aq) lesson (af)
  recurred: scope `rw [show s = (s-1)+1]` with conv_lhs; (ar) robust closer
  `have hne : ~(...) := by norm_num; exact hne h4` instead of norm_num-at.

State: R1 corner discharged except the thin residual [k=2: q3 AND r3 AND
(e>=5 -> q4)] UNION [k>=3: (e=4 -> r3)]. Open stubs: thirteen_deep8_world
(H8 residual + R2-R5 via resid134rest + the eight 2029/24337/157 disjuncts)
and deep4_world (R8 Hdeep).

t412 queue: (1) residR1free k=2 residual attack (dual-carrier A'-inside-k=2
structures or accept); (2) R2/R3/R4/R5 corners of resid134; (3) the eight
disjuncts + deep4_world; (4) Pratt route for the k>=3 ladder if needed.
PR poll (1x): #441343/#441344 still OPEN, no verdicts.
