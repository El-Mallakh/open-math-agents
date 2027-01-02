T413 - R3 37-branch h=1 KILLED (smooth twin, 7^g stays in the D atom) (oeis-a014197.R1.H2.R1.H2)

Landed this turn:
- r3_37_kill (R15): the smooth twin phi(2^a*3^2*37) = 2^(a-1)*216 =
  phi(2^(a+2)*3^4) (4*54 = 216 = 6*36) kills the R3 37-branch's h=1 slice
  (37 EXACTLY ONCE, ¬37|D): witness y = 2^(a+2)*3^4*13^e*D. KEY SIMPLIFICATION:
  the twin only STRIPS the 37, so 7^g*13^e*D stays as ONE ATOM - no separate
  7-extraction, no g/hg1/hD7 hypotheses (the corner's 7|x rides inside D).
  NO new primes; phi(13^e*D) an atom; y != x iff 36 != 37. Residual: 37^2|x
  and the 49|x branch.
- r3_corner_kill: extract2313 -> c=2 (padicValNat_dvd_iff_le) -> 37|C exactly
  once (C = 37*D, ¬37|D) -> r3_37_kill.
- resid134rest2 R3 refined: (49|x ∨ 37|x) -> (49|x ∨ 37^2|x); H8-D1 unchanged;
  shrink15-R3 rewired (rcases 49/37; 37 by_cases 37^2). Leaf UNCHANGED, stub
  burden smaller.
- Kernel: R15 r1 = RC=0 ZERO-WARNING in ONE round (r4_kill skeleton + all
  t411/t412 lessons applied pre-emptively: mul_left, exponent-normalize,
  no-omega-in-pow-contexts, unfold+tauto, unused-binder drop). Leaf RC=0,
  profile IDENTICAL to baseline. Python: grid 200/200 + boundary + core sanity.
- Lesson (ay): ATOM-GROUPING - when a smooth twin strips one prime factor,
  keep the remaining cofactor as a single atom (no per-prime extraction /
  freeness hypotheses). Cleanest formulation yet.

State: R3 discharged except 49|x ∨ 37^2|x. resid134rest2 = R2 | [9,¬27,7,
(49∨37^2)] | [27,¬81,19^2] | R5. Open stubs: thirteen_deep8_world + deep4_world.

t414 queue: (1) R4-19^2 residual search (carrier 229, phi=228=2^2*3*19);
(2) R3-49 branch (g>=2); (3) R2/R5 carrier searches; (4) eight disjuncts +
deep4_world; (5) Pratt ladder. PR poll (1x): #441343/#441344 still OPEN.
