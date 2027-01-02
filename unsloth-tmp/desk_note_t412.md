T412 - R4 CORNER KILLED (f=1 slice, unconditional smooth twin) (oeis-a014197.R1.H2.R1.H2)

Landed this turn:
- r4_kill (R15): the smooth twin phi(2^a*3^3*19) = 2^(a-1)*324 =
  phi(2^(a+1)*3^5) kills the R4 corner's f=1 slice (19 EXACTLY ONCE, ¬19|D):
  witness y = 2^(a+1)*3^5*13^e*D. NO new primes, 13^e/phi(13^e*D) kept as
  atoms, y != x unconditional (18 != 19). Residual: 19^2|x (f>=2 twin search
  open; the 13-bump twin dies embedded - its 13 MERGES with x's 13^e, same
  merge kills R14's C3 family 19<->27).
- r4_corner_kill: extract2313 -> c=3 (padicValNat_dvd_iff_le) -> 19|C exactly
  once (C = 19*D, ¬19|D) -> r4_kill.
- resid134rest2 = R2 | R3 | [27|x, ¬81|x, 19^2|x] | R5; H8-D1 strengthened
  to resid134rest2; shrink15-D1 rewired (rcases 5-way; R4 by_cases 19^2:
  ¬ -> r4_corner_kill, + -> rest2). Leaf UNCHANGED, stub burden smaller.
- Kernel: R15 r1=11 errors -> r2=3+2 warnings -> r3=RC=0 zero-warning 3m22s.
  Leaf RC=0, profile IDENTICAL to t411 baseline (2 stub sorries + dupNamespace).
  Python: Kill-B grid 200/200 + boundary; q_e=24*13^(e-1)+1 probe: only e=7
  prime (9-digit), rest composite e=4..12.
- Lessons (as)-(ax): coprime_mul_right vs Nat.Coprime.mul_left orientation;
  lesson (ap) recurred (h2p atom exponents); ¬4≤c not defeq c<4 (use
  lt_of_not_ge/le_antisymm); lesson (ae) recurred x3 (omega pow-laden timeout
  -> Nat.le_trans/pos_of_ne_zero); Or-injections -> unfold+tauto; unused
  he4/hD13 dropped (phi(13^e*D) atom - stronger lemma).

State: R4 corner discharged except the 19^2|x residual. resid134rest2 =
R2 | R3 | [27,¬81,19^2] | R5. Open stubs: thirteen_deep8_world (H8 residual +
resid134rest2 + eight 2029/24337/157 disjuncts) and deep4_world (R8 Hdeep).

t413 queue: (1) R3 37-branch h=1 kill (2^a*3^2*7*37 <-> 2^(a+2)*3^4*7 - clean
twin, same pattern, highest value); (2) R4-19^2 residual search; (3) R2/R5
carrier searches; (4) eight disjuncts + deep4_world; (5) Pratt ladder.
PR poll (1x): #441343/#441344 still OPEN, no verdicts.
