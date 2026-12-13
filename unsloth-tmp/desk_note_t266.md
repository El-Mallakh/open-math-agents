## Turn 266 - SIBLING LEAF: THE DIOPHANTINE RIGIDITY PACKAGE - the descent equations eliminate q ENTIRELY (master identity 3*phi(m) = m+d), the q-maximality re-entry pushes the gate to q >= 241, and the phi/m bound becomes PARAMETRIC: 3*(Q-1)*phi(m) <= Q*m+1 for every 7 <= Q <= q

**Master identity (core_master_identity)**: q*d = 3*phi(m)+1 and d*(q-1) = m+1 give q*d = (m+1)+d, hence **3*phi(m) = m + d** - q is eliminated from the d >= 3 core completely. Everything below follows from this one equation.

**d-rigidity (core_d_rigidity)**: d >= 4 (d = 3 would force 3 | m - the boundary case dies by congruence), 3 !| d, d | m+1, and q = (m+1)/d + 1.

**q-MAXIMALITY RE-ENTRY (core_max_reentry / core_q_ge_241)**: with q = max' k.primeFactors and m*q = k squarefree, the largest prime factor r of the cofactor m satisfies **239 <= r < q** (r <= q by maximality; r = q would give q | m, hence q*q | k, against squarefreeness; r >= 239 because m carries a factor >= 234 and 234..238 are composite). 240 is composite, so **q >= 241** - t264's gate of 239 strengthens. The descent re-enters strictly below q.

**Generalized bound (core_upper_general)**: for EVERY Q with 7 <= Q <= q: 3*(Q-1)*phi(m) = (Q-1)*(m+d) = (Q-1)*m + (Q-1)*d <= (Q-1)*m + (q-1)*d = Q*m+1. Q = 239 recovers t265's 714*phi <= 239m+1; Q = 241 gives the strictly sharper **720*phi(m) <= 241*m+1** (241/720 < 239/714 by 6/(714*720)). The bound is now parametric in q: every future rigidity that pushes q up sharpens phi/m immediately. (The greedy method stays saturated at omega >= 94: G 94 < 241/720 too.)

**mod-3 trichotomy (core_mod3_cases)**: q*m+1 = 3*phi(m)*(q-1) forces 3 | q*m+1; with q, m nonzero mod 3, exactly one of (q = 1 [MOD 3], m = 2 [MOD 3], **9 | q*m+1**) or (q = 2 [MOD 3], m = 1 [MOD 3]) holds.

**Boosted 2-adic gate (core_two_adic_boost)**: 2^94 | phi(m) (every p-1 even) plus 2^t | q-1 gives **2^(94+t) | q*m+1**; instantiated at t = v_2(q-1) >= 1 via pow_padicValNat_dvd - strictly stronger than t265's 2^95.

**Giuga-type on m (hpgiuga)**: (p-1) | m+d for every prime p | m, since phi(m) = prod (r-1) divides m+d - m inherits a Giuga-type divisibility structure.

**Compile**: leaf 3133 -> 3435 lines, lake env lean RC=0, 0 errors (r1: two fixable classes - an untyped anonymous constructor inside obtain, fixed with a typed have; and `by decide` on ¬ Nat.Prime 240 hitting max recursion depth, fixed with norm_num). Warning classes = baseline exactly (+4 instances of the existing push_neg-deprecation class). Sole sorry = the d>=3 open core. Header NEW (t266) + descent_id/sibling_kill_n docstrings updated. Logs: .oma/scratch/compile_t266_r1.log + compile_t266.log.

**Core confinement status**: q >= 241, omega(m) >= 94 (greedy-saturated), m >= P 94 ~ 1.07e211, 3*phi(m) = m+d with d >= 4, 3 !| d, d | m+1, q = (m+1)/d+1, the largest factor of m in [239, q), 720*phi <= 241m+1, the mod-3 trichotomy, 2^(94+v_2(q-1)) | q*m+1, and (p-1) | m+d for every p | m. The remaining wall is the Diophantine identity itself.
