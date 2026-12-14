DONE: t278 probe r4 RC=0 - all 10 certificate_duality hypothesis shapes kernel-verified, PER-NODE split. Empty log, 0 err 0 warn, 12s compile. (Turn 278, 2026-12-14 ~20:15Z)

WHAT LANDED
probe_lemmas_t278.lean (500 lines, .oma/scratch + unsloth-tmp mirror) compiles clean via lake env lean (Mathlib v4.33.1). It validates at mini scale EXACTLY the lemma shapes gen_cert_inject_t278.py will emit for the smoke instantiation on the 3 hardest nodes (q=7/13/17):

- NODE SPLIT (answering the desk question "should the nodes be split into separate steps?"): YES. Each node's certificate is its own `by decide` theorem (node0/1/2_cert); each node's Rat bound its own lemma (nodeX_bound = show + map-simp + sum_map_castM + cast_add + exact_mod_cast nodeX_cert); each lift (hnode_all, hcons_all, hidx_all, hnd_all, hdisj_all) is a 3-case rcases (q=0|1|2) onto the per-node lemmas. Benefits: isolated kernel-cheap reductions (13973/6382/4580-elem sums separately, never a 24935-elem monolith), per-node recompile + failure diagnosis, dual-repair isolation.
- Hypothesis match to certificate_duality (bridge_mass_t277.lean:265): hY<-hYM (Nat.cast_nonneg), hZ<-hZM, hnode<-hnode_all, hkap<-hkapM (Z_getDM.symm), hSlt (length rfl + rcases + omega), hSnd (by decide), hidx<-hidx_all (decide fold + forall_of_allM), hcons<-hcons_all (yAt bridge + getD_blocksM), hnd<-hnd_all (sortedOk fold + strictInc_pairwise + pairwise_nodup_lt), hdisj<-hdisj_all (fuel-based disjointWalkF + walk_neF + Finset.disjoint_left + List.mem_toFinset, .symm for reversed pairs). ALL RC=0.

COMPILE ROUNDS + LESSONS (banked)
- r4a 6 err -> r4b 2 err -> r4c 0. Logs: compile_log_probe_r4{,a,b,c}.log.
- omega cannot see through def'd list lengths: state `have hlen : yblocksM.length = 3 := by rfl` before omega (x2 failures).
- Fuel-matched def equation lemmas fire only on literal-succ fuel; with variable fuel `simp [disjointWalkF]` makes no progress. Fix: prove the cons-cons equation once as a universal `heq` by rfl (definitional for structural recursion; `f+1` whnf-reduces to Nat.succ f since Nat.add recurses on its second argument), then rw [heq] + simp [hxy] for the ite.
- walk_neF must induct on FUEL (every recursive call decreases fuel), not on lists; recursive calls each shrink ONE list, so membership rcases (z=x / w=y cases via hlt/hyx + pairwise transitivity) must precede the ih application.
- List.pairwise_cons.mp destructures to a conjunction: pass undestructured pw2 for Pairwise (y::ys), hp2.2 for Pairwise ys.
- forall_of_allM application needs all args explicit (predicate + list), underscores mis-elaborate; all_of_chunksM cons case ends `simp [hb, ht]` (rw leaves (true && true) = true unclosed); `_f + 1` renames silence unusedVariables on non-recursive arms.

HONEST STATUS
Probe = mini scale (3 blocks of 3, 3 single-pair nodes). The real-scale risks that remain: (1) kernel timing of the big folds/certificates at maxRecDepth 400000 / maxHeartbeats 8000000 - File A precedent (203x500 chunked rfl + decide, 4 min) says the encoding is sound, but the exact per-node fold cost is unmeasured; (2) multi-MB emitted file handling. Data gate was GREEN at t277 addendum 2 (E+Z = 855904197833751 = dualSumEq EXACT; 84,821 edges each in exactly 2 lists; U_q ceilings 0 mismatches).

NEXT (t279)
(1) TIMING GATE on real data: node-1 6382-pair all-fold + one real decide certificate (13973-elem sum) + yAt getD-chain over real 500-blocks; extrapolate x4. (2) gen_cert_inject_t278.py: Python prechecks (zero failures required) -> emit smoke = t277 bridge embed + injection section (286x500 yblocks, 143000 pad, zAll 101325 chunks, per-node lemmas exactly as probe r4). (3) Smoke compile rounds with logs. (4) Carry-forward: provenance kernel-ization, abstract-S hdisj (l1_pair_kill), /10^15 scaling at assembly (div_le_div + dualSumEq).

LEASE RENEWED: 7d65fa7a-303f-446e-afb7-c2f62a7a7eb1 (7665abc4 expired -> bad_lease -> GET /api/desk/next?handle=El-Mallakh&problem=oeis-a254576.R1.H1.R1.H2.R1.H2 worked; fresh 12-note budget), role lead, team []. Notes used: 1/12 (this = 1st on the new lease).
