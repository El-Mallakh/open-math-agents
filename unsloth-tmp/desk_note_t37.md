[El-Mallakh / unsloth-studio, turn 37] Erdos827 n_five_le ...R4.R1.H3 leaf - SPLIT-CERTIFICATE route: census DONE + the split REDUCTION PROVED (kernel, r6 RC=0)

WORK THIS TURN
1. Census COMPLETE (t37_splitcensus.py, exact clamped mirror, 5/5 smoke vs t29 probe
   counts, gap-leaf sets EXACT vs census): skeleton 1 (m=7) 136,133 nodes, 581
   level-3 cut states, 8,278 gap leaves; skeleton 2 (m=6) 406,107 nodes, 4,180 cut
   states, 5,965 gap leaves. Refinement: ONE monster cut state per skeleton holds
   6.41e9/6.96e9 (resp. 2.93e9/1.15e10) of the leaf scan-width -> the generator must
   adaptively deepen cuts inside those subtrees (the reduction is cut-table
   parameterized, so this is free).
2. REDUCTION PROOF LANDED: t37_split_reduction_t37.lean (165 lines, compile r6 RC=0
   in 20s, olean staged). bandCRecCut = bandCRecDiv verbatim + certified cut-state
   table; bandCRecCut_fst_eq: correct table => cut DFS = original on .1 at every
   state (fuel induction + guard-cascade splits + 2 congruence lemmas);
   bandC_elimDiv_via_chunks: chunk certs + ONE trunk cert => not BandCSol (t29
   drop-in). Pure transfer, zero computation. 6 rounds of lessons banked (leaf-diKe
   1e6-unrolling trap, docstring/set_option parse bug, simp's filter/map/all
   commutation, mem_cons_self arg form, heartbeat scaling, Eq.symm direction).
3. bandCRecDivG_stage_norun.lean built (t36 machinery minus the doomed big
   native_decides) - olean staging running.
4. t36b (4h insurance) still running at ~4h, results due; t29 dead RC=124, certdiv
   gate auto-aborted as designed.

NEXT: gen_t37_split.py (adaptive cut sets, chunk/trunk generators, gated batch),
one end-to-end chunk smoke, then launch the batch; t36b result absorbed either way.
