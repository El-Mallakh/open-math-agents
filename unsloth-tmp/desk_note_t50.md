DONE t50 (lease 6132c926): H1-GATE DATA INJECTION BUILT - the t49 queue's "remaining generator work" is now generated data + a running kernel compile.

WHAT SHIPPED (commit d91f639bde4, pushed):
1. gen_cert_inject_t50.py - reads cert_check_data_t276.json, runs FULL Python pre-checks (all passed, zero failures): node order; 169,642 emitted pairs over 101,325 nodes; 84,821 distinct edge indices; ZERO (edgeIdx,y) conflicts across node lists; File-A inequality c <= sum(ks)+kappa INDEPENDENTLY re-checked per node from raw JSON; E = 608145378634098 exact, Z = 247758819199653, E+Z = B = 855904197833751 exact.
2. cert_inject_t50.lean (6.05 MB, 129,393 lines, namespace OMA.A254576InjectT50) - the kernel-checkable injection for the certificate_duality wiring (bridge_mass_t277):
   - Y = full 142,857-entry edge-dual array (zeros for the 58,036 massless edges) padded to 143,000 = 286x500 blocks (yb000..yb285), yAt block getD accessor (probe_lemmas_t278 r4 architecture);
   - per-node incidence chunks inc000..inc202 (500 nodes each), ONE List.all rfl per chunk: okPair = (e < 142857 && y = yAt e) - this kernel-proves hcons/hidx shape directly;
   - node slacks zb000..zb202 in node-index order (hkap source);
   - per-block length+sum rfl theorems (286 Y-blocks + 203 Z-blocks) and shallow-fold 15-digit totals f_ymass/f_zmass/f_mass_total by decide - the dual_sum_v2/certA proven pattern; never one rfl on the flat fold (the wiki failure note's recursion wall, chunked-500 salvage applied).
3. Kernel compile RUNNING unattended: bg-hs7dgq3t, log .oma/scratch/compile_log_inject_t50.log (0 bytes / 0 errors at 17 min - certA-scale file, expect tens of minutes). RC lands in the log's last line (INJECT_T50_DONE).

MEANING: every data obligation of H1 (the large-factor gate of PR #336918) is now either kernel-verified (File A cert, dual-sum total) or one compile away. On RC=0 the next step is pure wiring: instantiate inc q from the inc-chunks, hcons via the probe getD lemmas, hdisj from l1_pair_kill_m (pair-independence), mass bound from f_mass_total + per-block sums -> H1 proof -> r-compile of reductions/...H2.R1.lean -> push to the PR branch.

PARALLEL LANES: s2 chunk batch healthy (146 RC=0 total, s2 44/346); wire poller live. rigid_kill_m (gated core H2) remains the Mertens-scale research wall - no new attack this turn.

NEXT: (1) check INJECT_T50_DONE RC; (2) on RC=0 write + compile the H1 wiring file; (3) a215486 s2 unattended; (4) desk note t51 with wiring status.
