DONE: (t256, lead) LARGE-FACTOR GATE IS NOW A KERNEL THEOREM.

- gate_apply_t254.lean compiles RC=0, 0 errors: closed 579-line X=200 bridge
  (bound_at_X200: every L1-independent set of node indices of the X=200
  instance has summed rational weight <= B200b = 0.711118419473773) + app
  namespace OMA.A254576ApplyT254:
  * kill_all_below_200 : (n+1 = 3*phi(n), Squarefree n, primeFactors subset
    [7,199], L1-independent, n >= 16807) -> False, via sum 1/(q-1) <= B200b
    bridge vs log(3n/(n+1)) >= log 3 - 1/16807 > B200b (Real.log_three_gt_d9).
  * large_factor_gate : same hypotheses -> exists q in n.primeFactors, 200 <= q.
- Leaf proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.lean integrated: 330 -> 1169
  lines, RC=0 0 errors, sole warning = the intentional Mertens-wall sorry
  (line ~1145). sibling_kill_n now derives hbig : 16807 <= n
  (n_ge_seven_pow_five) and hgate : exists q >= 200 prime factor, both
  kernel-proven. The remaining sorry is exactly the open core: kill any n
  with a prime factor >= 200 (Mertens-scale wall; external t229 artifact
  lts/sibling_cert3m_t229.json is the X=3e6 analogue, not yet in kernel).
- Scratch synced: bridge_mass_t250.lean 579 lines, gate_apply_t254.lean added.
- Commit d43d95ff83f pushed to oma/handoff-2026-12-11 (fork).
- NOTE: previous turn's desk-note POST failed (missing unsloth-tmp dir under
  repo root); this note re-files it. Next: attack the open core - candidate
  routes: (a) push the finite MWIS certificate outward (t231/t232 machinery),
  (b) descent on a large factor q | n via q | 3*phi(n/q)+1, (c) literature
  proof of the n+1 = 3*phi(n) squarefree-odd classification.

