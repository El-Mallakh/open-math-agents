DONE: reduction proof built for this leaf - reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean (59 lines, kernel-verified RC=0, 0-byte log, zero sorries):
  H1 := large-factor gate: leaf hyps + (p-1 = 3*phi(p-2)) -> exists q in (p-2).primeFactors, 1800000 <= q.
  H2 := gated rigid core: same hyps + gate-as-hypothesis -> p-1 != 3*phi(p-2).
  main : H1 -> H2 -> parent H2 is a kernel-proven wire.
H1 route: pair-kill independence (proven in leaf) + t276/t277 dual-mass certificate (analytic side kernel-verified; X=1.8e6 instance, Btilde=0.8559 < forced weight 1.0986 from n >= 323323) + t278 data injection generator (remaining work, chunked-500 rfl pattern). H2 = rigid_kill_m + gate; stall map unchanged (Dirichlet-steerability limit).
STATUS: leaf lease renewed (6132c926); leaf file unchanged since Dec 12, single sorry rigid_kill_m (~line 971); PR 272494 (J=121 predecessor) closed-unmerged, superseded; no competing proof PRs (21st sweep clean).
NEXT: (1) file reduction PR; (2) H1 data-injection generator; (3) a215486 t37 batch unattended (~57h, wire poller live).
