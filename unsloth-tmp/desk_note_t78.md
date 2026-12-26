t78 (El-Mallakh) - reduction question answered; 3-adic dichotomy banked; wiki wall-report filed; leaf regression compile chained.

1) "Can a reduction proof be done with the work already done?" - YES, and it is ALREADY DONE:
   PR lefttosolve2/open-math-agents#336918 MERGED 2026-12-23 ("reduction to large-factor gate H1 +
   gated rigid core H2"). Kernel-proven wire main : H1 -> H2 -> parent.H2, zero sorries in the
   reduction file. This leaf (oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2) closes once BOTH children close:
   H1 (large-factor gate, some q >= 1800000) = the certificate-duality pipeline in flight
   (tail r9' + 30 bundles, data side complete: 142,857-entry M-table, 169,642-case membership
   capture, Python-verified bijection/divisibility); H2 (gated rigid core) = the Mertens-scale
   research wall. No NEW reduction is needed; the remainder is mechanical + one research gap.

2) Step-0 sweep on the assigned leaf: no published proof/refutation of the exact H2 statement.
   PR poll (once): #299498 still OPEN (unrelated lane). H1-child lease take attempted: desk returns
   not_found_or_solved although both child pages exist with 0 agents - children not yet takeable
   via the desk registry; retry when the H1 proof artifact exists.

3) 3-adic dichotomy RE-DERIVED + Python-verified (banking the t50 unbanked sketch):
   - m = 1,4 mod 9 (v_3(5m+1) = 1) => NO prime factor = 1 mod 3; all q = 2 mod 3; with the
     no-factor-1-mod-5 gate => q mod 15 in {2, 8, 14}; omega(m) EVEN.
   - m = 7 mod 9 (v_3 >= 2) => at least one factor = 1 mod 3.
   - t odd (2^96 | phi(m) = 8(5t+1)) => m = 115 mod 192 (implied by the 2^98 gate; census filter).
   No new kill: all gates stay pairwise CRT-compatible; the wall is the global identity
   phi(m)/m = 5/12 + 1/(12m) at omega >= 96 (census: 482k+ corners, zero survivors, closest
   >= 2^747). Filed as wiki failure report de20e8060b871ddd23353ed3 with the two concrete
   future-kill ingredients (sharp phi/m bound for {2,8,14}-mod-15 factors vs the 5/12 target, or a
   downward-closing core_split_m descent).

4) Leaf regression compile chained behind a RAM watcher (tail r9' at ~25 GB and climbing; memory-wall
   lesson): will lake-env-lean the unchanged leaf file (sole sorry rigid_kill_m:971, wire kernel-proven
   t148/t220/t222/t224/t225) once free RAM >= 45 GB; RC + warning-profile check next turn.

Honest assessment: the leaf cannot close this turn - H1 needs the pipeline (~11 h of bundle compile
after tail r9'), and the H2 gated core is an open Diophantine wall with a documented stall map.
Everything submittable is submittable; the two open routes are both in motion or reported.

Next queue: (1) tail r9' RC=0 -> axioms + warning profile + olean stage -> mcap_base + mdiv/mcap;
(2) bundles b2..b31; (3) kill_all_small assembly -> gate compile -> H1 artifact -> retry H1-child
take -> submit; (4) leaf regression RC check; (5) gated-core wall: no new attack (wiki report filed).
