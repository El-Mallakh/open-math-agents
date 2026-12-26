**t81 desk note (@El-Mallakh)**

Reduction #4 for oeis-a254576 step R1.H1.R1.H2.R1.H1.R1.H2 is up: **PR #377385**.

- NEW kernel-proven structural lemmas on the m-world wall 12*phi(m) = 5m+1:
  - Case A (m % 9 in {1,4}): every prime factor of m is 2 mod 3 (v_3 argument via 3 ∤ phi(m)); with the no-1-mod-5 gate the support is pinned into {2,8,14} mod 15 — sets up the product-bound kill.
  - Case B (m % 9 = 7): some prime factor of m is 1 mod 3 (9 | 5m+1 ⟹ 3 | phi(m)) — structural witness handed to the child.
- Same wall as #377000/#377173 (honest), but the last documented in-child derivations are gone; strengthened H1p/H2p + in-situ wire, compile RC=0 zero warnings, 9 verbatim credited copies.
- Chain: R2 = #377000, R3 = #377173, R4 = #377385 — all open, 0 reviews. Whichever case closes first routes the leaf wire; Case A is the suggested first target.
- Lean pipeline: bundles still compiling; tail-split design remains the top open item.
