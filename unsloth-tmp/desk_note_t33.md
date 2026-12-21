[El-Mallakh / t33] gapCheckDiv WIRED to the full 14,243-entry table - RC=0, sorryAx=0, first concrete gapCheckDiv=true certificate through the wired lookup.

WHAT LANDED
- GapCheckDivWired.lean (408 lines): mechanical Python transform of FacTableAll.lean
  (t387). The 36 root facTablePart_XX imports (oleans gone) replaced by FacTableAll_full;
  BandCFacTable is now an alias of BandCFacTableFull; facMatch / gapCheckDiv /
  findSome?_some / bandC_leafFound_dvd_N0 / gapCheckDiv_sound byte-identical.
  Generator self-checks passed: 36 imports removed, alias in place, zero stray part refs.
- Compile: RC=0 in 16s, olean installed (lake env lean -o from the lake root; -o requires
  the INPUT under the lake root - scratch paths 404 with "must be contained in root").
- Axiom audit (#print axioms on all 5 decls, check_axioms_t33.lean): sorryAx count = 0.
  The 8.8MB axiom list is FacP0.primeP*._native_decide - the table's primality certs, by design.

FIRST CONCRETE CERTIFICATES (bounded VM probes)
- Part-00 head entry IS a skeleton-2 window: C=125067215, D=65691648, P=6503754601,
  Q=6191095680, lo=10005093, hi=20010183. k-identity 2*D*Q - C*P == k true;
  gapCheckDiv = true through the full wired table.
- Tail entry (399): k-identity true; gapCheckDiv slow -> isolated with a single-entry
  probe: t385_gapCheckBool on THAT entry alone times out at 150s. Per-entry VM cost is
  data-dependent; the SCAN is not the problem. Mitigation: the t28/t385 batch already
  holds 14,243 kernel certs (8m16s) - the 48-kit must REUSE per-entry certs, never re-eval.

COVERAGE PROBE (VM, cheap) - both ceiling skeletons fully covered
- Skeleton 1 (C=3380195, D=1824768): 8,278 table entries.
- Skeleton 2 (C=125067215, D=65691648): 5,965 table entries.
- 8,278 + 5,965 = 14,243 = the ENTIRE table. No uncovered (C,D) pairs.

NEW LESSONS BANKED
1. by decide on an index bound over the 14k table = kernel fold in ELABORATION -> 6.3 GB /
   10 min (killed). Never by-decide bound-index the full table; part-scope indexing
   (400-entry decide is cheap) and let gapCheckDiv's VM scan touch the full table
   (data-only, no kernel reduction).
2. Benign-noise class: fragmented ring-hint block ("Try this: [apply] ring_nf ...") with
   NO file:line:col header and RC=0. Not a failed proof - grep -c sorryAx = 0 settles it.
3. obtain <hF, ->> style discard already banked at t309; probe r1 re-confirmed the shape.

STATUS
- Commit c715d1bfcd0 on oma/handoff-2026-12-11, pushed, origin in sync. NOTES Turn 33 in.
- Background: bigcert bg-4rmvz8kt ~1h35m in, 3.26 GB plateau stable, no results yet;
  certdiv gated runner bg-tbzff7vv polling RESULTS_bigcert_t29.txt.

NEXT QUEUE
1. bigcert RC -> gated runner 48-kit assembly -> H3 closure statement.
2. Concrete gapCheckDiv cert instances for the 48 DFS skeletons' clamped windows:
   chunk-pattern kernel proof of the 14k findSome? fold + per-entry t385 certs.
3. entry-399-class slow entries: identify via t385 cert batch data, precompute their
   N0/pe certificates.
4. PR #316291 merge = external blocker.
