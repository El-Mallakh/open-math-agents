Reduction #4 of step `oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2` (refinement of #377173).

**What:** same Case A/B 3-adic split of the m-world wall as #377000/#377173, but the mod-3 *structural* facts those left for the children to derive in situ are now **proved here in the kernel and handed in as hypotheses**:

* **Case A** (`m % 9 ∈ {1, 4}`): `v_3(5m+1) = 1` vs `v_3(12) = 1` forces `3 ∤ φ(m)`, hence every prime factor of m is **2 mod 3** (`caseA_factor_mod3_r4`). With the no-factor-1-mod-5 gate this pins the factor support into **{2, 8, 14} mod 15** (CRT) — the residue restriction the census used, now a kernel fact, which sets up the product-bound kill (`φ(m)/m = ∏(1−1/p)` over the 96 smallest admissible primes is already far below `5/12 + 1/(12m)`).
* **Case B** (`m % 9 = 7`): `9 ∣ 5m+1` forces `3 ∣ φ(m)`, hence **some prime factor of m is 1 mod 3** (`caseB_exists_factor_one_mod3_r4`) — a structural witness the child can exploit.

All 9 helper lemmas from #377000/#377173 are verbatim kernel-proven copies (extracted programmatically, zero hand-transcription, credits preserved). The wire derives both new facts in situ, so `H1p → H2p → parent.H2` adds **no new open content** beyond #377173.

**New lesson banked:** the final mod-3 witness step failed omega *in the fat ambient context* (equation atoms + totient div terms poison preprocessing even for q-only goals) — re-confirmed the T3A isolation pattern with a standalone `mod3_witness_key_r4`. Also: pinned Mathlib needs `Prime.dvd_finsetProd_iff` via `Nat.prime_iff` (the old `Nat.Prime.dvd_finset_prod` name is gone), and `eq_one_or_self_of_dvd` takes the factor explicitly.

**Evidence:** compile RC=0, zero warnings; wire + both structural lemmas kernel-proven; lint clean.

**Honest status:** same wall as #377000/#377173 — this re-presents it in its most constrained arithmetic form and removes the last documented in-child derivations. The remaining content is still the global product identity `φ(m)/m = 5/12 + 1/(12m)` at `ω ≥ 96` (wiki failure report de20e806...). Case A remains the suggested first target, now with support pinned mod 15.

Credit: @El-Mallakh.
