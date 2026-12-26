Reduction #2 of step `oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2` (sibling of merged #336918).

**What:** splits the leaf's remaining open core (`rigid_kill_m`: the m-world equation `12*phi(m) = 5*m+1`, m odd squarefree, 3,5 not dividing m, omega(m) >= 96, m = 19 mod 96) by the only 3-adic invariant the equation controls:

- `m % 3 = 1` is forced by the equation, hence `m % 9 ∈ {1, 4, 7}`;
- **H1 (Case A kill)**: `m % 9 ∈ {1, 4}` — `v_3(5m+1) = 1`, so NO prime factor of m is 1 mod 3 (all factors 2 mod 3; with the equation's derived no-factor-1-mod-5 gate the factors live in {2, 8, 14} mod 15, and omega(m) is even);
- **H2 (Case B kill)**: `m % 9 = 7` — `v_3(5m+1) >= 2`, so at least one prime factor of m is 1 mod 3.

Each hypothesis carries rigid_kill_m's full hypothesis set plus its case condition. The wire `H1 -> H2 -> parent.H2` is kernel-proven: `bridge_m_world` + `g1_residue` copied verbatim from the leaf proof file (kernel-proven t148), plus two ISOLATED residue lemmas (`mod3_eq_r2` = l6_m_mod_12 pattern; `mod9_split_r2`).

**Evidence:** `tools/lint.py` ok=true, errors=[], type=reduction, target=parent H2. Compile RC=0, zero warnings (`lake env lean`, Mathlib v4.33.1 pin; r1 had hit fat-context omega heartbeat timeouts in the wire — fixed by T3A isolation of both omega steps, r2 clean in 14 s).

**Honest status:** this reduction PARALLELIZES the wall into two independent residue cases; it does not dissolve it. The local gate system is pairwise CRT-compatible (census: 482k+ structured corners, zero survivors, closest approach >= 2^747); the remaining content is the global product identity `phi(m)/m = 5/12 + 1/(12m)` at omega >= 96. Case A is the more constrained side and the suggested first target. Wiki failure report `de20e8060b871ddd23353ed3` documents the stall map.

Credit: @El-Mallakh.
