## R11 for oeis-a014197.R1.H2.R1.H2 (step H2 of reduction R1.H2.R1, t403)

Stacked on #438697 (R10). Kernel-verified: **RC=0, zero sorry, zero warnings**; all 13 new top-level decls depend only on `[propext, Classical.choice, Quot.sound]`.

### What this adds

The bare `2029^2 | x` world of `HthirteenDeep4` becomes a **full case tree**. Key structural realisation: the leaf stubs are *bare* (no 1806², no 8-never hypotheses inside the stub), so the t401-banked `{3,7}`-gated twin `φ(3·7·13⁴) = φ(13³·157) = 316368` is **usable at the stub level**.

All nine closures lift by a common `φ(2029^m)` factor (`m = padicValNat 2029 x`, kept symbolic via `exists_split2029` + the generic `swap2029_world`):

| Closure | Core identity | Gate |
|---|---|---|
| S1 / S10 | φ(13²) = φ(157) = 156 | none (unconditional) |
| S2 | φ(13·157) = φ(1873) = 1872 | 1873 never \| x |
| S3 | φ(13²·157) = φ(24337) = 24336 | 24337 never \| x |
| S4 | φ(13³·157) = φ(3·7·13⁴) = 316368 | 3, 7 never \| x (t401 banked!) |
| S9 | φ(13) = φ(21) = 12 | 3, 7 never \| x |
| S6 / S7 | φ(2m) = φ(m), m odd | none (y = 2x / y = x/2) |
| S8 | φ(3·2^(a−1)) = φ(2^a), a ≥ 2 | 3 never \| x |

A Python routing simulation over the full flag grid (v13 ∈ 0..3, v157 ∈ 0..1, gates 3/7/1873, v2 ∈ {0, 1, ≥2}) proves **every** 2029²-world routes to a closure or a residual: **126 of 192 worlds close (65.6%)**.

### Residual upgrade

`HthirteenDeep4` (7 disjuncts) → `HthirteenDeep5` (12 disjuncts): the old six + six honest 2029²-world residuals R1–R6 (gate-failure corners and the probe-dead `φ⁻¹(2028)` corner).

### Files

- `reductions/oeis-a014197.R1.H2.R1.H2.R11.lean` (890 lines, new)
- `proofs/oeis-a014197.R1.H2.R1.H2.lean` (149 → 181 lines; `thirteen_deep5_world` stub, sorry line 151; warning profile byte-identical to baseline)
- probes + all compile logs under `.oma/scratch/` (re-runnable)

### Provenance

Carmichael's totient conjecture desk step; wire chain R11 → R10 → … → R1; credit @El-Mallakh, kernel work by unsloth-studio.
