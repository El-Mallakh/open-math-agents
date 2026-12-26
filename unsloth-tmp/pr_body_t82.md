## Reduction #5 of `oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2` — mod-15 CRT pinning of both cases

Credit: @El-Mallakh. Refinement of #377385 (R4, structural mod-3 package).

### What is new

R4's docstring claimed that in Case A the no-factor-1-mod-5 gate pins the prime
support into `{2, 8, 14}` mod 15. That claim **implicitly used `¬ 5 ∣ m` as
well** — the gate `q % 5 ≠ 1` alone leaves `{2, 5, 8, 14}` (verified by
pre-check; `5 mod 15` is admissible for the gate). R5 closes the gap honestly
and kernelizes the full residue geometry of both cases:

| lemma | content |
|---|---|
| `factor_mod5_ne_zero_r5` | `¬ 5 ∣ m` forces every prime factor `q` to have `q % 5 ≠ 0` — the missing hypothesis behind R4's claim |
| `caseA_support_mod15_r5` **(headline)** | Case A + equation forces **every** prime factor `p` into `p % 15 ∈ {2, 8, 14}` — CRT of R4's `p % 3 = 2`, the mod-5 gate, and the new fact |
| `caseA_factor_ne_two_r5` | `m` odd excludes the trivial factor `p = 2` → Case A support = odd primes, `p % 15 ∈ {2, 8, 14}` — exactly the census's admissible set |
| `caseB_witness_mod15_r5` | Case B witness pinned into `q % 15 ∈ {4, 7, 13}` |
| `mod15_key_A_r5` / `mod15_key_B_r5` | isolated T3A standalone keys (fat-context omega lesson, t79/t220/t81) |

`H1q`/`H2q` carry the pins as explicit hypotheses; the wire derives every one
of them **in situ** from 12 kernel-proven copies extracted programmatically
from R4 (`_r4 → _r5`, credit lines above each, zero hand-transcription).

### Evidence

- Pre-checks (exact integers): Case A pin `{2,8,14}` under `¬5∣m`; gate-only
  pin `{2,5,8,14}` (confirms the R4 overclaim); Case B pin `{4,7,13}` — 0 failures.
- Compile **RC=0, zero warnings** (r2; r1 was one error class: `-/-` inside a
  docstring closes it early — `-/` substring — lesson banked).
- 597 lines; no `sorry`, no `axiom`, no `native_decide`.

### Honest status

Same wall as #377000 / #377173 / #377385: the remaining content is the global
product identity `phi(m)/m = 5/12 + 1/(12m)` at `omega ≥ 96`. What R5 adds is
that **no in-child residue derivation remains documented anywhere in the
chain** — the residue admissibility geometry of both cases is complete and
kernel-proven, and Case A's factor set is now exactly characterized (odd,
`p % 15 ∈ {2,8,14}`), which is the input the product-bound kill needs.
