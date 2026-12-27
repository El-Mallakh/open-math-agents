## Reduction #6 of the a254576 H2-step: the 2-adic v2-ladder

**Stacks on #377459 (R5, mod-15 CRT pinning).** File: `reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R6.lean` (723 lines, 28 declarations, no `sorry`/`axiom`/`native_decide`).

### The new content: nothing in the chain was ever 2-adic

R2-R5 are all mod-3/5/15. But the wall `12*phi(m) = 5*m+1` carries an unused 2-adic rigidity:

- `m` odd squarefree => every prime factor `q` of `m` is odd => `2 | q-1` for all of them
  (`ne_two_of_mem_primeFactors_r6`, `two_dvd_pred_r6`);
- Euler product + `prod_mul_distrib`/`prod_const` => **`2^omega(m) | phi(m)`**
  (`two_pow_card_dvd_totient_r6`);
- `v2(12) = 2` => the **ladder** `2^(omega(m)+2) | 12*phi(m) = 5*m+1`;
- with `omega(m) >= 96`: **`2^98 | 5*m+1`** (`two_pow_98_dvd_r6`);
- solving `5*m = -1 mod 2^98`: `5*m+1 = j*2^98`, `1 <= j <= 4` by the bound, and
  `5 | j*2^98 - 1` forces `j = 4` (residues 3,2,1,0 for j=1,2,3,4) =>
  **`m % 2^98 = (2^100 - 1)/5`** exactly (`pin_mod_2pow98_r6`), the unique
  representative `< 2^98`.

### Coherence certificates (kernel-proven by `norm_num`)

- `pin_compat_mod32_r6`: `(2^100-1)/5 % 32 = 19` - the mod-32 shadow of the new pin is
  **exactly** the existing gate `m % 96 = 19` (which comes from `p % 96 = 1`, `p = 5*m+2`).
  The ladder *explains* the mod-96 gate; the hypothesis set is 2-adically coherent.
- `pin_dvd_compat_r6`: `2^98 | 5*((2^100-1)/5) + 1` (in fact equals `2^100`).

### What the child gets

`H1r`/`H2r` = `H1q`/`H2q` of #377459 **plus** the pin `m % 2^98 = (2^100-1)/5`.
The wire derives the pin **in situ** for every `m` (one `have`, two applications of the
ladder), so `main : H1r -> H2r -> parent.H2` - **zero new open content**, the pin costs
the child nothing, and the child's case-split toolkit is strictly stronger (a fixed
98-bit residue class on top of everything R2-R5 proved).

### Honest status

Same wall as #377000 / #377173 / #377385 / #377459 - **this reduction adds no kill.**
It adds the sharpest known 2-adic pin of `m` and certifies the coherence of the
existing mod-96 gate with the 2-adic structure of the equation. Case A remains the
suggested first target.

### Evidence

- Python pre-checks (all before any kernel work): `(2^100-1)/5 = 253530120045645880299340641075`
  exact; `% 32 = 19`, `% 8 = 3`; j-uniqueness; ladder `2^(omega+2) | 12*phi(m)` verified on
  1633 random odd squarefree `m` + a 12-prime-factor instance.
- Kernel compile: r1 unterminated header comment (`-/` missing); r2 five classes
  (`mem_primeFactors` 3-conjunct iff without `hm0`; `eq_two_or_odd` returns `q % 2 = 1`
  directly; `rw [<- pow_add]` closed the goal itself; ModEq chain direction - `Nat.mod_modEq`
  points `a % b -> a`; `/--!` vs `/-!` before `namespace`); r3 two classes (same ModEq
  direction + unused `hm0`); r4 clean.
- 16 kernel-proven declarations copied programmatically from R5 (`_r5 -> _r6`, credit
  chain `_r4 -> _r5 -> _r6` preserved in comments, zero hand-transcription).
