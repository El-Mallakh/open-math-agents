## R12 for oeis-a014197.R1.H2.R1.H2: the parity shrink + corner kills

**Stub: 12 -> 10 disjuncts. R5/R6 GONE.** Stacked on #438994 (R11).

### The kill (pure structural realisation, zero search risk)
t403's residuals R5 and R6 both carry `¬ 4 ∣ x` — but R11's own S6/S7
(`partner_double`/`partner_half`) close **every** ¬4∣x world by a parity
case split (¬2∣x → y = 2x; 2∣∣x → y = x/2). The t403 routing sim parked
those worlds as residuals without trying the parity closures.
`HthirteenDeep5` (12 disjuncts) therefore shrinks to `HthirteenDeep6`
(10): R5/R6 vanish; R1/R4 sharpen with `∧ 4 ∣ x`.

### Two corner kills (B-absorption probes, t404)
All φ identities verified over grids a = 2..10, c = 1..6 as exact
integers **before** kernelization (`probe_t404.lean`, RC=0):

* **W2a** (new unitary family, NO gate): `φ(2^a·3^c·13³·157) =
  φ(2^(a+2)·3^(c+1)·13⁴)` ∀a≥2, c≥1 — ratio 316368/316368, the banked
  S4 core. Closes R2's 3∣x half for **every** c.
* **W2b**: `φ(2^a·7·13³·157) = φ(2^(a-1)·157·24337)` ∀a≥2 (24337 is a
  never-prime of the R2 world). Closes the 7-only half for 7∣∣x.
* **R3** 2-adic block: F1 `φ(2^a·3) = φ(2^(a+1))`; L2 `φ(2²·3²) =
  φ(13)`; F2 `φ(2^a·3^c) = φ(2^(a-2)·13·3^(c-1))` (13 = never-prime).
  Closes everything except the (v2 = 2, v3 ≥ 3) corner.

### Kernel
`reductions/oeis-a014197.R1.H2.R1.H2.R12.lean` — 800 lines, **RC=0,
zero sorry, zero warnings** (8 rounds). 16 new top-level decls, all
`[propext, Classical.choice, Quot.sound]`.

Biggest lesson banked: **the omega-divergence trap** — `omega` scans
the whole context; with ¬49∣x, ¬13⁴∣x, ¬157²∣x, ¬24337∣x in scope its
residue case analysis diverges (800k heartbeats, deterministic
timeout). Diagnosed by mini-file bisection; fix = pure terms
(`Nat.sub_add_cancel (Nat.le_of_succ_le ha2)`).

### Leaf
181 → 192 lines. `thirteen_deep5_world` replaced by
`thirteen_deep6_world` (ten disjuncts); solution =
`R8.main8 deep4_world (R11.thirteen8_of_deep5 (R12.shrink
thirteen_deep6_world))`. RC=0; warning profile identical to baseline.

### Residuals after R12 (ten)
Old six + R1′ (probe-dead at absorption depth 2) + R2corner
[4∣x, ¬3∣x, 49∣x] + R3corner [¬8∣x, 27∣x] + R4′.

### Next (t405)
W4 families (already probe-verified) → kernelize; kills everything in
R4′ except (v2 = 2, 13³∣∣x, 27∣x). Then the 157²/342733² corners with
24337-absorbed bases.
