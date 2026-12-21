# MASTER REDUCTION - oeis-a215486.R1.H2.R1.H2 end to end (turn t31, 2026-12-20)
# (problem node oeis-a215486.R1.H2.R1.H2, lease 93ca0f5f; consolidates t1-t30)
#
# Purpose: one document that maps the NODE CLAIM to every artifact the lane has
# built, states exactly which arrows are kernel-proved / in flight / open, and
# isolates the single genuinely-open component. The t29 wiring reduction
# (REDUCTION-wiring_a215486_t29.md) covers only the R3 swap; this is the full
# chain above it.

## 0. The claim (node target, verbatim from the live brief)

    def H2 : Prop :=
      ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n → 4 ≤ n.primeFactors.card →
        (n - 1) % Nat.totient n ≠ 0

module OMAReductions.R_oeis_a215486_R1_H2_R1 (merged, PR lefttosolve2#153919);
submission file proofs/oeis-a215486.R1.H2.R1.H2.lean; 8 points.
This is the open core of LEHMER'S TOTIENT PROBLEM restricted to 4 ≤ ω(n):
φ(n) | n-1 with n odd squarefree composite has been open since 1932.

## 1. The reduction graph (every arrow = a file + its kernel state)

    S_oeis_a215486.main  (Lehmer, OPEN; OMAStatements, sorry)
      ↑ R1 (root reduction, merged)
    R1.H2  (odd squarefree composite, all ω; merged)
      ↑ reductions/oeis-a215486.R1.H2.R1.lean  (@givanse, MERGED #153919)
        H1': ω ≤ 3   - classical (Lehmer 1932 small cases), proved on the desk side
        H2': ω ≥ 4   - == the NODE CLAIM (section 0)
      ↑ reductions/oeis-a215486.R1.H2.R1.H2.R1.lean  (El-Mallakh t1, kernel-ACCEPTED,
        axioms within propext/Classical.choice/Quot.sound; PR #316291 OPEN since 12-18
        - the three child steps are not takeable until it merges)
        H1: 4 ≤ ω ≤ 13                      - the KIT (section 2); constructive,
                                              self-contained (no literature dependence)
        H2: 14 ≤ ω < 40000000 ∧ 3 | n       - VACUOUS by Burcsi-Czirbusz-Farkas 2011
                                              (3 | n ⇒ ω ≥ 40000000); zero content,
                                              needs only a vacuity formalization
        H3: 14 ≤ ω ∧ (3 ∤ n ∨ ω ≥ 40000000) - THE OPEN CORE. No published bound
                                              resolves it (Luca-Pomerance 2011 counting,
                                              Burek-Zmija 2019 n-bound: no help).

    main : H1 → H2 → H3 → node-H2  (decidable case split on primeFactors.card and 3 | n;
    PROVED, the reduction file itself is the proof).

## 2. What the kit proves: H1 (4 ≤ ω ≤ 13), constructively

Band structure (t373_h1_kit.lean, single-file kit; t375_ratio.lean bounds GREEN,
axiom gate clean):

  BAND A (3 | n, 4 ≤ ω ≤ 13):  mod-3 sieve (t374_bandA_sieve.lean, RC=0) =>
        k ≡ 1 (mod 3); exact ratio bound n < 4·φ(n) (t375 b3_bound, base 3..43,
        m ≤ 13: 3.5281 < 4) => k ≤ 3 => k = 1 => engine (φ < n-1 for squarefree
        ω ≥ 2).  PROVED AND WIRED into h1_skeleton.
  BAND B (3 ∤ n, ω ≤ 6):  ratio ≤ 1.9493 (base 5..19, m ≤ 6) < 2 => k = 1 =>
        engine.  PROVED AND WIRED.
  BAND C (3 ∤ n, 7 ≤ ω ≤ 13):  ratio ≤ 2.4032 (base 5..47, m ≤ 13) < 3 => k ≤ 2;
        k = 1 dead by engine; k = 2 is the Lehmer equation n = 2·φ(n) + 1.
        ELIMINATED by the certificate stack (t6-t30), skeleton-by-skeleton:
          - ω = 7: proven cap + 120-set check (t6)
          - ω = 8: SFFT elimination (t6)
          - ω = 9..13, m ≤ 2: t376 enumeration
          - ω = 9..13, m ≥ 3: 676 skeletons =
              623 mod-p death pairs  -> bandC_k2_death_cert.lean (628 examples,
                                        RC=0, 0-byte log; independent verifier PASSED)
                5 proven per-level caps -> same file (18-digit decide)
               48 DFS'd              -> bandC_k2_dfs_cert stack:
                46 small trees (≤ 6124 nodes): bandC_elim + native_decide,
                    kernel core bandC_k2_dfs_core.lean RC=0 ZERO SORRY (t13);
                    eliminations + node-count cross-checks PASSED (t14 r1)
                 2 ceiling skeletons (136,133 / 406,107 unclamped nodes,
                    OOM-impossible on this box - t15 measurement):
                    clamped recursor bandCRecDiv (t27, RC=0 zero sorries,
                    staged olean) + gapCheckDiv_sound (t26, FacTableAll, 0
                    sorries) + 14,243 gap certificates (t385: 36/36 RC=0)
                    + bridge bandC_elimDiv (t29 probe, RC=0 in 15 s) +
                    elimDiv_s1/s2 = bandC_elimDiv_bigcert_t29  <-- IN FLIGHT (t31 restart)

Trust model: native_decide compiled eval for the search traces; kernel-checked
pruning logic (bandCRec_sound / bandCRecDiv_sound, zero sorry); every skip
window certified by the shipped factorization table (fail-closed lookup).

## 3. The honest consequence

Node-H2  ⇐  H1 ∧ H2 ∧ H3, where H2 is vacuous and H1 is the kit. Therefore:

    node closes  ⟺  H3 closes  (plus trivial H2 vacuity + kit assembly).

H3 is the published open core of Lehmer's problem - no route is known. The
node's desk forecast (0.1) is correct, and this document exists to make that
precise: the 25-turn kit does NOT close the node; it (a) constructively proves
the whole 4 ≤ ω ≤ 13 band WITHOUT relying on the Cohen-Hagis citation (the
citation route needed their 1980 paper, not open access - the kit made it moot),
(b) builds the complete kernel-certificate infrastructure (clamped DFS +
factorization tables + Pocklington primality pipeline, 87,465/87,465 certified)
that any future attack on H3 would reuse, and (c) closes the H1 desk step the
moment PR #316291 merges.

## 4. Residual obligations (exact, with owners)

  (a) bigcert: elimDiv_s1/s2 (bg-4rmvz8kt, relaunched t31 after the 9-h idle;
      memory plateau 3.2 GB = clamp holding). Gated: run_certdiv_t30.sh
      (bg-tbzff7vv) builds the olean + compiles the 48-elimination div kit on
      RC=0. Fallback if infeasible even clamped: t15 plan 2b (kernel-proven cap
      argument, no tree).
  (b) facP chunk 30 (bg-x7ykpysb, solo -P 1 after the t31 memory wall; 29 was
      the other victim, RC=0 at 11:01) -> stage C (36 fac parts, -P 3) ->
      stage D (FacTableAll.lean, 0 sorries since t26; -P 1 fallback if it OOMs)
      -> stage E (t384 wall-victim rerun, audit only).
  (c) assembly: the div kit swap is PRE-STAGED and stubcheck-validated (t30,
      9/9 generator self-checks, RC=0 parse gate); on (a)+(b) it is a text swap.
  (d) H1 step file wiring: BLOCKED on PR #316291 merge (open since 12-18; the
      steps H1/H2/H3 are not takeable until it merges - owner action or a
      re-file per the t1 batch-send recipe).
  (e) H2 vacuity: needs either a BCF-2011 formalization or a written vacuity
      reduction (3 | n ⇒ ω ≥ 40000000 cited; the hypothesis band is empty).
      Not started; small.
  (f) H3: OPEN. Research frontier; no known route. This is the node's true
      remaining content.

## 5. Evidence table (pointer per claim)

  artifact                        state            pointer
  t375_ratio.lean                 GREEN r3         compile_t375_ratio_r3.log
  bandA_sieve / engine / kit      WIRED, 0 sorries t373 kit r6 (Band-C sorry ->
                                 (pre-t14)         closed by the cert stack)
  bandC_k2_death_cert.lean        RC=0, 628 ex.    t8 compile log + JSON verifier
  bandC_k2_dfs_core.lean          RC=0, 0 sorries  t13; olean staged
  bandC_k2_dfs_cert (split)       eliminations +   t14 r1 (retracted OOM r1/r2;
                                 cross-checks OK   split arch t15)
  FacTableAll.lean                0 sorries        t26; compiles at stage D
  bandCRecDiv_stage.olean         staged RC=0      t27 r12
  t385 gap certs                  36/36 RC=0       RESULTS385.txt (14,243)
  bandC_elimDiv probe             RC=0 15 s        t29 probe log
  bandC_elimDiv_bigcert_t29       IN FLIGHT        bigcert_t29.log (t31 restart)
  div kit (t30)                   stubcheck RC=0   certdiv gate armed
  PR #316291                      OPEN since 12-18 blocks steps H1/H2/H3

## 6. Turn-t31 job state (20:30 local, after the 9-h machine idle)

All three runners were dead at 11:01 with zero RESULTS written (session-scoped
processes; the banked t28 lesson). Relaunched as terminal background tasks:
bg-4rmvz8kt (bigcert, lean PID 42936 at the 3.2 GB plateau), bg-x7ykpysb
(chain t31b: chunk 30 solo, then C/D/E; the t31b variant skips chunk 29 which
is already RC=0), bg-tbzff7vv (certdiv gate, polling RESULTS_bigcert_t29.txt).
Audit stage 1 (clamped node counts K1/K2, optional artifact) probe ran 10 min
without finishing -> relaunched under run_audit_t31.sh's 4-h timeout only after
(a) lands, to avoid CPU contention on the critical path.
