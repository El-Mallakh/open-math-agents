#!/usr/bin/env python3
"""t215: assemble the mo-285146.R1.H2 proof skeleton from the SIX banks.
Banks: t175, t176, t178, t189, t192 (t191 skipped - subsumed by t192, no refs)
+ t196te (the t196-t212 T-E chain: Kearnes Lemma 2.1 -> chain bound -> blocks
1-3 + sliver-kill FULL Form A -> t212 ONE-residue strengthening -> Form B +
GAP B bridge; the bank carries its
OWN `namespace T196te` so it is inserted verbatim, imports stripped, NOT
re-wrapped). Each wrapped bank scoped in its own namespace.
Output: mo285146_h2_skeleton_t195.lean (staging artifact; KEEP until H2 route
resolves - then it becomes proofs/mo-285146.R1.H2.lean and the banks delete).
t215 delta over t213: the t214 DIAGONAL-PULLBACK QUOTIENT section is
banked into t196te (section T214DiagPullback: t213_diagPullback, t213_phi,
t213_phi_mem, t213_range_combo, t213_preimage, t213_phi_preimage,
t213_pullback_diag_quotient - the GAP A residual toolkit; probe_t214.lean
r5 RC=0). BUILDING BLOCK ONLY - no shell delta; the skeleton stays at
EXACTLY 2 sorries.
t213 delta over t211: the GAP A branch now splits on SOME-finite-residue
(Exists M, M.IsMaximal + Finite (R ⧸ M)) instead of all-finite; the
finite-witness sub-case is DISCHARGED in-shell by T196te.t212_formA_one
(ONE finite maximal residue suffices under connectedness - strict
strengthening of t208_sliver_kill_full), so the residual is now exactly NO
finite maximal residue = all residues infinite (t212_huge_no_finite_residue
makes the split exhaustive for huge connected R; t212_huge_no_finite_quotient:
no finite proper quotient AT ALL - the T-A kill mechanism is provably
unavailable in the connected world). GAP B branch unchanged from t211.
Skeleton stays at EXACTLY 2 sorries until the GAP A residual or GAP B closes.
Shell shapes derisked first by probe_t212.lean (r2: RC=0, 0 errors): the
Exists-split discharge shape (by_cases + obtain + absurd/not_le.mpr), the
hconn bridge (IsIdempotentElem defeq); probe r1's 4 errors fixed and banked
as lessons: (1) hMfin typo, (2) comap_isMaximal_of_surjective takes f
EXPLICITLY (section variable (f : F)), (3) hker via simp [mem_ker,
comp_apply, mem_comap, eq_zero_iff_mem], (4) Finite.of_surjective for
(R ⧸ I) ⧸ M' - the EquivFin Quotient.finite instance is SETOID-only, not
Ideal.Quotient. Probe log: unsloth-tmp/compile_probe_t212_r2.log."""
import pathlib

BASE = pathlib.Path(__file__).resolve().parent
BANKS = [
    ("BankT175", "mo285146_h2_t175_lemmas.lean"),
    ("BankT176", "mo285146_h2_t176_lemmas.lean"),
    ("BankT178", "mo285146_h2_thmA.lean" if (BASE/"mo285146_h2_thmA.lean").exists() else "mo285146_h2_t178_thmA.lean"),
    ("BankT189", "mo285146_h2_t189_structural.lean"),
    ("BankT192", "mo285146_h2_t192_sliver_anatomy.lean"),
]
# t211 addition: the t196te bank carries its OWN `namespace T196te` (+ `universe u`),
# so it is inserted verbatim (imports stripped), NOT re-wrapped in a new namespace.
OWN_NS_BANKS = [("mo285146_h2_t196_te.lean", "T196te")]

HEADER = """import OMAReductions.R_mo_285146_R1
import Mathlib

/-!
# mo-285146.R1.H2 - every connected Noetherian commutative ring is a surjective
# image of a single Noetherian domain.

STAGING SKELETON (t215 fold of the t213 file): compiles with EXACTLY TWO `sorry`s
- the two open residuals of the cardinality split. NOT yet fileable (checker
requires zero sorries); it becomes proofs/mo-285146.R1.H2.lean (via the gh-api
fork recipe) when either residual closes. Hygiene: keep this file + the banks
until the route resolves.

Problem: mo-285146.R1.H2 (23pt; parent mo-285146 47pt cascades on close).
Lease (M lane): 89f15fd3-a1a4-4858-98da-bd356ffe9f2f. Agent: Unsloth Studio.
Target def: OMA.R_mo_285146_R1.H2 (OMAReductions/R_mo_285146_R1.lean, merged
#227184; H1 side solved by lennyRug, proofs/mo-285146.R1.H1.lean merged).

Assembled banks (self-contained; the five t175-t192 banks are scoped in private
namespaces; the t196te bank carries its own `namespace T196te`; t191 deliberately
SKIPPED - every t191 statement is re-proved under T192):
  BankT175 - t175_quotient_pow_finite; Theorem A (t175_sliver_kill_separated:
    huge + 2 nonunit + Finite R/(2) + 2-adically separated => #R <= c);
    separation criteria (t175_separated_of_isLocal / _of_isDomain);
    t175_char_zero_auto; t174_padicInt_ideal_classification.
  BankT176 - 2-primary pinning family: t176_two_N_eq_N, det trick, t176_pinning,
    t176_comaximal, t176_s_ne_zero, t176_det_s_unit_imp_N_zero, t176_nonunit_geom,
    t176_N_inter_sR, t176_alpha_local, t176_alpha_iff_2s, t176_alpha_unit,
    t176_comax_inter, t176_quot_natCast, t176_quotient_pow_finite, restated
    Theorem A (t175_sliver_kill_separated_stmt), t176_huge_N_window_fin,
    t176_window_conclusion_false_local, t176_conjecture_alpha_refuted,
    t176_N_finite_of_alpha, t176_no_huge_of_alpha, t176_prime_containing_s_avoids_two,
    t176_residue_finite_of_two_mem, t176_ann_subset.
  BankT178 - T178.quotient_pow_finite (Theorem A discharge route); t178_thmA;
    t178_det_trick; t178_det_s_unit_imp_N_zero; t178_huge_N_window_fin.
  BankT189 - structural: quotient_pow_finite_gen (arbitrary I), mk_pi_pow_le_continuum,
    card_le_continuum_of_iInf_pow_eq_bot; T-A: mk_le_continuum_of_finite_residue_through_ker,
    not_quotient_of_huge_finite_residue, card_le_continuum_of_domain_quotient_and_finite_residue;
    T-B: t189_local_finite_residue_le_continuum; tools: t189_iInf_fg,
    t189_card_quotient_iInf_le, t189_nakayama_iInf(_domain),
    t189_not_separated_of_iInf_ne_bot, t189_huge_forces_nonzero_N.
  BankT192 - sliver anatomy: t192_smul_top, t192_iInf_le_smul, t192_exists_killer,
    t192_quot_separated, t192_mk_pi_pow_le_continuum, t192_card_quotient_iInf_le,
    t192_huge_sliver_card, t192_sliver_anatomy (6-way conjunction: sliver ne bot,
    c < |N|, |R/N| <= c, N = m*N as submodules, killer r exists, N <= m^n).
  T196te (t211 addition, extended t213; carries its OWN namespace) - the t196-t212 T-E chain:
    t196 Kearnes-Oman Lemma 2.1 for ARBITRARY lambda (t196_kearnes_2_1: Noetherian
    domain, I proper => |R| <= |R/I|^aleph0; "not a finite field" NOT needed) +
    corollaries (t196_theoremA_finite_residue, t196_huge_forces_huge_residue,
    t196_maximal_le); t199 chain bound (t199_chain_bound: connected Noetherian =>
    |k(Q)| <= |k(P)|^aleph0 for ALL prime pairs, via minimalPrimes-graph
    connectivity from idempotent-freeness + edge bounds); t204 (nilradical =
    sInf minimalPrimes; component-map kernel = nilradical); t206 block 1
    (|R/nil| <= |prod_q R/q|); t207 block 2 (|R/nil| <= c under finite maximal
    residues + connectedness); t208 block 3 (nil layer |R| <= |R/nil|^aleph0) +
    **t208_sliver_kill_full** (Form A: connected Noetherian + finite residue rings
    at ALL maximal ideals => |R| <= c); t209 Form B (**t209_formB**: finite
    components at ALL minimal primes => R FINITE, no connectedness) + GAP B bridge
    (**t209_gapB_finite**: finite R => surjection from the Noetherian domain
    MvPolynomial (Fin k) Int = the H2 conclusion shape); t212 ONE-residue
    strengthening (**t212_formA_one**: connected Noetherian + SOME finite
    maximal residue => |R| <= c; the naive ANY-ring one-residue version is
    FALSE via F x G) + huge-connected rigidity (t212_huge_no_finite_residue,
    t212_finite_proper_quotient_has_finite_max_residue, t212_huge_no_finite_quotient:
    no finite proper quotient at all) + t214 DIAGONAL-PULLBACK section
    (section T214DiagPullback: t213_diagPullback / t213_phi / t213_phi_mem /
    t213_range_combo / t213_preimage / t213_phi_preimage /
    t213_pullback_diag_quotient - the GAP A residual toolkit: R_I =
    {p in A x A : p.1 - p.2 in I} is a surjective image of the Noetherian
    domain MvPolynomial (Fin n) A; first resolved GAP A-shaped instance
    C[[t]] x_C C[[t]] <- C[[t]][X]; probe_t214.lean r5 RC=0; BUILDING
    BLOCK - no shell delta).

Proof skeleton: split #R vs continuum (by_cases); t213 splits GAP A on
SOME-finite-residue and DISCHARGES that sub-case in-shell:
  GAP A (Cardinal.continuum < Cardinal.mk R): by_cases on Exists M maximal
    with Finite (R ⧸ M). FINITE-WITNESS sub-case DISCHARGED: t212_formA_one
    forces mk R <= continuum from ONE finite residue, contradicting hH
    (hconn bridged from H2's multiplicative idempotent form - defeq with
    IsIdempotentElem). OPEN residual: NO finite maximal residue - every
    residue ring infinite (t212_huge_no_finite_residue makes the split
    exhaustive for huge connected R; t212_huge_no_finite_quotient: no finite
    proper quotient AT ALL, so the T-A kill mechanism is provably
    unavailable). Known kills banked: Theorem A +
    t175_separated_of_isLocal; T192.t192_sliver_anatomy 6-way structure; T-A
    (t189) finite-quotient-triviality. Open step: build D directly in the
    all-infinite-residue world (survey:
    unsloth-tmp/m285146_t188_landscape.md).
  GAP B (Cardinal.mk R <= Cardinal.continuum): by_cases on Finite R. FINITE
    sub-case DISCHARGED: t209_gapB_finite (D := MvPolynomial (Fin (Fintype.card R))
    Int surjects - instance binder resolved from the class-typed local by
    synthesis, probe-verified). OPEN residual: small (<= continuum) but INFINITE
    connected ring - literature-open (Q x Qbar-flavored; the MO-162030 F x G
    counterexample is disconnected).

Local compile: lake env lean at /c/fc/formal-conjectures (olean of
OMAReductions.R_mo_285146_R1 built there); records in
unsloth-tmp/compile_h2skeleton_t215_r*.log - target RC=0, errors 0, exactly two
bare `sorry`s (ONE `declaration uses sorry` warning: both sorries live in the
single OMA.solution declaration).
-/ """

SHELL = """
theorem OMA.solution : OMA.R_mo_285146_R1.H2 := by
  intro R _instC _instN hconn
  by_cases hH : Cardinal.continuum < Cardinal.mk R
  · -------------------------------------------------------------------------
    -- GAP A (huge case): Cardinal.continuum < Cardinal.mk R.
    -- t213: split on SOME finite maximal residue (t212 strengthening: ONE
    -- finite residue suffices under connectedness).
    by_cases hExFin : ∃ (M : Ideal R), M.IsMaximal ∧ Finite (R ⧸ M)
    · -------------------------------------------------------------------------
      -- FINITE-WITNESS sub-case: t212_formA_one (connected Noetherian + ONE
      -- finite maximal residue => mk R <= continuum) contradicts hH.
      -- DISCHARGED - no sorry in this branch.
      have hconn' : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he => hconn e he
      obtain ⟨M, hM, hMfin⟩ := hExFin
      exact absurd (T196te.t212_formA_one hconn' M hM hMfin) (not_le.mpr hH)
    · -------------------------------------------------------------------------
      -- GAP A residual: NO finite maximal residue - every R ⧸ M infinite
      -- (t212_huge_no_finite_residue: the split is EXHAUSTIVE for huge connected
      -- R; t212_huge_no_finite_quotient: no finite proper quotient AT ALL, so
      -- the T-A kill mechanism is provably unavailable here). Open: build D
      -- directly in the all-infinite-residue world (header GAP A). (sorry 1 of 2)
      sorry
  · -------------------------------------------------------------------------
    -- GAP B (small case): Cardinal.mk R <= Cardinal.continuum.
    -- t211: split on Finite R; the finite sub-case is the t209 GAP B payoff.
    by_cases hFin : Finite R
    · -------------------------------------------------------------------------
      -- FINITE sub-case: GAP B payoff (T196te.t209_gapB_finite): the Noetherian
      -- domain MvPolynomial (Fin (Fintype.card R)) Int surjects onto R - exactly
      -- the H2 conclusion shape (the [Finite R] instance binder resolves from
      -- hFin by class-typed-local synthesis; probe_t211_shell.lean-verified).
      -- DISCHARGED - no sorry in this branch.
      exact T196te.t209_gapB_finite
    · -------------------------------------------------------------------------
      -- GAP B residual: small (<= continuum) but INFINITE connected ring.
      -- Literature-open (Q x Qbar-flavored; the MO-162030 F x G counterexample
      -- is disconnected); see header GAP B. (sorry 2 of 2)
      sorry
"""

parts = [HEADER]
for ns, fname in BANKS:
    src = (BASE / fname).read_text(encoding="utf-8")
    lines = [l for l in src.splitlines() if not l.startswith("import ")]
    body = "\n".join(lines).strip("\n")
    banner = "\n\n" + "--" * 39 + "\n-- BANK " + ns + "  (source: " + fname + ", imports stripped)\n" + "--" * 39 + "\n\n"
    # t178 carries an unclosed `noncomputable section` (runs to EOF in its source);
    # close it explicitly before ending the wrapping namespace.
    closer = ""
    if fname == "mo285146_h2_t178_thmA.lean":
        closer = "\nend -- closes the bank's `noncomputable section`\n"
    parts.append(banner + "namespace " + ns + "\n\n" + body + "\n" + closer + "\nend " + ns + "\n")
# t211: the t196te bank - verbatim (its own `namespace T196te` + `universe u`),
# imports stripped only.
for fname, ns in OWN_NS_BANKS:
    src = (BASE / fname).read_text(encoding="utf-8")
    lines = [l for l in src.splitlines() if not l.startswith("import ")]
    body = "\n".join(lines).strip("\n")
    banner = "\n\n" + "--" * 39 + "\n-- BANK " + ns + "  (source: " + fname + ", imports stripped; bank carries its own namespace)\n" + "--" * 39 + "\n\n"
    parts.append(banner + body + "\n")
parts.append(SHELL)

out = BASE / "mo285146_h2_skeleton_t195.lean"
text = "\n".join(parts)
out.write_text(text, encoding="utf-8")
sol_lines = [l for l in text.splitlines() if l.startswith("theorem OMA.solution")]
sorries = [l for l in text.splitlines() if l.strip() == "sorry"]
print("wrote", out.name, "lines:", text.count(chr(10)) + 1)
print("declaration-count guard: lines starting with 'theorem OMA.solution' =", len(sol_lines))
print("bare sorry lines =", len(sorries))
print("t215 guard: t212 refs =", text.count("T196te.t212_formA_one"),
      "| t209 refs =", text.count("T196te.t209_gapB_finite"),
      "| T196te namespace =", text.count("namespace T196te"), text.count("end T196te"))
