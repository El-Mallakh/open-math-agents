#!/usr/bin/env python3
"""t211: assemble the mo-285146.R1.H2 proof skeleton from the SIX banks.
Banks: t175, t176, t178, t189, t192 (t191 skipped - subsumed by t192, no refs)
+ t196te (the t196-t209 T-E chain: Kearnes Lemma 2.1 -> chain bound -> blocks
1-3 + sliver-kill FULL Form A -> Form B + GAP B bridge; the bank carries its
OWN `namespace T196te` so it is inserted verbatim, imports stripped, NOT
re-wrapped). Each wrapped bank scoped in its own namespace.
Output: mo285146_h2_skeleton_t195.lean (staging artifact; KEEP until H2 route
resolves - then it becomes proofs/mo-285146.R1.H2.lean and the banks delete).
t211 delta over t195: the GAP A branch now splits on residue-finiteness at the
maximal ideals (all-finite sub-case DISCHARGED in-shell by
T196te.t208_sliver_kill_full; sorry only in the infinite-residue sub-case) and
the GAP B branch splits on Finite R (finite sub-case DISCHARGED by
T196te.t209_gapB_finite; sorry only in the small-infinite sub-case). Skeleton
stays at EXACTLY 2 sorries until the GAP A residual or GAP B closes.
Shell shapes derisked first by probe_t211_shell.lean (RC=0, 0 errors): global
`R ⧸ M` notation at top level, hconn bridge (IsIdempotentElem defeq),
absurd/not_le.mpr, class-typed-local instance synthesis for the [Finite R]
binder. Probe log: unsloth-tmp/compile_probe_t211_r2.log."""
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

STAGING SKELETON (t211 fold of the t195 file): compiles with EXACTLY TWO `sorry`s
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
  T196te (t211 addition; carries its OWN namespace) - the t196-t209 T-E chain:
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
    MvPolynomial (Fin k) Int = the H2 conclusion shape).

Proof skeleton: split #R vs continuum (by_cases); t211 splits each branch one
step further and DISCHARGES the finiteness sub-case in-shell:
  GAP A (Cardinal.continuum < Cardinal.mk R): by_cases on all-maximal-residues
    finite. ALL-FINITE sub-case DISCHARGED: t208_sliver_kill_full forces
    mk R <= continuum, contradicting hH (hconn bridged from H2's multiplicative
    idempotent form - defeq with IsIdempotentElem). OPEN residual: SOME INFINITE
    residue ring R ⧸ M at a maximal ideal M. Known kills banked: Theorem A +
    t175_separated_of_isLocal; T192.t192_sliver_anatomy 6-way structure; T-A
    (t189) finite-quotient-triviality. Open step: the infinite-residue route /
    a new strategy (survey: unsloth-tmp/m285146_t188_landscape.md).
  GAP B (Cardinal.mk R <= Cardinal.continuum): by_cases on Finite R. FINITE
    sub-case DISCHARGED: t209_gapB_finite (D := MvPolynomial (Fin (Fintype.card R))
    Int surjects - instance binder resolved from the class-typed local by
    synthesis, probe-verified). OPEN residual: small (<= continuum) but INFINITE
    connected ring - literature-open (Q x Qbar-flavored; the MO-162030 F x G
    counterexample is disconnected).

Local compile: lake env lean at /c/fc/formal-conjectures (olean of
OMAReductions.R_mo_285146_R1 built there); records in
unsloth-tmp/compile_h2skeleton_t211_r*.log - target RC=0, errors 0, exactly two
bare `sorry`s (ONE `declaration uses sorry` warning: both sorries live in the
single OMA.solution declaration).
-/ """

SHELL = """
theorem OMA.solution : OMA.R_mo_285146_R1.H2 := by
  intro R _instC _instN hconn
  by_cases hH : Cardinal.continuum < Cardinal.mk R
  · -------------------------------------------------------------------------
    -- GAP A (huge case): Cardinal.continuum < Cardinal.mk R.
    -- t211: split on residue-finiteness at the maximal ideals.
    by_cases hAllFin : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M)
    · -------------------------------------------------------------------------
      -- ALL residues finite: sliver-kill FULL FORM (T196te.t208_sliver_kill_full,
      -- Form A: connected Noetherian + finite residue rings at all maximal ideals
      -- => mk R <= continuum) contradicts hH. DISCHARGED - no sorry in this branch.
      have hconn' : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he => hconn e he
      exact absurd (T196te.t208_sliver_kill_full hconn' hAllFin) (not_le.mpr hH)
    · -------------------------------------------------------------------------
      -- GAP A residual: SOME INFINITE residue ring R ⧸ M at a maximal ideal M
      -- (t208_sliver_kill_full kills the all-finite sub-case outright). Open:
      -- the infinite-residue route / a new strategy (header GAP A). (sorry 1 of 2)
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
print("t211 guard: t208 refs =", text.count("T196te.t208_sliver_kill_full"),
      "| t209 refs =", text.count("T196te.t209_gapB_finite"),
      "| T196te namespace =", text.count("namespace T196te"), text.count("end T196te"))
