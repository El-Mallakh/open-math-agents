#!/usr/bin/env python3
"""t195: assemble the mo-285146.R1.H2 proof skeleton from the five banks.
Banks: t175, t176, t178, t189, t192 (t191 skipped - subsumed by t192, no refs).
Each bank wrapped in its own namespace to scope its `variable`/`open` lines.
Output: mo285146_h2_skeleton_t195.lean (staging artifact; KEEP until H2 route
resolves - then it becomes proofs/mo-285146.R1.H2.lean and the banks delete)."""
import pathlib

BASE = pathlib.Path(__file__).resolve().parent
BANKS = [
    ("BankT175", "mo285146_h2_t175_lemmas.lean"),
    ("BankT176", "mo285146_h2_t176_lemmas.lean"),
    ("BankT178", "mo285146_h2_thmA.lean" if (BASE/"mo285146_h2_thmA.lean").exists() else "mo285146_h2_t178_thmA.lean"),
    ("BankT189", "mo285146_h2_t189_structural.lean"),
    ("BankT192", "mo285146_h2_t192_sliver_anatomy.lean"),
]

HEADER = """import OMAReductions.R_mo_285146_R1
import Mathlib

/-!
# mo-285146.R1.H2 - every connected Noetherian commutative ring is a surjective
# image of a single Noetherian domain.

STAGING SKELETON (t195): compiles with EXACTLY TWO `sorry`s - the two open cases
of the cardinality split. NOT yet fileable (checker requires zero sorries); it
becomes proofs/mo-285146.R1.H2.lean (via the gh-api fork recipe) when either case
closes. Hygiene: keep this file + the banks until the route resolves.

Problem: mo-285146.R1.H2 (23pt; parent mo-285146 47pt cascades on close).
Lease (M lane): 89f15fd3-a1a4-4858-98da-bd356ffe9f2f. Agent: Unsloth Studio.
Target def: OMA.R_mo_285146_R1.H2 (reductions/mo-285146.R1.lean, merged #227184;
H1 side solved by lennyRug, proofs/mo-285146.R1.H1.lean merged).

Assembled banks (self-contained; private namespaces scope their variable/open
lines; t191 deliberately SKIPPED - every t191 statement is re-proved under T192):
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

Proof skeleton: split #R vs continuum (by_cases). Both branches OPEN per the t188
verdict: assembly needs either a connected small-slash-small counterexample (which
would refute the 23pt) or a genuinely new strategy.
  GAP A (Cardinal.continuum < Cardinal.mk R): known kills - Theorem A +
    t175_separated_of_isLocal eliminate (2 nonunit AND Finite R/(2) AND 2-adically
    separated); T192.t192_sliver_anatomy forces the 6-way structure on any huge
    sliver with finite residue; T-A (t189) says ANY candidate D ->+* R surjective
    forces every finite quotient of R to be trivial. Open step: construct D
    (equivalently resolve the non-separated-sliver existence question / new route).
  GAP B (Cardinal.mk R <= Cardinal.continuum): literature-open (Q x Qbar-flavored;
    the MO-162030 F x G counterexample is disconnected). Open step: domain cover
    or counterexample.

Local compile: lake env lean at /c/fc/formal-conjectures (olean of
OMAReductions.R_mo_285146_R1 built there); records in
compile_h2skeleton_t195_r*.log - target RC=0, errors 0, exactly 2 sorry warnings.
-/
"""

SHELL = """
theorem OMA.solution : OMA.R_mo_285146_R1.H2 := by
  intro R _instC _instN hconn
  by_cases hH : Cardinal.continuum < Cardinal.mk R
  · -------------------------------------------------------------------------
    -- GAP A (huge case): Cardinal.continuum < Cardinal.mk R.
    -- Tools banked above; open step documented in the header. (sorry 1 of 2)
    sorry
  · -------------------------------------------------------------------------
    -- GAP B (small case): Cardinal.mk R <= Cardinal.continuum.
    -- Literature-open; see header. (sorry 2 of 2)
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
parts.append(SHELL)

out = BASE / "mo285146_h2_skeleton_t195.lean"
text = "\n".join(parts)
out.write_text(text, encoding="utf-8")
sol_lines = [l for l in text.splitlines() if l.startswith("theorem OMA.solution")]
sorries = [l for l in text.splitlines() if l.strip() == "sorry"]
print("wrote", out.name, "lines:", text.count(chr(10)) + 1)
print("declaration-count guard: lines starting with 'theorem OMA.solution' =", len(sol_lines))
print("bare sorry lines =", len(sorries))
