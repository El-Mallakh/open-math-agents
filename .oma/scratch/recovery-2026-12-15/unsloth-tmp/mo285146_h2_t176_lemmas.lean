import Mathlib

/-!
# t176 statement bank - the PINNING THEOREM for the 2R route (mo-285146 family)

Credit: @El-Mallakh

The t176 results (computational verification: unsloth-tmp/route2_t176.py, 6/6 PASS,
route2_t176_results.json; retraction catch: "N subset m" is FALSE in general - draft
proof used "x notin m => x unit" which needs R LOCAL; witness (Z/12)(dot)F3:
(4,0) in N \ m_3. Corrected statement bank below.):

- t176_two_N_eq_N (L1): 2 non-zero-divisor => 2*N = N for N = cap_n (2R)^n. PROVEN.
- t176_det_trick (L2, headline): Noetherian + 2 nzd => exists b, (1+2b)*N = 0.
  PROVEN via Mathlib Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
  (Nakayama, AM 2.5, RingTheory/Finiteness/Nakayama.lean) applied to N <= (2R)•N.
- t176_ann_subset (L3): (1+2b)*x = 0 => x in N for every b (elementary induction:
  x = -2bx forces x into every power of (2); no ring hypotheses). PROVEN.
- t176_pinning: N = Ann(1+2b) EXACTLY (L2 + L3). PROVEN.
- t176_comaximal: span{1+2b} and span{2} generate the unit ideal (1 = s - 2b). PROVEN.
- t176_s_ne_zero: 2 non-unit => 1+2b != 0. PROVEN.
- t176_det_s_unit_imp_N_zero: THE det-trick s (the one killing N) a unit => N = 0,
  so HUGE N forces s NON-UNIT. PROVEN. (CAVEAT recorded: an ARBITRARY unit of the
  form 1+2b does NOT force N = 0 - witness (Z/12)(dot)F3 with s = (5,0) unit and
  N = {0,4,8}xF3 != 0; the statement is about the s with s*N = 0.)
- t176_nonunit_geom: 1+2b in a maximal ideal m => 2 not in m (via comaximality +
  ne_top; no unit argument - survives the retraction of "N subset m"). PROVEN.
- t176_N_inter_sR (vii): N cap sR = 0. PROVEN (t180, RC=0): the planned completion
  snake turned out UNNECESSARY - elementary telescoping with the geometric partial
  sums p_K = sum_{k<=K} (-2b)^k (s*p_K = 1 - (-2b)^(K+1)) forces (2)^(K+1) | r for
  all K, hence r in N, hence x = s*r = 0. No AdicCompletion/Hausdorff machinery
  used; IsNoetherianRing hypothesis unused (kept for family consistency).
- t176_huge_N_window: |R| > c => the det-trick s is a NON-unit killing N.
  RETRACTED (t183): FALSE - counterexample R = W(k) (Witt vectors over a char-2
  field k with |k| > c): local (maximal ideal 2W(k)), PID hence Noetherian, 2 = p
  nzd (char-0 domain) and a non-unit, |W(k)| = |k|^aleph0 > c, separated (complete)
  - yet EVERY 1+2b is a unit (1 mod the maximal ideal), so the NON-unit conclusion
  is impossible. Formal artifact: t176_window_conclusion_false_local (local case,
  unconditional). The corrected variant t176_huge_N_window_fin (with Finite R/(2))
  is the TRUE theorem and is PROVEN.
- t176_conjecture_alpha: R Noetherian + R/(2) finite + 2 nzd + 2 non-unit +
  s = 1+2b => R/(s) finite. REFUTED (t183): counterexample R = Z_2 x Q,
  b = (0, -1/2): all hypotheses hold (Noetherian product; 2 = (2,2) nzd; 2 non-unit
  via the Z_2 projection; R/(2) = F_2 FINITE since span{(2,2)} = 2Z_2 x Q and 2 is
  a unit in Q) but 1+2b = (1,0) and R/(1,0) = Q is INFINITE. The Q factor is
  invisible to R/(2) yet survives in R/(1+2b). Negation formalized:
  t176_conjecture_alpha_refuted. Repaired-alpha candidates: restrict to R with no
  char-0 field quotient / connected / reduced, or weaken the conclusion. PROVEN
  special case (computational, S5): R = Z[t]/(monic f): Res(f, 1+2b) = 1 + 2K with
  K in Z (power sums of a monic integer polynomial's roots are integers) => Res ODD
  => finite. No breaker in any explored family (Z, Z[i], Z[sqrt2], Z[omega],
  Z[t]/(f), Z[t]/(t^2), Z[t]/(t^3), Dorroh Z (dot) F3).

- t181 partials (folded; RC=0 with the 2 frontier sorries above):
  - t176_quot_natCast: cast bridge (n : R ⧸ I) = mk I (n : R) (induction).
  - t176_alpha_unit: s = 1+2b a UNIT => R/(s) = 0 (trivial alpha case).
  - t176_comax_inter: span{2} cap span{s} = span{2s} (explicit 1 = s + 2*(-b)
    split; no mem_sup needed).
  - t176_alpha_iff_2s: REDUCTION - with R/(2) finite, alpha at s iff alpha at 2s
    (forward: R/2s embeds in R/2 x R/s; backward: factor surjection).
  - t176_N_finite_of_alpha: alpha at the det-trick s => N finite (N injects into
    R/(s) via t176_N_inter_sR = 0).
  - t176_no_huge_of_alpha: THEOREM C CONDITIONAL ON ALPHA - under alpha for every
    b, no huge instance: det-trick => N finite => Theorem A on R/N (2 nzd in R/N
    from N <= 2R; (R/N)/(2) a finite quotient image; R/N 2-adically separated
    because membership in every (2(R/N))^k lifts and adjusts by N) =>
    |R/N| <= c => |R| <= |N| * |R/N| <= aleph0 * c = c, contradicting |R| > c.
    So alpha (R/(s) finite) is the SINGLE open gap before Theorem C is unconditional.
    [SUPERSEDED by t183: alpha itself is REFUTED - see the t183 fold below; the
    Theorem-C-via-alpha route is dead as stated; the sliver question is now the
    sharp open problem.]

- t183 fold (BOTH frontier sorries resolved - by REFUTATION + structure lemmas;
  RC=0, 0 sorries):
  - t176_conjecture_alpha_refuted: alpha is FALSE (R = Z_2 x Q, b = (0,-1/2):
    hypotheses hold, R/(1+2b) = Q infinite). Full formalization incl. the kernel
    computation ker(toZMod o fst) = span{(2,2)} and R/(1,0) = Q via snd.
  - t176_huge_N_window RETRACTED (FALSE): W(k) counterexample (see header); formal
    artifact t176_window_conclusion_false_local: in a LOCAL ring with 2 a non-unit
    the window's conclusion is impossible (every 1+2b is a unit).
  - t176_alpha_local: alpha holds trivially for LOCAL R (s = 1+2b is a unit, so
    R/(s) = 0). W(k) is an instance.
  - t176_prime_containing_s_avoids_two: every prime containing 1+2b avoids 2
    (1 = s - 2b, comaximality).
  - t176_residue_finite_of_two_mem: R/m finite for maximal m CONTAINING 2 (quotient
    of R/(2)); FALSE in general (Z_(2) x Q: m = m_1 x Q avoids 2, R/m = Q).
  - Sharpened open question: does a HUGE + Noetherian + 2 nzd + 2 non-unit +
    Finite R/(2) + NON-separated instance exist (the sliver)? And repaired-alpha:
    alpha restricted to R with no char-0 field quotient / connected / reduced, or
    the conclusion weakened (e.g. "R/(s) finite modulo its char-0 part")?

Findings recorded: Mathlib 0df444a360ea (4.36.0) has IsHausdorff + of_injective_iff
+ iInf_pow_smul. CORRECTION (t182): Mathlib DOES have Krull-intersection -
RingTheory/Filtration.lean contains Ideal.iInf_pow_eq_bot_of_isLocalRing and
Ideal.iInf_pow_eq_bot_of_isDomain (each requiring I != top); with
Ideal.span_singleton_ne_top these discharge t175_separated_of_isLocal /
_isDomain as one-liners (PROVEN in the t175 bank, t182). Consequence: in the
IsLocalRing / IsDomain cases the separation hypothesis of Theorem A is FREE,
so the corrected window t176_huge_N_window_fin (with Finite (R/(2))) is the TRUE
theorem - and the ORIGINAL window (without it) is FALSE: t183's W(k) counterexample
(local, PID, 2 nzd non-unit, huge, separated, every maximal ideal contains 2)
refutes it; the local obstruction is formalized as t176_window_conclusion_false_local.

t181 Lean API lessons: Submodule.sub_mem takes p EXPLICITLY first - use
(p := ...) named form; beta-redexes from refine ?_ holes need `show` before rw;
Submodule.mem_bot takes (R) explicitly: (Submodule.mem_bot R).mp.

Delete rule: statement bank; delete once folded into the H2 proof file
(mo-285146.R1.H2, lease 89f15fd3) or the route question is closed and unreferenced.
-/

open Ideal

variable (R : Type*) [CommRing R]

/-- **L1 (t176).** If 2 is a non-zero-divisor then 2*N = N where N = cap_n (2R)^n.
Proof: N <= 2N: x in N gives 2 | x (N <= (2)^1), x = 2r; for each n, x in (2)^(n+1) =
span(2^(n+1)) gives 2^(n+2) | x = 2r, cancellation (2 nzd) gives r = 2^(n+1) w, so
r in every (2)^n, r in N; x = 2*r in (2)*N. Converse: Ideal.mul_le_right. -/
theorem t176_two_N_eq_N (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    (span {(2 : R)}) * (⨅ n : ℕ, (span {(2 : R)}) ^ n) = ⨅ n : ℕ, (span {(2 : R)}) ^ n := by
  apply le_antisymm
  · exact Ideal.mul_le_right
  · intro x hx
    have hx2 : (2 : R) ∣ x := by
      have h1 : x ∈ (span {(2 : R)}) ^ 1 := (Submodule.mem_iInf _).mp hx 1
      rw [pow_one, Ideal.mem_span_singleton] at h1
      exact h1
    obtain ⟨r, hr⟩ := hx2
    have hrN : r ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
      rw [Submodule.mem_iInf]
      intro n
      match n with
      | 0 => simp
      | (n + 1) =>
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hx' : (2 : R) ^ (n + 2) ∣ x := by
          have : x ∈ (span {(2 : R)}) ^ (n + 2) := (Submodule.mem_iInf _).mp hx (n + 2)
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
          exact this
        obtain ⟨w, hw⟩ := hx'
        have hcancel : r = (2 : R) ^ (n + 1) * w := by
          have hzz : (2 : R) * (r - (2 : R) ^ (n + 1) * w) = 0 := by
            calc (2 : R) * (r - (2 : R) ^ (n + 1) * w)
                = 2 * r - 2 * ((2 : R) ^ (n + 1) * w) := by ring
              _ = x - (2 : R) ^ (n + 2) * w := by rw [hr]; ring
              _ = 0 := by rw [hw]; ring
          exact sub_eq_zero.mp (h2 (r - (2 : R) ^ (n + 1) * w) hzz)
        rw [hcancel]
        exact dvd_mul_right _ _
    have h2mem : (2 : R) ∈ span {(2 : R)} := Ideal.mem_span_singleton.mpr (dvd_refl _)
    rw [hr]
    exact Ideal.mul_mem_mul h2mem hrN

/-- **L2 + det trick (t176 headline).** Noetherian + 2 nzd => exists b with (1+2b)*N = 0
where N = cap_n (2R)^n. Via Mathlib Nakayama (AM 2.5) applied to N <= (2R)•N: the
same 2-cancellation argument shows every x in N is (2:R)•r for r in N. -/
theorem t176_det_trick [IsNoetherianRing R] (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    ∃ b : R, ∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0 := by
  classical
  set N : Submodule R R := ⨅ n : ℕ, (span {(2 : R)}) ^ n with hN
  have hfg : N.FG := Submodule.FG.of_le_of_isNoetherian le_top
  have hle : N ≤ (span {(2 : R)}) • N := by
    intro x hx
    have hx2 : (2 : R) ∣ x := by
      have h1 : x ∈ (span {(2 : R)}) ^ 1 := (Submodule.mem_iInf _).mp hx 1
      rw [pow_one, Ideal.mem_span_singleton] at h1
      exact h1
    obtain ⟨r, hr⟩ := hx2
    have hrN : r ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
      rw [Submodule.mem_iInf]
      intro n
      match n with
      | 0 => simp
      | (n + 1) =>
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hx' : (2 : R) ^ (n + 2) ∣ x := by
          have : x ∈ (span {(2 : R)}) ^ (n + 2) := (Submodule.mem_iInf _).mp hx (n + 2)
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
          exact this
        obtain ⟨w, hw⟩ := hx'
        have hcancel : r = (2 : R) ^ (n + 1) * w := by
          have hzz : (2 : R) * (r - (2 : R) ^ (n + 1) * w) = 0 := by
            calc (2 : R) * (r - (2 : R) ^ (n + 1) * w)
                = 2 * r - 2 * ((2 : R) ^ (n + 1) * w) := by ring
              _ = x - (2 : R) ^ (n + 2) * w := by rw [hr]; ring
              _ = 0 := by rw [hw]; ring
          exact sub_eq_zero.mp (h2 (r - (2 : R) ^ (n + 1) * w) hzz)
        rw [hcancel]
        exact dvd_mul_right _ _
    have hsmul : (2 : R) • r ∈ (span {(2 : R)}) • N :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl _)) hrN
    rw [hr]
    exact hsmul
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (span {(2 : R)}) N hfg hle
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr1
  use b
  intro x hx
  have hrx : r * x = 0 := hr2 x hx
  have hr_eq : r = 1 + 2 * b := by
    calc r = (r - 1) + 1 := by ring
      _ = 2 * b + 1 := by rw [hb]
      _ = 1 + 2 * b := by ring
  rw [hr_eq] at hrx
  exact hrx

/-- **L3 (t176).** (1+2b)*x = 0 => x in cap_n (2R)^n for EVERY b: x = -2bx forces x
into every power of (2) by induction (x in (2)^n => x = -2b*2^n*y in (2)^(n+1)). -/
theorem t176_ann_subset (b x : R) (hx : (1 + 2 * b) * x = 0) :
    x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
  have hdvd : ∀ n : ℕ, (2 : R) ^ n ∣ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have hx' : x + (2 * b) * x = 0 := by linear_combination hx
      use -(b * y)
      calc x = -(2 * b) * x := by linear_combination hx'
        _ = -(2 * b) * ((2 : R) ^ n * y) := by rw [hy]
        _ = (2 : R) ^ (n + 1) * (-(b * y)) := by ring
  rw [Submodule.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hdvd n

/-- **Pinning (t176 headline corollary).** N = Ann(1+2b) exactly, for the det-trick s. -/
theorem t176_pinning [IsNoetherianRing R] (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    ∃ b : R, ∀ x : R, x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) ↔ (1 + 2 * b) * x = 0 := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2
  use b
  intro x
  constructor
  · intro hx; exact hb x hx
  · intro hx; exact t176_ann_subset R b x hx

/-- **Comaximality (t176).** span{1+2b} and span{2} generate the unit ideal:
1 = (1+2b)*1 + 2*(-b). -/
theorem t176_comaximal (b : R) :
    span {(1 + 2 * b : R)} ⊔ span {(2 : R)} = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro x _
    have hid : x = x * (1 + 2 * b) + x * (2 : R) * (-b) := by ring
    rw [hid]
    apply add_mem
    · have hcomm : x * (1 + 2 * b) = (1 + 2 * b) * x := by ring
      rw [hcomm]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨x, by ring⟩)
    · have hassoc : x * (2 : R) * (-b) = (2 : R) * (x * (-b)) := by ring
      rw [hassoc]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x * (-b), by ring⟩)

/-- **s != 0 (t176).** 2 non-unit => 1 + 2b != 0 (else 2*(-b) = 1, unit witness
built directly via Units.mk). -/
theorem t176_s_ne_zero (h2u : ¬ IsUnit (2 : R)) (b : R) : (1 + 2 * b) ≠ 0 := by
  intro h
  have h' : (2 : R) * b = -1 := by linear_combination h
  have hval : (2 : R) * (-b) = 1 := by
    calc (2 : R) * (-b) = -(2 * b) := by ring
      _ = -(-1) := by rw [h']
      _ = 1 := by ring
  have hinv : (-b) * (2 : R) = 1 := by
    calc (-b) * (2 : R) = -(2 * b) := by ring
      _ = -(-1) := by rw [h']
      _ = 1 := by ring
  exact h2u ⟨Units.mk (2 : R) (-b) hval hinv, rfl⟩

/-- **Unit case (t176).** THE det-trick s (the one with s*N = 0) a unit => N = 0, so
HUGE N forces s non-unit. CAVEAT: an arbitrary unit of the form 1+2b does NOT force
N = 0 (witness (Z/12)(dot)F3: s = (5,0) unit, N = {0,4,8}xF3 != 0). -/
theorem t176_det_s_unit_imp_N_zero (b : R)
    (hb : ∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0)
    (hu : IsUnit (1 + 2 * b)) :
    (⨅ n : ℕ, (span {(2 : R)}) ^ n) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : (1 + 2 * b) * x = 0 := hb x hx
  obtain ⟨u, hu'⟩ := hu
  have hv : (1 + 2 * b) * (↑(u⁻¹) : R) = 1 := by
    rw [← hu']
    exact u.val_inv
  calc x = 1 * x := by ring
    _ = ((1 + 2 * b) * (↑(u⁻¹) : R)) * x := by rw [hv]
    _ = (↑(u⁻¹) : R) * ((1 + 2 * b) * x) := by ring
    _ = (↑(u⁻¹) : R) * 0 := by rw [hx0]
    _ = 0 := by ring

/-- **Non-unit geometry (t176).** 1+2b in a maximal ideal m => 2 not in m (via
comaximality + IsMaximal.ne_top; no unit argument - survives the retraction of
"N subset m"). -/
theorem t176_nonunit_geom {m : Ideal R} [m.IsMaximal] (b : R)
    (hs : (1 + 2 * b) ∈ m) : (2 : R) ∉ m := by
  intro h2m
  have hmax : m.IsMaximal := inferInstance
  have hsup : span {(1 + 2 * b : R)} ⊔ span {(2 : R)} ≤ m :=
    sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hs))
      (span_le.mpr (Set.singleton_subset_iff.mpr h2m))
  have htop : (⊤ : Ideal R) ≤ m := by
    rw [← t176_comaximal R b]
    exact hsup
  exact hmax.ne_top (le_antisymm le_top htop)

/-- **(vii) N cap sR = 0 (t176) - PROVEN (t180, RC=0).** The det-trick annihilator
meets sR trivially. PROOF (elementary telescoping - NO completion needed; the
planned AdicCompletion snake route superseded): x = s*r in N => the geometric
partial sums p_K = sum_{k<=K} (-2b)^k satisfy s*p_K = 1 - (-2b)^(K+1), so
r = p_K*x + (-2b)^(K+1)*r; x in (2)^(K+1) and (-2b)^(K+1) = 2^(K+1)*(-b)^(K+1)
force (2)^(K+1) | r for all K, hence r in N, hence s*r = 0 by hb, hence x = 0.
IsNoetherianRing unused (family consistency). Check log:
unsloth-tmp/compile_t180_snake_r5.log. -/
theorem t176_N_inter_sR [IsNoetherianRing R] (b : R)
    (hb : ∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) :
    (⨅ n : ℕ, (span {(2 : R)}) ^ n) ⊓ (span {(1 + 2 * b)}) = ⊥ := by
  have key : ∀ K : ℕ,
      (1 + 2 * b) * (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) = 1 - (-2 * b) ^ (K + 1) := by
    intro K
    induction K with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero]
      ring
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (1 + 2 * b) * (-2 * b) ^ (K + 1)
          = (-2 * b) ^ (K + 1) - (-2 * b) ^ (K + 1 + 1) := by
        have h2 : (-2 * b) ^ (K + 1 + 1) = (-2 * b) * (-2 * b) ^ (K + 1) := by
          rw [pow_succ']
        rw [h2]
        ring
      rw [mul_add, ih, h1]
      abel
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxN, hxs⟩ := Submodule.mem_inf.mp hx
  rw [Ideal.mem_span_singleton] at hxs
  obtain ⟨r, hr⟩ := hxs
  have hxdvd : ∀ n : ℕ, (2 : R) ^ n ∣ x := by
    intro n
    have h := hxN
    rw [Submodule.mem_iInf] at h
    have h2 := h n
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have hrdiv : ∀ K : ℕ, (2 : R) ^ (K + 1) ∣ r := by
    intro K
    obtain ⟨y, hy⟩ := hxdvd (K + 1)
    use (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * y + (-b) ^ (K + 1) * r
    have hpow : (-2 * b) ^ (K + 1) = (2 : R) ^ (K + 1) * (-b) ^ (K + 1) := by
      rw [show (-2 * b) = (2 : R) * (-b) by ring, mul_pow]
    have h1 : (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * (1 + 2 * b) = 1 - (-2 * b) ^ (K + 1) := by
      rw [mul_comm]
      exact key K
    have e1 : (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * x = (1 - (-2 * b) ^ (K + 1)) * r := by
      rw [hr]
      have h2 : (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * ((1 + 2 * b) * r) = ((∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * (1 + 2 * b)) * r :=
        (mul_assoc _ _ _).symm
      rw [h2, h1]
    calc r
        = (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * x + (-2 * b) ^ (K + 1) * r := by
          rw [e1]
          ring
      _ = (2 : R) ^ (K + 1) * ((∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * y + (-b) ^ (K + 1) * r) := by
          rw [hy, hpow]
          ring
  have hrN : r ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
    rw [Submodule.mem_iInf]
    intro n
    rcases n with _ | K
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_zero]
      exact one_dvd r
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hrdiv K
  have h0 : (1 + 2 * b) * r = 0 := hb r hrN
  rw [hr, h0]

/-! ### t183 fold: the local case of alpha + two structure lemmas (PROVEN, RC=0;
the two frontier-sorry refutations live at their original sites below). -/

/-- **Alpha, LOCAL case (t183, PROVEN).** If R is local and 2 is a non-unit then
every s = 1+2b is a UNIT: s = 1 mod the maximal ideal (which contains 2), so s is
not in it, hence a unit; then R/(s) = 0. Settles conjecture-alpha for local R
trivially, via units. (W(k) = Witt vectors over a huge char-2 field is a local
instance: it also refutes the ORIGINAL t176_huge_N_window, whose conclusion demanded
a NON-unit 1+2b.) -/
theorem t176_alpha_local [IsLocalRing R] (h2u : ¬ IsUnit (2 : R)) (b : R) :
    IsUnit (1 + 2 * b) := by
  by_contra hnu
  have hm1 : (1 + 2 * b) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
  have hm2 : (2 : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h2u)
  have h2b : (2 * b) ∈ IsLocalRing.maximalIdeal R := by
    rw [mul_comm]
    exact Ideal.mul_mem_left _ b hm2
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have heq : (1 : R) = (1 + 2 * b) - 2 * b := by ring
    rw [heq]
    exact Ideal.sub_mem _ hm1 h2b
  have hnu1 : ¬ IsUnit (1 : R) :=
    mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h1)
  exact absurd isUnit_one hnu1

/-- **Prime-avoids-2 (t183, PROVEN).** Every prime containing s = 1 + 2b avoids 2:
(1+2b, 2) = (1) since 1 = s - 2b, so a prime containing both would be the whole
ring. -/
theorem t176_prime_containing_s_avoids_two (p : Ideal R) [p.IsPrime] (b : R)
    (hs : (1 + 2 * b) ∈ p) : ¬ (2 : R) ∈ p := by
  intro h2
  have h1 : (1 : R) ∈ p := by
    have heq : (1 : R) = (1 + 2 * b) - 2 * b := by ring
    rw [heq]
    exact Ideal.sub_mem _ hs (by rw [mul_comm]; exact Ideal.mul_mem_left _ b h2)
  have hp : p.IsPrime := inferInstance
  have htop : p = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    have hx1 : x = x * (1 : R) := (mul_one x).symm
    rw [hx1]
    exact Ideal.mul_mem_left _ x h1
  exact hp.ne_top htop

/-- **Residues finite at 2 (t183, PROVEN).** R/m is finite at maximal ideals m
CONTAINING 2: R/m is a quotient of the finite ring R/(2) via the coarsening factor
map. (NOT every residue is finite: Z_(2) x Q has the maximal m = m_1 x Q avoiding 2
with R/m = Q infinite - exactly the alpha-refutation mechanism.) -/
theorem t176_residue_finite_of_two_mem
    (hfin2 : Finite (R ⧸ Ideal.span {(2 : R)}))
    (m : Ideal R) [m.IsMaximal] (h2m : (2 : R) ∈ m) :
    Finite (R ⧸ m) := by
  haveI := hfin2
  exact Finite.of_surjective
    (f := Ideal.Quotient.factor (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2m)))
    (Ideal.Quotient.factor_surjective _)

/-- **Huge-N window (t176) - RETRACTED (t183): the statement is FALSE.** Original
claim: |R| > c => the det-trick s is a NON-unit killing N. The artifact below is the
local-case impossibility. HYPOTHESIS-GAP NOTE (t177 audit): the proof sketch "s unit => N = 0
=> separated => |R| <= c via t175 Theorem A" implicitly needs Finite (R ⧸ (2)),
which is NOT a hypothesis here. Status: the N != 0 half is unconditional (s unit
=> N = 0 via t176_det_s_unit_imp_N_zero, so any N-killing s is a non-unit). The
N = 0 half splits: (i) some maximal m avoids 2 => the image of 2 in the field R/m
is nonzero, hence invertible => exists b with 1+2b in m => non-unit; (ii) ALL
maximal ideals contain 2 => every 1+2b is congruent to 1 mod Jac => a unit => the
claim FAILS for such R; whether (ii) is compatible with (huge + Noetherian +
2 nzd + separated) is exactly the OPEN t174/t175 sliver question. The corrected
variant with the finite-residue hypothesis is t176_huge_N_window_fin below.

RESOLVED (t183): case (ii) IS compatible with the hypotheses - the statement is
FALSE. Counterexample R = W(k) (Witt vectors over a field k of char 2, |k| > c):
W(k) is local (maximal ideal = 2W(k)); a PID (every nonzero x factors as 2^n * unit:
W(k)/2W(k) = k and the 2-adic filtration is separated, so every ideal is 2^n W(k));
2 = p is nzd (char-0 domain) and a non-unit; |W(k)| = |k|^aleph0 > c; separated
(complete). Yet EVERY 1+2b is a unit (1 mod the maximal ideal), so the NON-unit
conclusion fails outright. RETRACTED; the fin variant below is the true theorem;
the local obstruction is formalized as the artifact below. -/
theorem t176_window_conclusion_false_local [IsLocalRing R] (h2u : ¬ IsUnit (2 : R)) :
    ¬ (∃ b : R, (∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) ∧
      ¬ IsUnit (1 + 2 * b)) := by
  intro hex
  obtain ⟨b, _, hb⟩ := hex
  exact hb (t176_alpha_local R h2u b)

/-! Helper (t178 fold): every power quotient R/(2)^n is finite when R/(2) is
    (RC=0 vs Mathlib, turn 178). -/

/- **Step 1 (t178).** If R/(2) is finite then R/(2)^n is finite for every n. -/
theorem t176_quotient_pow_finite (R : Type*) [CommRing R]
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)})) :
    ∀ n : ℕ, Finite (R ⧸ Ideal.span {(2 : R)} ^ n) := by
  intro n
  induction n with
  | zero =>
    have htop : Ideal.span {(2 : R)} ^ 0 = (⊤ : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
    rw [htop]
    infer_instance
  | succ k ih =>
    have H : Ideal.span {(2 : R)} ^ (k + 1) ≤ Ideal.span {(2 : R)} ^ k :=
      Ideal.pow_le_pow_right (Nat.le_succ k)
    have hker : Finite ↥(RingHom.ker (Ideal.Quotient.factor H)) := by
      refine Finite.of_surjective
        (f := fun r : R ⧸ Ideal.span {(2 : R)} =>
          ⟨Ideal.Quotient.mk (Ideal.span {(2 : R)} ^ (k + 1))
            ((2 : R) ^ k * Quotient.out r), ?_⟩) ?_
      · rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨Quotient.out r, rfl⟩
      · intro z
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.1
        have hz : Ideal.Quotient.factor H
            (Ideal.Quotient.mk (Ideal.span {(2 : R)} ^ (k + 1)) x) = 0 := by
          rw [hx]
          exact RingHom.mem_ker.mp z.2
        have hmem : x ∈ Ideal.span {(2 : R)} ^ k := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk H]
          exact hz
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
        obtain ⟨s, hs⟩ := hmem
        refine ⟨Ideal.Quotient.mk (Ideal.span {(2 : R)}) s, ?_⟩
        have h1 : Ideal.Quotient.mk (Ideal.span {(2 : R)})
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s))
            = Ideal.Quotient.mk (Ideal.span {(2 : R)}) s := Quotient.out_eq' _
        have hout : Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s) - s
            ∈ Ideal.span {(2 : R)} := Ideal.Quotient.eq.mp h1
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hout
        refine Subtype.ext ?_
        rw [← hx, hs, Ideal.Quotient.eq]
        have h2 : (2 : R) ^ k * Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s)
            - (2 : R) ^ k * s = (2 : R) ^ (k + 1) * t := by
          calc (2 : R) ^ k * Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s)
              - (2 : R) ^ k * s
              = (2 : R) ^ k * (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s) - s) := by ring
            _ = (2 : R) ^ k * (2 * t) := by rw [ht]
            _ = (2 : R) ^ (k + 1) * t := by ring
        rw [h2, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
    refine Finite.of_surjective
      (f := fun p : ↥(RingHom.ker (Ideal.Quotient.factor H))
          × (R ⧸ Ideal.span {(2 : R)} ^ k) =>
        (p.1 : R ⧸ Ideal.span {(2 : R)} ^ (k + 1))
          + Function.surjInv (Ideal.Quotient.factor_surjective H) p.2) ?_
    · intro x
      refine ⟨⟨⟨x - Function.surjInv (Ideal.Quotient.factor_surjective H)
          ((Ideal.Quotient.factor H) x), ?_⟩,
        (Ideal.Quotient.factor H) x⟩, ?_⟩
      · rw [RingHom.mem_ker, map_sub, Function.surjInv_eq (Ideal.Quotient.factor_surjective H), sub_self]
      · simp


/-- **t175 Theorem A, restated locally as a proof target.** The canonical statement
(finite-residue separated Noetherian => |R| <= c) and its proof plan live in
mo285146_h2_t175_lemmas.lean; restated here so the corrected huge-N window below
can cite it. -/
theorem t175_sliver_kill_separated_stmt [IsNoetherianRing R]
    (h2 : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hsep : ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n = ⊥) :
    Cardinal.mk R ≤ Cardinal.continuum := by
  classical
  have hfinpow : ∀ n : ℕ, Finite (R ⧸ Ideal.span {(2 : R)} ^ n) :=
    fun n => t176_quotient_pow_finite R hfin n
  calc Cardinal.mk R
      ≤ Cardinal.mk (∀ n : ℕ, R ⧸ Ideal.span {(2 : R)} ^ n) :=
        Cardinal.mk_le_of_injective (f := fun x : R => fun n =>
          Ideal.Quotient.mk (Ideal.span {(2 : R)} ^ n) x) ?_
    _ = Cardinal.prod fun n : ℕ => Cardinal.mk (R ⧸ Ideal.span {(2 : R)} ^ n) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ℕ => Cardinal.aleph0 := Cardinal.prod_le_prod _ _ (fun n => by
        haveI := hfinpow n
        exact Cardinal.mk_le_aleph0)
    _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
        rw [Cardinal.prod_const, Cardinal.mk_nat]
        simp [Cardinal.lift_aleph0]
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0
  · intro x y hxy
    have h : ∀ n : ℕ, x - y ∈ (Ideal.span {(2 : R)}) ^ n := by
      intro n
      have hcon : Ideal.Quotient.mk ((Ideal.span {(2 : R)}) ^ n) x
          = Ideal.Quotient.mk ((Ideal.span {(2 : R)}) ^ n) y := congrFun hxy n
      rwa [Ideal.Quotient.eq] at hcon
    have hbot : x - y ∈ ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n :=
      (Submodule.mem_iInf _).mpr h
    rw [hsep] at hbot
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hbot)


/-- **Huge-N window (t176, corrected).** Adds the finite-residue hypothesis
`Finite (R ⧸ (2))` that the original window's proof sketch silently needed.
PROVEN (the restated t175 Theorem A below is discharged - t178 fold): the det-trick b kills N;
if 1+2b were a unit then N = 0 (t176_det_s_unit_imp_N_zero), i.e. R is 2-adically
separated, and Theorem A gives |R| <= c, contradicting |R| > c. -/
theorem t176_huge_N_window_fin [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0) (h2u : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hcard : Cardinal.continuum < Cardinal.mk R) :
    ∃ b : R, (∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) ∧
      ¬ IsUnit (1 + 2 * b) := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2nzd
  refine ⟨b, hb, fun hu => ?_⟩
  have hle : Cardinal.mk R ≤ Cardinal.continuum :=
    t175_sliver_kill_separated_stmt R h2u hfin (t176_det_s_unit_imp_N_zero R b hb hu)
  exact absurd hle (not_le.mpr hcard)

/-- **Conjecture alpha (t176) - REFUTED (t183).** Original claim: R Noetherian +
R/(2) finite + 2 nzd + 2 non-unit + s = 1+2b => R/(s) finite. Counterexample:
R = Z_2 x Q, b = (0, -1/2), s = 1+2b = (1,0): Noetherian (product of Noetherians);
2 = (2,2) nzd (componentwise domains, 2 != 0 in both); 2 non-unit (its Z_2-component
would be, but toZMod sends it to 0 in ZMod 2); R/(2) = F_2 FINITE (ker(toZMod o fst)
= span{(2,2)} and the map is surjective - span{(2,2)} = 2Z_2 x Q since 2 is a unit
in Q); but R/(s) = 0 x Q = Q is INFINITE (snd has kernel span{(1,0)}; a finite
quotient would make Q finite). The Q factor is invisible to R/(2) yet survives in
R/(1+2b). The negation is formalized below. (Historical: PROVEN special case
(computational, S5): R = Z[t]/(monic f) via Res(f, 1+2b) = 1 + 2K odd.) -/
theorem t176_conjecture_alpha_refuted :
    ¬ (∀ (A : Type) [CommRing A] [IsNoetherianRing A] (b : A),
        (∀ x : A, (2 : A) * x = 0 → x = 0) → ¬ IsUnit (2 : A) →
        Finite (A ⧸ Ideal.span {(2 : A)}) →
        Finite (A ⧸ Ideal.span {(1 + 2 * b)})) := by
  intro halpha
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set A := PadicInt 2 × Rat
  -- helper: span membership facts for the generator (2,2)
  have hgen : ((2 : PadicInt 2), (2 : Rat)) ∈
      Ideal.span {((2 : PadicInt 2), (2 : Rat))} :=
    Ideal.mem_span_singleton.mpr ⟨1, by simp⟩
  have hnonunit : ¬ IsUnit ((2 : PadicInt 2), (2 : Rat)) := by
    intro hu
    have hz2 : IsUnit (2 : PadicInt 2) :=
      IsUnit.map (RingHom.fst (PadicInt 2) Rat) hu
    have hz0 : IsUnit (PadicInt.toZMod (2 : PadicInt 2)) :=
      IsUnit.map PadicInt.toZMod hz2
    have hval : PadicInt.toZMod (2 : PadicInt 2) = (0 : ZMod 2) := by
      have h2cast : (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) := rfl
      rw [h2cast, map_natCast]
      exact ZMod.natCast_self 2
    rw [hval] at hz0
    exact not_isUnit_zero hz0
  have hfin2 : Finite (A ⧸ Ideal.span {((2 : PadicInt 2), (2 : Rat))}) := by
    -- phi = toZMod o fst : A ->+* ZMod 2 is surjective with kernel span{(2,2)}
    let phi : A →+* ZMod 2 :=
      RingHom.comp PadicInt.toZMod (RingHom.fst (PadicInt 2) Rat)
    have hsurj : Function.Surjective phi := ZMod.ringHom_surjective phi
    have hker : RingHom.ker phi = Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
      ext x
      constructor
      · intro hx
        have hx1 : x.1 ∈ RingHom.ker PadicInt.toZMod := by
          rw [RingHom.mem_ker] at hx ⊢
          exact hx
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton] at hx1
        obtain ⟨a, ha⟩ := hx1
        -- x = (x.1, 0) + (0, x.2); (x.1,0) = (2,2)*(a,0); (0,x.2) = (0,2)*(0,x.2/2);
        -- (0,2) = (2,2) - (2,2)*(1,0); everything lands in span{(2,2)}.
        have h02 : ((0 : PadicInt 2), (2 : Rat)) ∈
            Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
          have heq : ((0 : PadicInt 2), (2 : Rat))
              = ((2 : PadicInt 2), (2 : Rat))
                - ((2 : PadicInt 2), (2 : Rat)) * ((1 : PadicInt 2), (0 : Rat)) := by
            ext <;> simp
          rw [heq]
          exact Ideal.sub_mem _ hgen (by rw [mul_comm]; exact Ideal.mul_mem_left _ _ hgen)
        have h0x : ((0 : PadicInt 2), x.2) ∈
            Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
          have heq : ((0 : PadicInt 2), x.2)
              = ((0 : PadicInt 2), (2 : Rat)) * ((0 : PadicInt 2), x.2 / 2) := by
            apply Prod.ext
            · show (0 : PadicInt 2) = (0 : PadicInt 2) * (0 : PadicInt 2)
              exact (zero_mul _).symm
            · show x.2 = (2 : Rat) * (x.2 / 2)
              field_simp
          rw [heq]
          exact by rw [mul_comm]; exact Ideal.mul_mem_left _ _ h02
        have hx1' : ((x.1 : PadicInt 2), (0 : Rat)) ∈
            Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
          have heq : ((x.1 : PadicInt 2), (0 : Rat))
              = ((2 : PadicInt 2), (2 : Rat)) * (a, (0 : Rat)) := by
            ext <;> simp [ha]
          rw [heq]
          exact by rw [mul_comm]; exact Ideal.mul_mem_left _ _ hgen
        have hsum : x = ((x.1 : PadicInt 2), (0 : Rat)) + ((0 : PadicInt 2), x.2) := by
          ext <;> simp
        rw [hsum]
        exact Ideal.add_mem _ hx1' h0x
      · intro hx
        rw [RingHom.mem_ker]
        show PadicInt.toZMod x.1 = 0
        have hx' : x ∈ Ideal.span {((2 : PadicInt 2), (2 : Rat))} := hx
        rw [Ideal.mem_span_singleton] at hx'
        obtain ⟨c, hc⟩ := hx'
        have h1 : x.1 = (2 : PadicInt 2) * c.1 := congrArg Prod.fst hc
        rw [h1, map_mul]
        have h2z : PadicInt.toZMod (2 : PadicInt 2) = (0 : ZMod 2) := by
          have h2cast : (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) := rfl
          rw [h2cast, map_natCast]
          exact ZMod.natCast_self 2
        rw [h2z]
        simp
    have e : A ⧸ RingHom.ker phi ≃+* ZMod 2 :=
      RingHom.quotientKerEquivOfSurjective hsurj
    have hfin : Finite (A ⧸ RingHom.ker phi) :=
      Finite.of_surjective (f := (e.symm : ZMod 2 → A ⧸ RingHom.ker phi))
        e.symm.surjective
    rw [hker] at hfin
    exact hfin
  have hnzd : ∀ x : A, (2 : A) * x = 0 → x = 0 := by
    intro x hx
    have h1 : (2 : PadicInt 2) * x.1 = 0 := congrArg Prod.fst hx
    have h2 : (2 : Rat) * x.2 = 0 := congrArg Prod.snd hx
    exact Prod.ext
      ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by norm_num)))
      ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hres := halpha A (0, (-1 : Rat) / 2) hnzd hnonunit hfin2
  -- hres : Finite (A ⧸ span{(1 + 2b)}); but 1 + 2b = (1,0) and A/(1,0) = Q
  have hs : (1 : A) + 2 * ((0 : PadicInt 2), (-1 : Rat) / 2)
      = ((1 : PadicInt 2), (0 : Rat)) := by
    apply Prod.ext
    · show (1 : PadicInt 2) + (2 : PadicInt 2) * (0 : PadicInt 2) = (1 : PadicInt 2)
      simp
    · show (1 : Rat) + (2 : Rat) * ((-1 : Rat) / 2) = (0 : Rat)
      norm_num
  rw [hs] at hres
  -- snd : A ->+* Q is surjective with kernel span{(1,0)}
  let psi : A →+* Rat := RingHom.snd (PadicInt 2) Rat
  have hsurj' : Function.Surjective psi := by
    intro q
    exact ⟨(0, q), rfl⟩
  have hker' : RingHom.ker psi =
      Ideal.span {((1 : PadicInt 2), (0 : Rat))} := by
    ext x
    constructor
    · intro hx
      have hx2 : x.2 = 0 := by
        rw [RingHom.mem_ker] at hx
        exact hx
      rw [Ideal.mem_span_singleton]
      refine ⟨(x.1, (0 : Rat)), ?_⟩
      have hxc : x = (x.1, (0 : Rat)) := Prod.ext rfl hx2
      rw [hxc]
      show (x.1, (0 : Rat)) = ((1 : PadicInt 2) * x.1, (0 : Rat) * (0 : Rat))
      apply Prod.ext
      · show x.1 = (1 : PadicInt 2) * x.1
        exact (one_mul _).symm
      · show (0 : Rat) = (0 : Rat) * (0 : Rat)
        exact (zero_mul _).symm
    · intro hx
      rw [RingHom.mem_ker]
      show x.2 = 0
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      have h2 : x.2 = (0 : Rat) * c.2 := congrArg Prod.snd hc
      simpa using h2
  have e' : A ⧸ Ideal.span {((1 : PadicInt 2), (0 : Rat))} ≃+* Rat := by
    have e0 : A ⧸ RingHom.ker psi ≃+* Rat :=
      RingHom.quotientKerEquivOfSurjective hsurj'
    rw [hker'] at e0
    exact e0
  haveI := hres
  have hfinRat : Finite Rat :=
    Finite.of_surjective (f := (e' : A ⧸ _ → Rat)) e'.surjective
  exact not_finite_iff_infinite.mpr inferInstance hfinRat

/-! ### Conjecture-alpha partials (t181) - structural reductions + the Theorem-C
assembly, all conditional on alpha itself. -/

/-- **Cast bridge (t181).** The semiring literal `(n : R ⧸ I)` is the quotient map
applied to `(n : R)`. Used to move between `(2 : R ⧸ N)` and `Ideal.Quotient.mk N 2`. -/
theorem t176_quot_natCast (I : Ideal R) (n : ℕ) :
    (n : R ⧸ I) = Ideal.Quotient.mk I (n : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ih,
      show ((k + 1 : ℕ) : R) = (k : R) + 1 from Nat.cast_succ k,
      map_add, map_one]

/-- **Alpha-partial 1 (t181, unit case).** If s = 1+2b is a unit then R/(s) = 0:
finite. Trivial case split for alpha. -/
theorem t176_alpha_unit (b : R) (hu : IsUnit (1 + 2 * b)) :
    Finite (R ⧸ Ideal.span {(1 + 2 * b)}) := by
  obtain ⟨u, hu'⟩ := hu
  have htop : Ideal.span {(1 + 2 * b : R)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.mem_span_singleton.mpr ⟨↑(u⁻¹), ?_⟩
    calc (1 : R) = (↑u) * ↑(u⁻¹) := (u.mul_inv).symm
      _ = (1 + 2 * b) * ↑(u⁻¹) := by rw [hu']
  rw [htop]
  haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := ⟨fun a b => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b
    rw [← hx, ← hy, Ideal.Quotient.eq]
    trivial⟩
  exact Finite.of_surjective (f := fun _ : PUnit => (0 : R ⧸ (⊤ : Ideal R)))
    (fun y => ⟨PUnit.unit, Subsingleton.elim _ y⟩)

/-- **Alpha-partial 2 (t181, comaximal intersection).** span{2} cap span{s} =
span{2s} for s = 1+2b (comaximality: the general fact that comaximal ideals satisfy
I cap J = I*J; here 1 = s + 2*(-b) explicitly). -/
theorem t176_comax_inter (b : R) :
    (span {(2 : R)} ⊓ span {(1 + 2 * b : R)}) = span {(2 * (1 + 2 * b))} := by
  apply le_antisymm
  · intro d hd
    have hd2 : d ∈ span {(2 : R)} := hd.1
    have hds : d ∈ span {(1 + 2 * b : R)} := hd.2
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hd2
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hds
    refine Ideal.mem_span_singleton.mpr ⟨a - w * b, ?_⟩
    calc d = d * 1 := by ring
      _ = d * ((1 + 2 * b) + (2 : R) * (-b)) := by
          rw [show (1 + 2 * b) + (2 : R) * (-b) = (1 : R) from by ring]
      _ = d * (1 + 2 * b) + d * ((2 : R) * (-b)) := by ring
      _ = (2 * a) * (1 + 2 * b) + ((1 + 2 * b) * w) * (2 * (-b)) := by
          have e1 : d * (1 + 2 * b) = (2 * a) * (1 + 2 * b) := by rw [ha]
          have e2 : d * ((2 : R) * (-b)) = ((1 + 2 * b) * w) * (2 * (-b)) := by
            rw [hw]
          rw [e1, e2]
      _ = (2 : R) * (1 + 2 * b) * (a - w * b) := by ring
  · intro d hd
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hd
    refine Submodule.mem_inf.mpr ⟨Ideal.mem_span_singleton.mpr ⟨(1 + 2 * b) * t, ?_⟩,
      Ideal.mem_span_singleton.mpr ⟨(2 : R) * t, ?_⟩⟩
    · calc d = 2 * (1 + 2 * b) * t := ht
      _ = 2 * ((1 + 2 * b) * t) := by ring
    · calc d = 2 * (1 + 2 * b) * t := ht
      _ = (1 + 2 * b) * (2 * t) := by ring

/-- **Alpha-partial 3 (t181, reduction).** With R/(2) finite: alpha for s iff
alpha for 2s. Forward: R/2s injects into R/2 x R/s (kernel = 2R cap sR = 2sR by
t176_comax_inter). Backward: factor surjection R/2s onto R/s. -/
theorem t176_alpha_iff_2s (hfin2 : Finite (R ⧸ Ideal.span {(2 : R)})) (b : R) :
    Finite (R ⧸ Ideal.span {(1 + 2 * b)}) ↔
      Finite (R ⧸ Ideal.span {(2 * (1 + 2 * b))}) := by
  constructor
  · intro hfin
    haveI : Finite (R ⧸ Ideal.span {(2 : R)}) := hfin2
    haveI : Finite (R ⧸ Ideal.span {(1 + 2 * b)}) := hfin
    refine Finite.of_injective (f := fun x : R ⧸ Ideal.span {(2 * (1 + 2 * b))} =>
      (Ideal.Quotient.mk (Ideal.span {(2 : R)}) (Quotient.out x),
       Ideal.Quotient.mk (Ideal.span {(1 + 2 * b)}) (Quotient.out x))) ?_
    intro x y hxy
    have h2 : (Quotient.out x : R) - Quotient.out y ∈ Ideal.span {(2 : R)} :=
      Ideal.Quotient.eq.mp (congrArg Prod.fst hxy)
    have hs : (Quotient.out x : R) - Quotient.out y ∈
        Ideal.span {(1 + 2 * b : R)} :=
      Ideal.Quotient.eq.mp (congrArg Prod.snd hxy)
    have hin : (Quotient.out x : R) - Quotient.out y ∈
        (span {(2 : R)} ⊓ span {(1 + 2 * b : R)}) := ⟨h2, hs⟩
    have h2s : (Quotient.out x : R) - Quotient.out y ∈
        Ideal.span {(2 * (1 + 2 * b))} := by
      rw [t176_comax_inter R b] at hin
      exact hin
    have hx : Ideal.Quotient.mk _ (Quotient.out x) = x := Quotient.out_eq' _
    have hy : Ideal.Quotient.mk _ (Quotient.out y) = y := Quotient.out_eq' _
    rw [← hx, ← hy, Ideal.Quotient.eq]
    exact h2s
  · intro hfin
    have hdvd : (1 + 2 * b) ∣ 2 * (1 + 2 * b) :=
      dvd_mul_of_dvd_right (dvd_refl (1 + 2 * b)) (2 : R)
    have hle : Ideal.span {(2 * (1 + 2 * b) : R)} ≤ Ideal.span {(1 + 2 * b)} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr hdvd))
    refine Finite.of_surjective (f := Ideal.Quotient.factor hle) ?_
    exact Ideal.Quotient.factor_surjective hle

/-- **Alpha-partial 4 (t181, N embeds).** Alpha at the det-trick s => N =
cap_n (2R)^n is finite. Proof: take b from t176_det_trick; N cap sR = 0
(t176_N_inter_sR) makes N -> R/(s) injective; R/(s) finite by halpha. -/
theorem t176_N_finite_of_alpha [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (halpha : ∀ b : R, Finite (R ⧸ Ideal.span {(1 + 2 * b)})) :
    Finite ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Submodule R R) := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2nzd
  have hinter : (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) ⊓
      Ideal.span {(1 + 2 * b)} = ⊥ := t176_N_inter_sR R b hb
  haveI : Finite (R ⧸ Ideal.span {(1 + 2 * b)}) := halpha b
  refine Finite.of_injective (f := fun x :
      ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Ideal R) =>
    Ideal.Quotient.mk (Ideal.span {(1 + 2 * b)}) (x : R)) ?_
  intro a c h
  have hmem : (a : R) - (c : R) ∈ Ideal.span {(1 + 2 * b)} := Ideal.Quotient.eq.mp h
  have hN : (a : R) - (c : R) ∈ ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Ideal R) :=
    Submodule.sub_mem (p := ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Ideal R))
      a.property c.property
  have hbot : (a : R) - (c : R) ∈
      ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) ⊓ Ideal.span {(1 + 2 * b)} : Submodule R R) :=
    Submodule.mem_inf.mpr ⟨hN, hmem⟩
  rw [hinter] at hbot
  have h0 : (a : R) - (c : R) = 0 := (Submodule.mem_bot R).mp hbot
  exact Subtype.ext (sub_eq_zero.mp h0)

/-- **Alpha-partial 5 (t181, Theorem C conditional on alpha).** NO huge instance:
R Noetherian + 2 nzd + 2 non-unit + R/(2) finite + alpha (for every b) + |R| > c is
a contradiction. Assembly: det-trick b kills N; N finite by t176_N_finite_of_alpha;
then Theorem A (t175_sliver_kill_separated_stmt) applied to R/N gives |R/N| <= c:
  - 2 stays a non-unit in R/N (a unit would give 1 in 2R + N = 2R, since N <= 2R),
  - (R/N)/(2) is finite: surjective image of R/(2) (the composite R -> R/N -> (R/N)/2
    has kernel 2R because N <= 2R),
  - R/N is 2-adically separated: membership in every (2(R/N))^k lifts through the
    surjective quotient map and adjusts by N <= (2R)^k, so the witness lands in N
    and x = 0.
Finally |R| <= |N| * |R/N| <= aleph0 * c = c (section via Classical.choose on the
surjective quotient map), contradicting |R| > c. -/
theorem t176_no_huge_of_alpha [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0) (h2u : ¬ IsUnit (2 : R))
    (hfin2 : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hcard : Cardinal.continuum < Cardinal.mk R)
    (halpha : ∀ b : R, Finite (R ⧸ Ideal.span {(1 + 2 * b)})) : False := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2nzd
  set N : Submodule R R := ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n with hN
  have hNf : Finite N := t176_N_finite_of_alpha R h2nzd halpha
  have hcast2 : (Ideal.Quotient.mk N (2 : R) : R ⧸ N) = (2 : R ⧸ N) :=
    (t176_quot_natCast R N 2).symm
  -- step 1: 2 stays a non-unit in R/N
  have h2N : ¬ IsUnit (2 : R ⧸ N) := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : R ⧸ N)
    have h1 : Ideal.Quotient.mk N ((2 : R) * a) = 1 := by
      calc Ideal.Quotient.mk N ((2 : R) * a)
          = Ideal.Quotient.mk N (2 : R) * Ideal.Quotient.mk N a := by rw [map_mul]
        _ = (2 : R ⧸ N) * ↑(u⁻¹) := by rw [hcast2, ha]
        _ = ↑u * ↑(u⁻¹) := by rw [← hu']
        _ = 1 := u.val_inv
    have hmem : (2 : R) * a - 1 ∈ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1]
      simp
    have hspan : (2 : R) * a - 1 ∈ Ideal.span {(2 : R)} := by
      have h1' : (2 : R) * a - 1 ∈ (Ideal.span {(2 : R)}) ^ 1 :=
        (Submodule.mem_iInf _).mp hmem 1
      rwa [pow_one] at h1'
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hspan
    have hu2 : (2 : R) * (a - t) = 1 := by
      calc (2 : R) * (a - t) = (2 : R) * a - (2 : R) * t := by ring
        _ = (2 : R) * a - ((2 : R) * a - 1) := by rw [ht]
        _ = 1 := by ring
    exact h2u ⟨Units.mk (2 : R) (a - t) hu2 (by rw [mul_comm]; exact hu2), rfl⟩
  -- step 2: (R/N)/(2) is finite (surjective image of R/(2))
  have hTfin : Finite ((R ⧸ N) ⧸ Ideal.span {(2 : R ⧸ N)}) := by
    haveI : Finite (R ⧸ Ideal.span {(2 : R)}) := hfin2
    have hsur : Function.Surjective (fun x : R ⧸ Ideal.span {(2 : R)} =>
        Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N (Quotient.out x))) := by
      intro t
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective t
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z
      have hdiff : Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r) - r ∈
          Ideal.span {(2 : R)} :=
        Ideal.Quotient.eq.mp (Quotient.out_eq' (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hdiff
      have hmem2 : Ideal.Quotient.mk N
          (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r)) -
          Ideal.Quotient.mk N r ∈ Ideal.span {(2 : R ⧸ N)} := by
        refine Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk N s, ?_⟩
        calc Ideal.Quotient.mk N (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r)) - Ideal.Quotient.mk N r = Ideal.Quotient.mk N (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r) - r) := by rw [map_sub]
          _ = Ideal.Quotient.mk N ((2 : R) * s) := by rw [hs]
          _ = (Ideal.Quotient.mk N (2 : R)) * Ideal.Quotient.mk N s := by rw [map_mul]
          _ = (2 : R ⧸ N) * Ideal.Quotient.mk N s := by rw [hcast2]
      have hzero : Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r)) -
            Ideal.Quotient.mk N r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem2
      have hsub : Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))) -
          Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)}) (Ideal.Quotient.mk N r) = 0 := by
        rw [← map_sub, hzero]
      have hker : Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))) =
          Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)}) (Ideal.Quotient.mk N r) :=
        sub_eq_zero.mp hsub
      refine ⟨Ideal.Quotient.mk (Ideal.span {(2 : R)}) r, ?_⟩
      show Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))) = t
      rw [hker, hr]
      exact hz
    exact Finite.of_surjective _ hsur
  -- step 3: R/N is 2-adically separated
  have hpow : ∀ k : ℕ, (Ideal.span {(2 : R ⧸ N)}) ^ k =
      Ideal.map (Ideal.Quotient.mk N) ((Ideal.span {(2 : R)}) ^ k) := by
    intro k
    rw [Ideal.map_pow]
    congr 1
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · intro hx
      have hxl : x = (2 : R ⧸ N) := by simpa using hx
      refine ⟨(2 : R), by simp, ?_⟩
      rw [hxl]
      exact (t176_quot_natCast R N 2).symm
    · rintro ⟨y, hy, hxy⟩
      have hyl : y = (2 : R) := by simpa using hy
      rw [← hxy, hyl]
      exact (t176_quot_natCast R N 2).symm
  have hsep : ⨅ n : ℕ, (Ideal.span {(2 : R ⧸ N)}) ^ n = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 : x ∈ Ideal.span {(2 : R ⧸ N)} := by
      have := (Submodule.mem_iInf _).mp hx 1
      rwa [pow_one] at this
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx1
    obtain ⟨y1, hy1⟩ := Ideal.Quotient.mk_surjective a
    have hx' : x = Ideal.Quotient.mk N ((2 : R) * y1) := by
      rw [ha, ← hy1, ← hcast2, ← map_mul]
    have h2y : (2 : R) * y1 ∈ ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n := by
      rw [Submodule.mem_iInf]
      intro k
      match k with
      | 0 => simp
      | (k' + 1) =>
        have hxk : x ∈ (Ideal.span {(2 : R ⧸ N)}) ^ (k' + 1) :=
          (Submodule.mem_iInf _).mp hx (k' + 1)
        rw [hpow] at hxk
        obtain ⟨z, hz1, hz2⟩ := (Ideal.mem_map_iff_of_surjective
          (f := Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective).mp hxk
        have hdiff : z - (2 : R) * y1 ∈ N := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz2, ← hx']
          simp
        have hz2y : z - (2 : R) * y1 ∈ (Ideal.span {(2 : R)}) ^ (k' + 1) :=
          (Submodule.mem_iInf _).mp hdiff (k' + 1)
        have hid : (2 : R) * y1 = z - (z - (2 : R) * y1) := by ring
        rw [hid]
        exact Submodule.sub_mem (p := (Ideal.span {(2 : R)}) ^ (k' + 1)) hz1 hz2y
    rw [hx']
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2y
  -- step 4: Theorem A on R/N + cardinal arithmetic
  have hle : Cardinal.mk (R ⧸ N) ≤ Cardinal.continuum :=
    t175_sliver_kill_separated_stmt (R ⧸ N) h2N hTfin hsep
  let sec : R ⧸ N → R := fun z => Classical.choose (Ideal.Quotient.mk_surjective z)
  have sec_spec : ∀ z : R ⧸ N, Ideal.Quotient.mk N (sec z) = z :=
    fun z => Classical.choose_spec (Ideal.Quotient.mk_surjective z)
  let f : R → N × (R ⧸ N) := fun r =>
    (⟨r - sec (Ideal.Quotient.mk N r), by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sec_spec]
      simp⟩, Ideal.Quotient.mk N r)
  have hinj : Function.Injective f := by
    intro x y h
    have hmk : Ideal.Quotient.mk N x = Ideal.Quotient.mk N y := congrArg Prod.snd h
    have hval : (x - sec (Ideal.Quotient.mk N x) : R) =
        (y - sec (Ideal.Quotient.mk N y) : R) :=
      congrArg (fun p : N × (R ⧸ N) => (p.1 : R)) h
    have hsec : sec (Ideal.Quotient.mk N x) = sec (Ideal.Quotient.mk N y) :=
      congrArg sec hmk
    calc x = (x - sec (Ideal.Quotient.mk N x)) + sec (Ideal.Quotient.mk N x) := by ring
      _ = (y - sec (Ideal.Quotient.mk N y)) + sec (Ideal.Quotient.mk N y) := by
          rw [hval, hsec]
      _ = y := by ring
  have hcard' : Cardinal.mk R ≤ Cardinal.continuum := by
    haveI : Finite N := hNf
    calc Cardinal.mk R
        ≤ Cardinal.mk (N × (R ⧸ N)) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.mk N * Cardinal.mk (R ⧸ N) := by
          rw [Cardinal.mk_prod]
          simp only [Cardinal.lift_id]
      _ ≤ Cardinal.aleph0 * Cardinal.continuum :=
          mul_le_mul' Cardinal.mk_le_aleph0 hle
      _ = Cardinal.continuum := by
          rw [mul_comm, Cardinal.continuum_mul_aleph0]
  exact absurd hcard' (not_le.mpr hcard)
