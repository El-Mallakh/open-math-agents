import Mathlib

/-!
# t214 probe r5 (RC=0, 0 errors) - the DIAGONAL-PULLBACK QUOTIENT theorem (GAP A research, turns 214-215)

For A a Noetherian domain, n : Nat, a : Fin n -> A, I = span (Set.range a), the
diagonal pullback subring R_I = { p : A x A | p.1 - p.2 in I } is a surjective
image of the Noetherian domain MvPolynomial (Fin n) A via P |-> (P(0), P(a)).

R1 LESSONS (compile_probe_t214_r1.log, RC=1, 24 errors - ALL fixed here):
(1) Subring fields are PRIMED and include neg_mem': carrier, one_mem',
    mul_mem', zero_mem', add_mem', neg_mem' (Subring extends Subsemiring +
    AddSubgroup; Subring/Defs.lean:165).
(2) structure-field proofs must simp the GOAL side too: `simp only
    [Set.mem_setOf_eq] at ha hb` PLUS `simp only [Set.mem_setOf_eq,
    Prod.fst_mul, Prod.snd_mul]` (r1 rewrote a hypothesis-shaped goal and
    missed (a*b).1 unexpanded).
(3) MvPolynomial.induction_on (Basic.lean:386) has cases C / add / mul_X -
    NOT C/X/add/mul (no X case; the X-step is mul_X: motive p -> motive
    (p * X n), via phi(X n) = (0, a n)).
(4) No Mathlib instance AddGroup -> IsCancelAdd: build IsCancelAdd A manually
    (fields add_left_cancel/add_right_cancel per Defs.lean:92; right-cancel
    via the add_comm trans-chain).
(5) `MvPolynomial.aeval a` leaves the coefficient-ring metavariable ?m unresolved
    inside RingHom.prod - pin with (R := A) (aeval's section variables are
    sigma R S1, Eval.lean:593) and take .toRingHom explicitly.
(6) `MvPolynomial.aeval_mul` / `RingHom.map_id` do NOT exist - use the generic
    `map_mul` / `map_one` / `map_zero` / `map_add` (AlgHomClass/RingHomClass).
(7) Submodule.span_induction (Span/Defs.lean:139) argument order is
    mem, ZERO, add, smul, then hx; pin (s := Set.range a) (p := ...) explicitly
    (dependent motive: membership proof is an argument, ignored here).
(8) algebraMap A A b = b: local lemma by rfl (Algebra.id field). Used to
    normalize aeval_C's RHS.
(9) `r • x = r * x` for A over itself: NOT taken by defeq blindly - go through
    Algebra.smul_def (Defs.lean:276) + the algebraMap lemma.
(10) subtype elements p : ↥(Subring): use (p : A x A).1/.2 (Subtype has no
    .1/.2 projection - r1's "(↑p, ...) of sort Type u" errors); property via
    `simpa using p.property`; final equality via Subtype.ext.
(11) `Finset.sum_eq_single` does not exist under that name; the Fintype version
    `Fintype.sum_eq_single i` (side condition as a rw-generated goal) +
    Pi.single_eq_same / Pi.single_eq_of_ne is the working idiom.
(12) MvPolynomial defs mentioning the Ring instance are NONCOMPUTABLE
    (AddMonoidAlgebra.ring) - mark t213_phi / t213_preimage.

R2 LESSONS (compile_probe_t214_r2.log, RC=1, 11 errors - ALL fixed here):
(13) Ideal/Submodule membership lemmas take the ideal/submodule as an EXPLICIT
    first argument (section variable `(I : Ideal a)` / `(p : Submodule R M)`):
    `Ideal.add_mem I ha hb`, `Ideal.zero_mem I`, `Submodule.smul_mem I r h`,
    `Submodule.neg_mem I h` (Submodule/Defs.lean:203-214,321;
    Ideal/Defs.lean:50-56). `Ideal R` is `abbrev Ideal R := Submodule R R`
    (Ideal/Defs.lean:39) - I passes as p at reducible transparency. Writing
    `Ideal.add_mem ha hb` makes the elaborator eat ha as the IDEAL (the r2
    "expected ?m.148 ∈ ?m.147" errors); `Submodule.neg_mem ha` puts ha where
    p : Submodule R M is expected ("of sort Type" errors).
(14) Subring fields: `one_mem'` / `zero_mem'` are PRIMED (r2: "one_mem is not
    a field" + "Fields missing: one_mem', zero_mem'").
(15) After `rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]` the goal
    `(0 m, a m) = (0, a m)` (LHS first component = `(0 : Fin n -> A) m`) is
    NOT closed by rw - use `simp [MvPolynomial.aeval_X]` (Pi.zero_apply fires).
(16) `simpa using p.property` on SetLike membership `p ∈ t213_diagPullback I`
    simplifies the hypothesis type to `True` (r2 line-234 error) - use TERM
    MODE `have hprop : ... := p.property` (pure defeq: Membership instance /
    SetLike.coe / carrier projection / setOf-beta all unfold at default
    transparency).

R3-R5 LESSONS (r3: 2 errors, r4: 2 errors, r5: RC=0 - all fixed):
(17) `rw [<- sub_add_sub_cancel]` did NOT produce the intended Prod-component
    split (goal stayed `?X - (a.2 + b.2)` form; add_mem's `?a + ?b` conclusion
    hit an HAdd/HSub mismatch) - replaced BOTH sites with an explicit
    `have hre : <goal expression> = (a.1 - a.2) + (b.1 - b.2) := by ring` +
    `rw [hre]` (deterministic, orientation-independent).
(18) `have h := Submodule.smul_mem I _ han` - the `_` sits at smul_mem's
    explicit `r` argument and CANNOT be inferred at have-inference time
    ("failed to infer `have` declaration type" + "don't know how to synthesize
    placeholder for argument `r`") - pin r explicitly:
    `Submodule.smul_mem (Ideal.span (Set.range a)) ((t213_phi n a p).2) han`.

WHY IT MATTERS (landscape t214 section 3): C[[t]] x_C C[[t]] =
{(f,g) : f(0) = g(0)} for |C| > continuum is a FULL GAP A residual instance
(huge, connected, Noetherian, non-domain, single maximal ideal with residue C,
no finite proper quotient) and IS a quotient of the Noetherian domain C[[t]][X]
(this theorem with a = ![t], I = tA). First explicit GAP A-shaped instance
resolved.
-/

namespace T214Probe

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

-- (8) algebraMap A A normalization (Algebra.id field is RingHom.id).
lemma t214_algMap_id (b : A) : algebraMap A A b = b := rfl

-- (4) IsCancelAdd for an additive commutative group (manual).
instance (priority := 100) t214_isCancelAdd_of_addCommGroup [AddCommGroup A] :
    IsCancelAdd A where
  add_left_cancel := fun _ b c h => add_left_cancel h
  add_right_cancel := fun a b c h =>
    add_left_cancel ((add_comm b a).symm.trans (h.trans (add_comm c a)))

-- (1)(2) the diagonal pullback subring: pairs congruent mod I.
def t213_diagPullback (I : Ideal A) : Subring (A × A) where
  carrier := { p | p.1 - p.2 ∈ I }
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul]
    have h : a.1 * b.1 - a.2 * b.2 = a.1 * (b.1 - b.2) + (a.1 - a.2) * b.2 := by
      ring
    rw [h]
    apply Ideal.add_mem
    · have hsm := Submodule.smul_mem I a.1 hb
      rwa [Algebra.smul_def, t214_algMap_id] at hsm
    · have hsm := Submodule.smul_mem I b.2 ha
      rw [Algebra.smul_def, t214_algMap_id] at hsm
      rw [mul_comm]
      exact hsm
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add]
    have hre : a.1 + b.1 - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) := by ring
    rw [hre]
    exact Ideal.add_mem I ha hb
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at ha
    show -(a.1) - -(a.2) ∈ I
    have h : -(a.1) - -(a.2) = -(a.1 - a.2) := by ring
    rw [h]
    exact Submodule.neg_mem I ha
  one_mem' := by
    show (1 : A) - (1 : A) ∈ I
    rw [sub_self]
    exact Ideal.zero_mem I
  zero_mem' := by
    show (0 : A) - (0 : A) ∈ I
    rw [sub_zero]
    exact Ideal.zero_mem I

-- (5)(12) phi : P |-> (P(0...0), P(a)).
noncomputable def t213_phi (n : ℕ) (a : Fin n → A) : MvPolynomial (Fin n) A →+* A × A :=
  RingHom.prod
    ((MvPolynomial.aeval (R := A) (0 : Fin n → A)).toRingHom)
    ((MvPolynomial.aeval (R := A) a).toRingHom)

-- (3)(6) the image of phi lands in the diagonal pullback of span (range a).
theorem t213_phi_mem (n : ℕ) (a : Fin n → A) (P : MvPolynomial (Fin n) A) :
    (t213_phi n a P).1 - (t213_phi n a P).2 ∈ Ideal.span (Set.range a) := by
  induction P using MvPolynomial.induction_on with
  | C b =>
      have h1 : (t213_phi n a (MvPolynomial.C b)).1 = b := by
        show MvPolynomial.aeval (R := A) (0 : Fin n → A) (MvPolynomial.C b) = b
        simp [MvPolynomial.aeval_C, t214_algMap_id]
      have h2 : (t213_phi n a (MvPolynomial.C b)).2 = b := by
        show MvPolynomial.aeval (R := A) a (MvPolynomial.C b) = b
        simp [MvPolynomial.aeval_C, t214_algMap_id]
      rw [h1, h2, sub_self]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have hphi : t213_phi n a (p + q) = t213_phi n a p + t213_phi n a q :=
        map_add _ _ _
      rw [hphi]
      simp only [Prod.fst_add, Prod.snd_add]
      have hre :
          (t213_phi n a p).1 + (t213_phi n a q).1
              - ((t213_phi n a p).2 + (t213_phi n a q).2)
            = ((t213_phi n a p).1 - (t213_phi n a p).2)
              + ((t213_phi n a q).1 - (t213_phi n a q).2) := by ring
      rw [hre]
      exact Ideal.add_mem (Ideal.span (Set.range a)) hp hq
  | mul_X p m hp =>
      have hphi : t213_phi n a (p * MvPolynomial.X m)
          = t213_phi n a p * t213_phi n a (MvPolynomial.X m) :=
        map_mul _ _ _
      rw [hphi]
      have hphiX : t213_phi n a (MvPolynomial.X m) = (0, a m) := by
        show (MvPolynomial.aeval (R := A) (0 : Fin n → A)
              (MvPolynomial.X m),
            MvPolynomial.aeval (R := A) a (MvPolynomial.X m)) = (0, a m)
        simp [MvPolynomial.aeval_X]
      rw [hphiX]
      simp only [Prod.fst_mul, Prod.snd_mul]
      have hz : (t213_phi n a p).1 * 0 - (t213_phi n a p).2 * a m
          = -((t213_phi n a p).2 * a m) := by ring
      rw [hz]
      refine Submodule.neg_mem (Ideal.span (Set.range a)) ?_
      have han : a m ∈ Ideal.span (Set.range a) := by
        apply Submodule.subset_span
        exact Set.mem_range.mpr ⟨m, rfl⟩
      have hsm : (t213_phi n a p).2 * a m ∈ Ideal.span (Set.range a) := by
        have h := Submodule.smul_mem (Ideal.span (Set.range a))
          ((t213_phi n a p).2) han
        rwa [Algebra.smul_def, t214_algMap_id] at h
      exact hsm

-- (7)(11) span-membership => explicit combination.
theorem t213_range_combo (n : ℕ) (a : Fin n → A) {x : A}
    (hx : x ∈ Ideal.span (Set.range a)) :
    ∃ c : Fin n → A, x = ∑ i : Fin n, c i * a i := by
  refine Submodule.span_induction (s := Set.range a)
    (p := fun y _ => ∃ c : Fin n → A, y = ∑ i : Fin n, c i * a i)
    ?mem ?zero ?add ?smul hx
  · intro y hy
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Pi.single i 1, ?_⟩
    rw [Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro b hb
      simp [Pi.single_eq_of_ne hb]
  · refine ⟨0, ?_⟩
    simp
  · intro x y _ _ hpx hpy
    obtain ⟨cx, hcx⟩ := hpx
    obtain ⟨cy, hcy⟩ := hpy
    refine ⟨cx + cy, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [← hcx, ← hcy]
  · intro r x _ hpx
    obtain ⟨cy, hcy⟩ := hpx
    refine ⟨fun i => r * cy i, ?_⟩
    have hsm : r • x = r * x := by rw [Algebra.smul_def, t214_algMap_id]
    rw [hsm, hcy, Finset.mul_sum]
    simp only [mul_assoc]

-- (12) the explicit preimage and its phi-image.
noncomputable def t213_preimage (n : ℕ) (a : Fin n → A) (p : A × A) (c : Fin n → A) :
    MvPolynomial (Fin n) A :=
  MvPolynomial.C p.1 - ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i

theorem t213_phi_preimage (n : ℕ) (a : Fin n → A) (p : A × A) (c : Fin n → A)
    (hp : p.1 - p.2 = ∑ i : Fin n, c i * a i) :
    t213_phi n a (t213_preimage n a p c) = p := by
  have h1 : (t213_phi n a (t213_preimage n a p c)).1 = p.1 := by
    show MvPolynomial.aeval (R := A) (0 : Fin n → A)
        (MvPolynomial.C p.1 - ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i)
        = p.1
    simp [map_sub, map_sum, MvPolynomial.aeval_C, t214_algMap_id,
      MvPolynomial.aeval_X, mul_zero, Finset.sum_const_zero, sub_zero]
  have h2 : (t213_phi n a (t213_preimage n a p c)).2 = p.2 := by
    show MvPolynomial.aeval (R := A) a
        (MvPolynomial.C p.1 - ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i)
        = p.2
    simp only [map_sub, map_sum, MvPolynomial.aeval_C, t214_algMap_id,
      MvPolynomial.aeval_X, map_mul]
    rw [← hp, sub_sub_cancel]
  exact Prod.ext h1 h2

-- (10) the bundled theorem, in the H2 conclusion shape.
theorem t213_pullback_diag_quotient (n : ℕ) (a : Fin n → A) :
    ∃ (D : Type u) (instC : CommRing D) (instD : IsDomain D)
      (instN : IsNoetherianRing D)
      (f : D →+* ↥(t213_diagPullback (Ideal.span (Set.range a)))),
      Function.Surjective f := by
  refine ⟨MvPolynomial (Fin n) A, inferInstance, inferInstance, inferInstance, ?f, ?surj⟩
  · exact
      { toFun := fun P => ⟨t213_phi n a P, t213_phi_mem n a P⟩
        map_one' := by
          refine Subtype.ext ?_
          show (t213_phi n a 1 : A × A) = 1
          simp [t213_phi]
        map_mul' := fun P Q => by
          refine Subtype.ext ?_
          show (t213_phi n a (P * Q) : A × A) = t213_phi n a P * t213_phi n a Q
          simp [t213_phi, map_mul]
        map_zero' := by
          refine Subtype.ext ?_
          show (t213_phi n a 0 : A × A) = 0
          simp [t213_phi]
        map_add' := fun P Q => by
          refine Subtype.ext ?_
          show (t213_phi n a (P + Q) : A × A) = t213_phi n a P + t213_phi n a Q
          simp [t213_phi, map_add] }
  · intro p
    have hprop : (p : A × A).1 - (p : A × A).2 ∈ Ideal.span (Set.range a) :=
      p.property
    obtain ⟨c, hc⟩ := t213_range_combo n a hprop
    refine ⟨t213_preimage n a (p : A × A) c, ?_⟩
    have hcomp :
        t213_phi n a (t213_preimage n a (p : A × A) c) = (p : A × A) :=
      t213_phi_preimage n a (p : A × A) c hc
    exact Subtype.ext hcomp

-- (9) concrete-instance sanity (landscape: C[[t]] x_C C[[t]] <- C[[t]][X]).
example : IsDomain (PowerSeries ℚ) := inferInstance
example : IsNoetherianRing (PowerSeries ℚ) := inferInstance
example (n : ℕ) : IsDomain (MvPolynomial (Fin n) ℚ) := inferInstance
example (n : ℕ) : IsNoetherianRing (MvPolynomial (Fin n) ℚ) := inferInstance

end T214Probe
