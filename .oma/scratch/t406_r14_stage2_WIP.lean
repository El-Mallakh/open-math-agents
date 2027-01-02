/-!
 t406 R14 STAGE 2 — WORK IN PROGRESS (banked for t407).

 The 13^4-world collapse case tree (deep134_split), the doubling swap
 (doubling_partner), and the wiring (HthirteenDeep7p / shrink14 /
 main14). Written on top of the compiling Stage 1
 (reductions/oeis-a014197.R1.H2.R1.H2.R14.lean, RC=0 zero-sorry: new
 cores phi(13^4)=phi(3*13183), phi(13^5)=phi(342733), the K1 twin cores
 phi(13^e*13183)=phi(7*13^(e+3))=phi(79*13^(e+2)), core_swap,
 extract2313, coprime_2313).

 STATUS: structurally complete (all 20 branches: R1-R5 residuals + the 10
 unitary swaps). The hard ROOT-CAUSE performance bug is FIXED:

   omega whnf-times-out specifically with a large-composite divisibility
   hyp (13^4|x, 13^5|x, 13183^2|x, ...) in context (micro-verified: t1
   chokes even at 4M heartbeats; `clear h134; omega` compiles). Every
   omega value-derivation (he5/he4'/hc0..hc3) and the 1<=e / 1<=a
   side-conditions were converted to explicit Nat.le_antisymm /
   Nat.lt_succ_iff / Nat.sub_add_cancel / Nat.le_trans; doubling_partner's
   unused 13^4|x binder dropped. ZERO timeouts remain.

 REMAINING (t407): 41 type errors, five classes (pre-existing bugs the
 timeouts had masked):
   A (~19) hphi coprimality used `cop_pow prime hC2 ..` (Coprime (2^a) C)
       where distinct-prime Coprime (2^a) (13^e) / (19) / (7) / (37) /
       (342733) / (13183) is needed. Rebuild from (Coprime p q).pow_left/
       .pow_right on the concrete primes.
   B (~12) extract2313 returns witnesses a,c,e WITHOUT a=padicValNat 2 x
       etc., so `padicValNat_dvd_iff_le : 5 <= padicValNat 13 x` !=
       `5 <= e`. Extend its return with the three equations (witnesses
       already are those), capture in the obtain, rw before use.
   C (~3)  R5 residuals pass h13183C : ¬13183|C where ¬13183|x needed
       -> use hk1.
   D (~3)  doubling_partner refine/omega assembly (No goals / unsolved /
       one_mul orientation) - rebuild the triple explicitly.
   E (~4)  misc (rewrite 2^a not found after h2a subst, etc.).

 DESIGN (kernel-pre-checked, .oma/scratch/t406_families_final.py:
 9720-family-grid 0 failures; 1728-cell coverage map -> 792 close,
 936 residual = R1 576 / R2 144 / R3 24 / R4 48 / R5 144):
   13^4|x, 4|x -> resid134 x OR partner via D (a<=1 doubling); C0e4
   13^4<->3*13183; C0e5 13^5<->342733; C4e4 13^4<->2*13183 (2-shift);
   C4e5 13^5<->342733; C1 3-freeze (2-shift); C2 7<->9; 63x37 63<->37;
   C3 19<->27; K1 13^e*13183 <-> 7*13^(e+3) or 79*13^(e+2).
   resid134 = R1 13183^2|x | R2 13183||x,7|x,79|x | R3 9||x,7|x,
   (49|x or 37|x) | R4 27||x,19|x | R5 (13^6|x or (13^5|x and
   342733|x)),(3-never or 81|x),13183-never.

-/

/-! ### Stage 2: helpers, the residual predicate, the case tree, wiring -/

lemma hp2 (n : ℕ) (hn : 1 ≤ n) : Nat.totient (2 ^ n) = 2 ^ (n - 1) := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega)]
  rw [show (2 : ℕ) - 1 = 1 by norm_num, Nat.mul_one]

lemma pow2_shift (a : ℕ) (ha : 1 ≤ a) : 2 ^ (a - 1) * 2 = 2 ^ a := by
  have h : a - 1 + 1 = a := by omega
  calc 2 ^ (a - 1) * 2 = 2 * 2 ^ (a - 1) := by ring
    _ = 2 ^ (a - 1 + 1) := by rw [pow_succ']
    _ = 2 ^ a := by rw [h]

lemma not_dvd_of_mul_left {p q n : ℕ} (hq : ¬ p ∣ q * n) : ¬ p ∣ n :=
  fun h => hq (by rw [Nat.mul_comm]; exact dvd_mul_of_dvd_left h q)

lemma coprime_mul_right {k m n : ℕ} (h1 : Nat.Coprime k m) (h2 : Nat.Coprime k n) :
    Nat.Coprime k (m * n) :=
  Nat.Coprime.symm (Nat.Coprime.mul_left (Nat.Coprime.symm h1) (Nat.Coprime.symm h2))

/-- p^k is coprime to any n it does not divide (p-power on the LEFT). -/
lemma cop_pow {p n : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ n) (k : ℕ) :
    Nat.Coprime (p ^ k) n :=
  (hp.coprime_iff_not_dvd.mpr h).pow_left k

lemma dvd_of_dvd_mul_right_of {p C x K : ℕ} (hdec : x = K * C) (h : p ∣ C) : p ∣ x := by
  rw [hdec]
  obtain ⟨w, hw⟩ := h
  use K * w
  rw [hw]
  ring

lemma coprime_2313 {a c e : ℕ} {C : ℕ}
    (h2 : ¬ 2 ∣ C) (h3 : ¬ 3 ∣ C) (h13 : ¬ 13 ∣ C) :
    Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ e) C := by
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  exact Nat.Coprime.mul_left
    (Nat.Coprime.mul_left
      ((p2.coprime_iff_not_dvd.mpr h2).pow_left a)
      ((p3.coprime_iff_not_dvd.mpr h3).pow_left c))
    ((p13.coprime_iff_not_dvd.mpr h13).pow_left e)

def resid134 (x : ℕ) : Prop :=
  13183 ^ 2 ∣ x
  ∨ 13183 ∣ x ∧ ¬ 13183 ^ 2 ∣ x ∧ 7 ∣ x ∧ 79 ∣ x
  ∨ 9 ∣ x ∧ ¬ 27 ∣ x ∧ 7 ∣ x ∧ (49 ∣ x ∨ 37 ∣ x)
  ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x
  ∨ (13 ^ 6 ∣ x ∨ (13 ^ 5 ∣ x ∧ 342733 ∣ x)) ∧ (¬ 3 ∣ x ∨ 81 ∣ x)
    ∧ ¬ 13183 ∣ x

set_option maxHeartbeats 2400000 in
theorem deep134_split (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h134 : 13 ^ 4 ∣ x) :
    resid134 x ∨ (∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient) := by
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨a, c, e, C, ha2, he4, hdec, hC2, hC3, hC13⟩ :=
    extract2313 x hx h4 h134
  by_cases hk2 : 13183 ^ 2 ∣ x
  · exact Or.inl (Or.inl hk2)  -- R1
  by_cases hk1 : 13183 ∣ x
  · -- k = 1
    have h13183C : 13183 ∣ C := by
      have hdec' : 13183 ∣ 2 ^ a * 3 ^ c * 13 ^ e * C := by rw [← hdec]; exact hk1
      have hcop : Nat.Coprime 13183 (2 ^ a * 3 ^ c * 13 ^ e) :=
        coprime_mul_right
          (coprime_mul_right
            ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 2)).pow_right a)
            ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 3)).pow_right c))
          ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 13)).pow_right e)
      exact hcop.dvd_of_dvd_mul_left hdec'
    obtain ⟨C', hC'⟩ := h13183C
    have hC'13183 : ¬ 13183 ∣ C' := by
      intro h
      obtain ⟨u, hu⟩ := h
      have hsq : 13183 ^ 2 ∣ C := by use u; rw [hC', hu]; ring
      have hsqx : 13183 ^ 2 ∣ x := by
        obtain ⟨v, hv⟩ := hsq
        use 2 ^ a * 3 ^ c * 13 ^ e * v
        rw [hdec, hv]; ring
      exact hk2 hsqx
    have hC'2 : ¬ 2 ∣ C' := not_dvd_of_mul_left (by rwa [← hC'])
    have hC'3 : ¬ 3 ∣ C' := not_dvd_of_mul_left (by rwa [← hC'])
    have hC'13 : ¬ 13 ∣ C' := not_dvd_of_mul_left (by rwa [← hC'])
    have h13tail : Nat.Coprime 13 (2 ^ a * 3 ^ c * C') :=
      coprime_mul_right
        (coprime_mul_right
          ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13 : ℕ) ∣ 2) |>.pow_right a)
          ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13 : ℕ) ∣ 3) |>.pow_right c))
        ((by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr hC'13)
    have h13183tail : Nat.Coprime 13183 (2 ^ a * 3 ^ c * C') :=
      coprime_mul_right
        (coprime_mul_right
          ((prime13183.coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13183 : ℕ) ∣ 2)) |>.pow_right a)
          ((prime13183.coprime_iff_not_dvd.mpr
            (by norm_num : ¬ (13183 : ℕ) ∣ 3)) |>.pow_right c))
        (prime13183.coprime_iff_not_dvd.mpr hC'13183)
    have hdecK1 : x = (13 ^ e * 13183) * (2 ^ a * 3 ^ c * C') := by
      rw [hdec, hC']; ring
    by_cases h7 : 7 ∣ x
    · by_cases h79 : 79 ∣ x
      · exact Or.inl (Or.inr (Or.inl ⟨hk1, hk2, h7, h79⟩))  -- R2
      · -- K1 79-twin
        have h79C' : ¬ 79 ∣ C' := by
          intro h
          have hdecx : x = (2 ^ a * 3 ^ c * 13 ^ e * 13183) * C' := by
            rw [hdec, hC']; ring
          exact h79 (dvd_of_dvd_mul_right_of hdecx h)
        have hA : Nat.Coprime (13 ^ e * 13183) (2 ^ a * 3 ^ c * C') :=
          Nat.Coprime.mul_left (h13tail.pow_left e) h13183tail
        have h79tail : Nat.Coprime 79 (2 ^ a * 3 ^ c * C') :=
          coprime_mul_right
            (coprime_mul_right
              ((by norm_num : Nat.Prime 79).coprime_iff_not_dvd.mpr
                (by norm_num : ¬ (79 : ℕ) ∣ 2) |>.pow_right a)
              ((by norm_num : Nat.Prime 79).coprime_iff_not_dvd.mpr
                (by norm_num : ¬ (79 : ℕ) ∣ 3) |>.pow_right c))
            ((by norm_num : Nat.Prime 79).coprime_iff_not_dvd.mpr h79C')
        have hB : Nat.Coprime (79 * 13 ^ (e + 2)) (2 ^ a * 3 ^ c * C') :=
          Nat.Coprime.mul_left h79tail (h13tail.pow_left (e + 2))
        have hne : 13 ^ e * 13183 ≠ 79 * 13 ^ (e + 2) := by
          intro h
          have hp : 0 < (13 : ℕ) ^ e := pow_pos (by norm_num) e
          have hrb : 79 * 13 ^ (e + 2) = 13 ^ e * 13351 := by rw [pow_add]; ring
          rw [hrb] at h
          have h2 : 13183 = 13351 := Nat.eq_of_mul_eq_mul_left hp h
          norm_num at h2
        exact Or.inr (core_swap x hx (13 ^ e * 13183) (79 * 13 ^ (e + 2))
          (2 ^ a * 3 ^ c * C') hdecK1 (K1core79 e (Nat.le_trans (by decide : (1 : ℕ) ≤ 4) he4)) hA hB hne)
    · -- K1 7-twin
      have h7C' : ¬ 7 ∣ C' := by
        intro h
        have hdecx : x = (2 ^ a * 3 ^ c * 13 ^ e * 13183) * C' := by
          rw [hdec, hC']; ring
        exact h7 (dvd_of_dvd_mul_right_of hdecx h)
      have hA : Nat.Coprime (13 ^ e * 13183) (2 ^ a * 3 ^ c * C') :=
        Nat.Coprime.mul_left (h13tail.pow_left e) h13183tail
      have h7tail : Nat.Coprime 7 (2 ^ a * 3 ^ c * C') :=
        coprime_mul_right
          (coprime_mul_right
            ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
              (by norm_num : ¬ (7 : ℕ) ∣ 2) |>.pow_right a)
            ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
              (by norm_num : ¬ (7 : ℕ) ∣ 3) |>.pow_right c))
          ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7C')
      have hB : Nat.Coprime (7 * 13 ^ (e + 3)) (2 ^ a * 3 ^ c * C') :=
        Nat.Coprime.mul_left h7tail (h13tail.pow_left (e + 3))
      have hne : 13 ^ e * 13183 ≠ 7 * 13 ^ (e + 3) := by
        intro h
        have hp : 0 < (13 : ℕ) ^ e := pow_pos (by norm_num) e
        have hrb : 7 * 13 ^ (e + 3) = 13 ^ e * 15379 := by rw [pow_add]; ring
        rw [hrb] at h
        have h2 : 13183 = 15379 := Nat.eq_of_mul_eq_mul_left hp h
        norm_num at h2
      exact Or.inr (core_swap x hx (13 ^ e * 13183) (7 * 13 ^ (e + 3))
        (2 ^ a * 3 ^ c * C') hdecK1 (K1core7 e (Nat.le_trans (by decide : (1 : ℕ) ≤ 4) he4)) hA hB hne)
  · -- k = 0
    have h13183C : ¬ 13183 ∣ C := by
      intro h; exact hk1 (dvd_of_dvd_mul_right_of hdec h)
    by_cases h3 : 3 ^ 1 ∣ x
    · by_cases h9 : 3 ^ 2 ∣ x
      · by_cases h27 : 3 ^ 3 ∣ x
        · by_cases h81 : 3 ^ 4 ∣ x
          · -- c ≥ 4: e-split
            by_cases h135 : 13 ^ 5 ∣ x
            · by_cases h136 : 13 ^ 6 ∣ x
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨Or.inl h136, Or.inr h81, h13183C⟩))))  -- R5 (e≥6)
              · have he5 : e = 5 := by
                  have h5 : 5 ≤ e := (padicValNat_dvd_iff_le (p := 13) hx0).mp h135
                  have h6 : ¬ (6 ≤ e) :=
                    (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h136
                  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h6)) h5
                subst he5
                by_cases h342 : 342733 ∣ x
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨Or.inr ⟨h135, h342⟩, Or.inr h81, h13183C⟩))))  -- R5
                · -- C4e5 partner
                  have h342C : ¬ 342733 ∣ C := by
                    intro h; exact h342 (dvd_of_dvd_mul_right_of hdec h)
                  have hdec' : x = (2 ^ a * 3 ^ c * 13 ^ 5) * C := by rw [hdec]
                  have hphi : Nat.totient (2 ^ a * 3 ^ c * 13 ^ 5)
                      = Nat.totient (2 ^ a * 3 ^ c * 342733) := by
                    have hc13 : Nat.Coprime (2 ^ a * 3 ^ c) (13 ^ 5) :=
                      coprime_2313 hC2 hC3 hC13
                    have hc342 : Nat.Coprime (2 ^ a * 3 ^ c) 342733 :=
                      coprime_mul_right
                        (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                        (cop_pow (by norm_num : Nat.Prime 3) hC3 c)
                    rw [Nat.totient_mul hc13, Nat.totient_mul hc342, phi135, phi342733]
                  have hA : Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ 5) C :=
                    coprime_2313 hC2 hC3 hC13
                  have hB : Nat.Coprime (2 ^ a * 3 ^ c * 342733) C :=
                    Nat.Coprime.mul_left
                      (Nat.Coprime.mul_left
                        (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                        (cop_pow (by norm_num : Nat.Prime 3) hC3 c))
                      (prime342733.coprime_iff_not_dvd.mpr h342C)
                  have hne : 2 ^ a * 3 ^ c * 13 ^ 5 ≠ 2 ^ a * 3 ^ c * 342733 := by
                    intro h
                    have hp : 0 < 2 ^ a * 3 ^ c := by positivity
                    have h2 : 13 ^ 5 = 342733 := Nat.eq_of_mul_eq_mul_left hp h
                    norm_num at h2
                  exact Or.inr (core_swap x hx (2 ^ a * 3 ^ c * 13 ^ 5)
                    (2 ^ a * 3 ^ c * 342733) C hdec' hphi hA hB hne)
            · have he4' : e = 4 := by
                have h5 : ¬ (5 ≤ e) :=
                  (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h135
                exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h5)) he4
              subst he4'
              -- C4e4 partner: A = 2^a*3^c*13^4, B = 2^(a+1)*3^c*13183, tail = C
              have hdec' : x = (2 ^ a * 3 ^ c * 13 ^ 4) * C := by rw [hdec]
              have hphi : Nat.totient (2 ^ a * 3 ^ c * 13 ^ 4)
                  = Nat.totient (2 ^ (a + 1) * 3 ^ c * 13183) := by
                have hc2_3c : Nat.Coprime (2 ^ a) (3 ^ c) :=
                  ((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right c
                have hc2_134 : Nat.Coprime (2 ^ a) (13 ^ 4) :=
                  ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 4
                have hc21_3c : Nat.Coprime (2 ^ (a + 1)) (3 ^ c) :=
                  ((by norm_num : Nat.Coprime 2 3).pow_left (a + 1)).pow_right c
                have hc21_13183 : Nat.Coprime (2 ^ (a + 1)) 13183 :=
                  (by norm_num : Nat.Coprime 2 13183).pow_left (a + 1)
                have hcA : Nat.Coprime (2 ^ a * 3 ^ c) (13 ^ 4) :=
                  Nat.Coprime.mul_left hc2_3c hc2_134
                have hcB : Nat.Coprime (2 ^ (a + 1) * 3 ^ c) 13183 :=
                  Nat.Coprime.mul_left hc21_3c hc21_13183
                rw [Nat.totient_mul hcA, Nat.totient_mul hcB,
                  Nat.totient_mul hc2_3c, Nat.totient_mul hc21_3c,
                  hp2 a (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2),
                    hp2 (a + 1) (Nat.succ_le_succ (Nat.zero_le a)), phi134, phi13183]
                have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
                  have h : a - 1 + 1 = a :=
                    Nat.sub_add_cancel (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2)
                  calc 2 ^ a = 2 ^ (a - 1 + 1) := by rw [h]
                    _ = 2 * 2 ^ (a - 1) := by rw [pow_succ']
                    _ = 2 ^ (a - 1) * 2 := by ring
                rw [h2a]
                ring
              have hA : Nat.Coprime (2 ^ a * 3 ^ c * 13 ^ 4) C :=
                coprime_2313 hC2 hC3 hC13
              have hB : Nat.Coprime (2 ^ (a + 1) * 3 ^ c * 13183) C :=
                Nat.Coprime.mul_left
                  (Nat.Coprime.mul_left
                    ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hC2 |>.pow_right (a + 1))
                    (cop_pow (by norm_num : Nat.Prime 3) hC3 c))
                  (prime13183.coprime_iff_not_dvd.mpr h13183C)
              have hne : 2 ^ a * 3 ^ c * 13 ^ 4 ≠ 2 ^ (a + 1) * 3 ^ c * 13183 := by
                intro h
                have hp : 0 < 2 ^ a * 3 ^ c := by positivity
                have hR : 2 ^ (a + 1) * 3 ^ c * 13183 = (2 ^ a * 3 ^ c) * 26366 := by
                  have : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ']; ring
                  rw [this]; ring
                rw [hR] at h
                have h2 : 13 ^ 4 = 26366 := Nat.eq_of_mul_eq_mul_left hp h
                norm_num at h2
              exact Or.inr (core_swap x hx (2 ^ a * 3 ^ c * 13 ^ 4)
                (2 ^ (a + 1) * 3 ^ c * 13183) C hdec' hphi hA hB hne)
          · -- c = 3
            have hc3 : c = 3 := by
              have h3' : 3 ≤ c := (padicValNat_dvd_iff_le (p := 3) hx0).mp h27
              have h4' : ¬ (4 ≤ c) :=
                (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h81
              exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h4')) h3'
            subst hc3
            by_cases h19 : 19 ∣ x
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h27, h81, h19⟩))))  -- R4
            · -- C3 partner: A = 2^a*3^3*13^e, B = 2^a*19*13^e, tail = C
              have h19C : ¬ 19 ∣ C := by
                intro h; exact h19 (dvd_of_dvd_mul_right_of hdec h)
              have hdec' : x = (2 ^ a * 3 ^ 3 * 13 ^ e) * C := by rw [hdec]
              have hphi : Nat.totient (2 ^ a * 3 ^ 3 * 13 ^ e)
                  = Nat.totient (2 ^ a * 19 * 13 ^ e) := by
                have h27 : Nat.totient (3 ^ 3) = 18 := phi27
                have hc1 : Nat.Coprime (2 ^ a * 3 ^ 3) (13 ^ e) :=
                  Nat.Coprime.mul_left
                    (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                    (cop_pow (by norm_num : Nat.Prime 3) hC3 3)
                have hc2 : Nat.Coprime (2 ^ a * 19) (13 ^ e) :=
                  Nat.Coprime.mul_left
                    (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                    ((by norm_num : Nat.Prime 19).coprime_iff_not_dvd.mpr
                      (by norm_num : ¬ (19 : ℕ) ∣ 13 ^ e) |>.pow_right e)
                have hc3' : Nat.Coprime (2 ^ a) (3 ^ 3) :=
                  ((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right 3
                have hc4 : Nat.Coprime (2 ^ a) 19 :=
                  (by norm_num : Nat.Coprime 2 19).pow_left a
                rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
                  Nat.totient_mul hc3', Nat.totient_mul hc4, h27, phi19]
              have hA : Nat.Coprime (2 ^ a * 3 ^ 3 * 13 ^ e) C :=
                coprime_2313 hC2 hC3 hC13
              have hB : Nat.Coprime (2 ^ a * 19 * 13 ^ e) C :=
                Nat.Coprime.mul_left
                  (Nat.Coprime.mul_left
                    (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                    (cop_pow (by norm_num : Nat.Prime 19) h19C e))
                  (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
              have hne : 2 ^ a * 3 ^ 3 * 13 ^ e ≠ 2 ^ a * 19 * 13 ^ e := by
                intro h
                have h13 : 0 < 13 ^ e := by positivity
                have h2a : 0 < 2 ^ a := by positivity
                have s1 : 2 ^ a * 3 ^ 3 = 2 ^ a * 19 :=
                  Nat.eq_of_mul_eq_mul_right h13 h
                have s2 : 3 ^ 3 = 19 := Nat.eq_of_mul_eq_mul_left h2a s1
                norm_num at s2
              exact Or.inr (core_swap x hx (2 ^ a * 3 ^ 3 * 13 ^ e) (2 ^ a * 19 * 13 ^ e) C
                hdec' hphi hA hB hne)
        · -- c = 2
          have hc2 : c = 2 := by
            have h2' : 2 ≤ c := (padicValNat_dvd_iff_le (p := 3) hx0).mp h9
            have h3' : ¬ (3 ≤ c) :=
              (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h27
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h3')) h2'
          subst hc2
          by_cases h7 : 7 ∣ x
          · by_cases h49 : 7 ^ 2 ∣ x
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h9, h27, h7, Or.inl h49⟩)))  -- R3
            · by_cases h37 : 37 ∣ x
              · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h9, h27, h7, Or.inr h37⟩)))  -- R3
              · -- 63↔37 partner (c=2, 7||x, 37-free, k=0)
                have h49n : ¬ 7 ^ 2 ∣ x := h49
                have h37n : ¬ 37 ∣ x := h37
                have h7C : 7 ∣ C := by
                  have hdec' : 7 ∣ 2 ^ a * 3 ^ 2 * 13 ^ e * C := by rw [← hdec]; exact h7
                  have hcop : Nat.Coprime 7 (2 ^ a * 3 ^ 2 * 13 ^ e) :=
                    coprime_mul_right
                      (coprime_mul_right
                        ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                          (by norm_num : ¬ (7 : ℕ) ∣ 2) |>.pow_right a)
                        ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                          (by norm_num : ¬ (7 : ℕ) ∣ 3) |>.pow_right 2))
                      ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                        (by norm_num : ¬ (7 : ℕ) ∣ 13) |>.pow_right e)
                  exact hcop.dvd_of_dvd_mul_left hdec'
                obtain ⟨D, hD⟩ := h7C  -- C = 7 * D
                have hD7 : ¬ 7 ∣ D := by
                  intro h
                  have h49C : 7 ^ 2 ∣ C := by
                    obtain ⟨u, hu⟩ := h
                    use u; rw [hD, hu]; ring
                  have h49x : 7 ^ 2 ∣ x := by
                    obtain ⟨v, hv⟩ := h49C
                    use 2 ^ a * 3 ^ 2 * 13 ^ e * v
                    rw [hdec, hv]; ring
                  exact h49n h49x
                have hD2 : ¬ 2 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have hD3 : ¬ 3 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have hD13 : ¬ 13 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have h37C : ¬ 37 ∣ C := by
                  intro h; exact h37n (dvd_of_dvd_mul_right_of hdec h)
                have h37D : ¬ 37 ∣ D := not_dvd_of_mul_left (by rwa [← hD])
                have hdec' : x = (2 ^ a * 63 * 13 ^ e) * D := by
                  rw [hdec, hD]; ring
                have hphi : Nat.totient (2 ^ a * 63 * 13 ^ e)
                    = Nat.totient (2 ^ a * 37 * 13 ^ e) := by
                  have hc2_63 : Nat.Coprime (2 ^ a) 63 :=
                    (by norm_num : Nat.Coprime 2 63).pow_left a
                  have hc2_37 : Nat.Coprime (2 ^ a) 37 :=
                    (by norm_num : Nat.Coprime 2 37).pow_left a
                  have hc2_13 : Nat.Coprime (2 ^ a) (13 ^ e) :=
                    ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right e
                  have hc63_13 : Nat.Coprime 63 (13 ^ e) :=
                    (by norm_num : Nat.Coprime 63 13).pow_right e
                  have hc37_13 : Nat.Coprime 37 (13 ^ e) :=
                    (by norm_num : Nat.Coprime 37 13).pow_right e
                  have hcA : Nat.Coprime (2 ^ a * 63) (13 ^ e) :=
                    Nat.Coprime.mul_left hc2_63 hc63_13
                  have hcB : Nat.Coprime (2 ^ a * 37) (13 ^ e) :=
                    Nat.Coprime.mul_left hc2_37 hc37_13
                  rw [Nat.totient_mul hcA, Nat.totient_mul hcB,
                    Nat.totient_mul hc2_63, Nat.totient_mul hc2_37, phi63, phi37]
                have hA : Nat.Coprime (2 ^ a * 63 * 13 ^ e) D := by
                  have h2 : Nat.Coprime (2 ^ a) D :=
                    cop_pow (by norm_num : Nat.Prime 2) hD2 a
                  have h63 : Nat.Coprime 63 D := by
                    have h3 : Nat.Coprime (3 ^ 2) D :=
                      cop_pow (by norm_num : Nat.Prime 3) hD3 2
                    have h7 : Nat.Coprime 7 D :=
                      (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr hD7
                    have : Nat.Coprime (3 ^ 2 * 7) D := Nat.Coprime.mul_left h3 h7
                    simpa [show (63 : ℕ) = 3 ^ 2 * 7 by norm_num] using this
                  have h13 : Nat.Coprime (13 ^ e) D :=
                    cop_pow (by norm_num : Nat.Prime 13) hD13 e
                  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left h2 h63) h13
                have hB : Nat.Coprime (2 ^ a * 37 * 13 ^ e) D :=
                  Nat.Coprime.mul_left
                    (Nat.Coprime.mul_left
                      (cop_pow (by norm_num : Nat.Prime 2) hD2 a)
                      (cop_pow (by norm_num : Nat.Prime 37) h37D e))
                    (cop_pow (by norm_num : Nat.Prime 13) hD13 e)
                have hne : 2 ^ a * 63 * 13 ^ e ≠ 2 ^ a * 37 * 13 ^ e := by
                  intro h
                  have h13 : 0 < 13 ^ e := by positivity
                  have h2a : 0 < 2 ^ a := by positivity
                  have s1 : 2 ^ a * 63 = 2 ^ a * 37 :=
                    Nat.eq_of_mul_eq_mul_right h13 h
                  have s2 : 63 = 37 := Nat.eq_of_mul_eq_mul_left h2a s1
                  norm_num at s2
                exact Or.inr (core_swap x hx (2 ^ a * 63 * 13 ^ e) (2 ^ a * 37 * 13 ^ e) D
                  hdec' hphi hA hB hne)
          · -- C2 partner (c=2, 7-free)
            have h7C : ¬ 7 ∣ C := by
              intro h; exact h7 (dvd_of_dvd_mul_right_of hdec h)
            have hdec' : x = (2 ^ a * 3 ^ 2 * 13 ^ e) * C := by rw [hdec]
            have hphi : Nat.totient (2 ^ a * 3 ^ 2 * 13 ^ e)
                = Nat.totient (2 ^ a * 7 * 13 ^ e) := by
              have h9 : Nat.totient (3 ^ 2) = 6 := phi9
              have hc1 : Nat.Coprime (2 ^ a * 3 ^ 2) (13 ^ e) :=
                Nat.Coprime.mul_left
                  (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                  (cop_pow (by norm_num : Nat.Prime 3) hC3 2)
              have hc2 : Nat.Coprime (2 ^ a * 7) (13 ^ e) :=
                Nat.Coprime.mul_left
                  (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                  ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
                    (by norm_num : ¬ (7 : ℕ) ∣ 13 ^ e) |>.pow_right e)
              have hc3 : Nat.Coprime (2 ^ a) (3 ^ 2) :=
                ((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right 2
              have hc4 : Nat.Coprime (2 ^ a) 7 :=
                (by norm_num : Nat.Coprime 2 7).pow_left a
              rw [Nat.totient_mul hc1, Nat.totient_mul hc2,
                Nat.totient_mul hc3, Nat.totient_mul hc4, h9, phi7]
            have hA : Nat.Coprime (2 ^ a * 3 ^ 2 * 13 ^ e) C :=
              coprime_2313 hC2 hC3 hC13
            have hB : Nat.Coprime (2 ^ a * 7 * 13 ^ e) C :=
              Nat.Coprime.mul_left
                (Nat.Coprime.mul_left
                  (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                  (cop_pow (by norm_num : Nat.Prime 7) h7C e))
                (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
            have hne : 2 ^ a * 3 ^ 2 * 13 ^ e ≠ 2 ^ a * 7 * 13 ^ e := by
              intro h
              have h13 : 0 < 13 ^ e := by positivity
              have h2a : 0 < 2 ^ a := by positivity
              have s1 : 2 ^ a * 3 ^ 2 = 2 ^ a * 7 :=
                Nat.eq_of_mul_eq_mul_right h13 h
              have s2 : 3 ^ 2 = 7 := Nat.eq_of_mul_eq_mul_left h2a s1
              norm_num at s2
            exact Or.inr (core_swap x hx (2 ^ a * 3 ^ 2 * 13 ^ e) (2 ^ a * 7 * 13 ^ e) C
              hdec' hphi hA hB hne)
      · -- c = 1: C1 partner (3-freeze), A = 2^a*3*13^e, B = 2^(a+1)*13^e, tail = C
        have hc1 : c = 1 := by
          have h1' : 1 ≤ c := (padicValNat_dvd_iff_le (p := 3) hx0).mp h3
          have h2' : ¬ (2 ≤ c) :=
            (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h9
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h2')) h1'
        subst hc1
        have hdec' : x = (2 ^ a * 3 * 13 ^ e) * C := by rw [hdec]; ring
        have hphi : Nat.totient (2 ^ a * 3 * 13 ^ e)
            = Nat.totient (2 ^ (a + 1) * 13 ^ e) := by
          have hc23 : Nat.Coprime (2 ^ a) 3 := (by norm_num : Nat.Coprime 2 3).pow_left a
          have hc2_13 : Nat.Coprime (2 ^ a) (13 ^ e) :=
            ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right e
          have hc21_13 : Nat.Coprime (2 ^ (a + 1)) (13 ^ e) :=
            ((by norm_num : Nat.Coprime 2 13).pow_left (a + 1)).pow_right e
          have hc23_13 : Nat.Coprime (2 ^ a * 3) (13 ^ e) :=
            Nat.Coprime.mul_left hc23 hc2_13
          rw [Nat.totient_mul hc23_13, Nat.totient_mul hc21_13,
            Nat.totient_mul hc23,
            hp2 a (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2),
            hp2 (a + 1) (Nat.succ_le_succ (Nat.zero_le a)),
            phi3, pow2_shift a (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) ha2)]
        have hA : Nat.Coprime (2 ^ a * 3 * 13 ^ e) C :=
          Nat.Coprime.mul_left
            (Nat.Coprime.mul_left
              (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
              (cop_pow (by norm_num : Nat.Prime 3) hC3 1))
            (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
        have hB : Nat.Coprime (2 ^ (a + 1) * 13 ^ e) C :=
          Nat.Coprime.mul_left
            ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hC2 |>.pow_right (a + 1))
            (cop_pow (by norm_num : Nat.Prime 13) hC13 e)
        have hne : 2 ^ a * 3 * 13 ^ e ≠ 2 ^ (a + 1) * 13 ^ e := by
          intro h
          have hp : 0 < 13 ^ e := by positivity
          have h2a : 0 < 2 ^ a := by positivity
          have s1 : 2 ^ a * 3 = 2 ^ (a + 1) := Nat.eq_of_mul_eq_mul_right hp h
          have : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ']; ring
          rw [this] at s1
          have s2 : 3 = 2 := Nat.eq_of_mul_eq_mul_left h2a s1
          norm_num at s2
        exact Or.inr (core_swap x hx (2 ^ a * 3 * 13 ^ e) (2 ^ (a + 1) * 13 ^ e) C
          hdec' hphi hA hB hne)
    · -- c = 0
      have hc0 : c = 0 := by
        have h1' : ¬ (1 ≤ c) :=
          (padicValNat_dvd_iff_le (p := 3) hx0).not.mp h3
        exact Nat.lt_one_iff.mp (Nat.not_le.mp h1')
      subst hc0
      by_cases h135 : 13 ^ 5 ∣ x
      · by_cases h136 : 13 ^ 6 ∣ x
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl h136, Or.inl h3, h13183C⟩))))  -- R5 (e≥6, ¬3)
        · have he5 : e = 5 := by
            have h5 : 5 ≤ e := (padicValNat_dvd_iff_le (p := 13) hx0).mp h135
            have h6 : ¬ (6 ≤ e) :=
              (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h136
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h6)) h5
          subst he5
          by_cases h342 : 342733 ∣ x
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨Or.inr ⟨h135, h342⟩, Or.inl h3, h13183C⟩))))  -- R5
          · -- C0e5 partner
            have h342C : ¬ 342733 ∣ C := by
              intro h; exact h342 (dvd_of_dvd_mul_right_of hdec h)
            have hdec' : x = (2 ^ a * 13 ^ 5) * C := by rw [hdec]; ring
            have hphi : Nat.totient (2 ^ a * 13 ^ 5) = Nat.totient (2 ^ a * 342733) := by
              have hc : Nat.Coprime (2 ^ a) (13 ^ 5) :=
                ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 5
              have hc' : Nat.Coprime (2 ^ a) 342733 :=
                (by norm_num : Nat.Coprime 2 342733).pow_left a
              rw [Nat.totient_mul hc, Nat.totient_mul hc', phi135, phi342733]
            have hA : Nat.Coprime (2 ^ a * 13 ^ 5) C :=
              Nat.Coprime.mul_left
                (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                (cop_pow (by norm_num : Nat.Prime 13) hC13 5)
            have hB : Nat.Coprime (2 ^ a * 342733) C :=
              Nat.Coprime.mul_left
                (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
                (prime342733.coprime_iff_not_dvd.mpr h342C)
            have hne : 2 ^ a * 13 ^ 5 ≠ 2 ^ a * 342733 := by
              intro h
              have hp : 0 < 2 ^ a := by positivity
              have h2 : 13 ^ 5 = 342733 := Nat.eq_of_mul_eq_mul_left hp h
              norm_num at h2
            exact Or.inr (core_swap x hx (2 ^ a * 13 ^ 5) (2 ^ a * 342733) C
              hdec' hphi hA hB hne)
      · have he4' : e = 4 := by
          have h5 : ¬ (5 ≤ e) :=
            (padicValNat_dvd_iff_le (p := 13) hx0).not.mp h135
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.not_le.mp h5)) he4
        subst he4'
        -- C0e4 partner
        have hdec' : x = (2 ^ a * 13 ^ 4) * C := by rw [hdec]; ring
        have hphi : Nat.totient (2 ^ a * 13 ^ 4) = Nat.totient (2 ^ a * (3 * 13183)) := by
          have hc : Nat.Coprime (2 ^ a) (13 ^ 4) :=
            ((by norm_num : Nat.Coprime 2 13).pow_left a).pow_right 4
          have hc' : Nat.Coprime (2 ^ a) (3 * 13183) :=
            coprime_mul_right
              ((by norm_num : Nat.Coprime 2 3).pow_left a)
              ((by norm_num : Nat.Coprime 2 13183).pow_left a)
          rw [Nat.totient_mul hc, Nat.totient_mul hc', phi134, phi3times13183]
        have hA : Nat.Coprime (2 ^ a * 13 ^ 4) C :=
          Nat.Coprime.mul_left
            (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
            (cop_pow (by norm_num : Nat.Prime 13) hC13 4)
        have hB : Nat.Coprime (2 ^ a * (3 * 13183)) C :=
          Nat.Coprime.mul_left
            (cop_pow (by norm_num : Nat.Prime 2) hC2 a)
            (coprime_mul_right
              ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hC3)
              (prime13183.coprime_iff_not_dvd.mpr h13183C))
        have hne : 2 ^ a * 13 ^ 4 ≠ 2 ^ a * (3 * 13183) := by
          intro h
          have hp : 0 < 2 ^ a := by positivity
          have h2 : 13 ^ 4 = 3 * 13183 := Nat.eq_of_mul_eq_mul_left hp h
          norm_num at h2
        exact Or.inr (core_swap x hx (2 ^ a * 13 ^ 4) (2 ^ a * (3 * 13183)) C
          hdec' hphi hA hB hne)

lemma phi2 : Nat.totient 2 = 1 := by decide

/-- The doubling swap: 13^4 | x with ¬4 | x (v2(x) ≤ 1) always has a
partner, via phi(2n) = phi(n) for odd n. -/
lemma doubling_partner (x : ℕ) (hx : 0 < x) (h4n : ¬ 4 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_cases h2 : 2 ∣ x
  · obtain ⟨m, hm⟩ := h2  -- x = 2 * m
    use m
    have hm1 : 0 < m := by
      by_contra h
      have h0 : m = 0 := by omega
      have : x = 0 := by rw [hm, h0]; ring
      omega
    have hm_odd : ¬ 2 ∣ m := by
      intro h
      obtain ⟨u, hu⟩ := h
      exact h4n (by use u; rw [hm, hu]; ring)
    have hcop : Nat.Coprime 2 m :=
      (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hm_odd
    refine ⟨hm1, ?_, ?_⟩
    · intro h; rw [hm] at h; have h0 : m = 0 := by omega; omega
    · rw [hm, Nat.totient_mul hcop, phi2]; exact (Nat.one_mul _).symm
  · use 2 * x
    have hcop : Nat.Coprime 2 x :=
      (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2
    refine ⟨by positivity, ?_, ?_⟩
    · intro h; omega
    · rw [Nat.totient_mul hcop, phi2]; exact (Nat.one_mul _).symm

/-- HthirteenDeep7p: the nine-disjunct stub with the 13^4-world collapsed
into (13^4 | x, 4 | x, resid134 x). -/
def HthirteenDeep7p : Prop :=
  ∀ x : ℕ, 0 < x →
    (13 ^ 4 ∣ x ∧ 4 ∣ x ∧ resid134 x
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ^ 2 ∣ x ∧ 342733 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 342733 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 1873 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 1873 ∣ x ∧ 4 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ∣ x ∧ ¬ 157 ∣ x
       ∧ 4 ∣ x ∧ ¬ 8 ∣ x ∧ 3 ∣ x ∧ 27 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ 3 ∣ x ∧ ¬ 157 ∣ x ∧ 4 ∣ x ∧ 7 ∣ x ∧ (¬ 8 ∣ x ∨ ¬ 9 ∣ x)) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem shrink14 (h : HthirteenDeep7p) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R13.HthirteenDeep7 := by
  intro x hx hd
  rcases hd with h134 | h24337 | h157sq | hc4 | hc5 | hc6 | hc7 | hc8 | hc9
  · -- D1: 13^4 | x. Split on 4 | x.
    by_cases h4 : 4 ∣ x
    · rcases deep134_split x hx h4 h134 with hres | hy
      · exact h x hx (Or.inl ⟨h134, h4, hres⟩)
      · exact hy
    · exact doubling_partner x hx h4
  · exact h x hx (Or.inr (Or.inl h24337))
  · exact h x hx (Or.inr (Or.inr (Or.inl h157sq)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl hc4))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5)))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl hc7)))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl hc8))))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr hc9))))))))

theorem main14 : HthirteenDeep7p →
    OMA.R_oeis_a014197_R1_H2_R1_H2_R3.Hdeep →
    OMA.R_oeis_a014197_R1_H2_R1.H2 :=
  fun h7p hdeep =>
    OMA.R_oeis_a014197_R1_H2_R1_H2_R13.main13 (shrink14 h7p) hdeep

