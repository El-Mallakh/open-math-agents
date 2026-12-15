import Mathlib

namespace T270Feedback

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- padicValNat 2 is additive over finite products of nonzero factors
(Finset induction - Mathlib has no padicValNat.prod). -/
lemma padicValNat_finset_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  classical
  revert hf
  refine Finset.induction_on s ?base ?step
  · intro _
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact padicValNat_one_right 2
  · intro a s ha ih hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-- The first 100 primes >= 7 (7 .. 563). t265: extended from the first 49
(7 .. 239) so the greedy table G and the product bounds prod_ge_G /
prod_ge_P reach k <= 100 - the G 93 threshold of the q >= 239 world. -/
def primeList100 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
   433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563]


@[simp] lemma primeList100_length : primeList100.length = 100 := by rfl


lemma pairwise_getElem_lt : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi < l[j]'hj := by
  intro l
  induction l with
  | nil =>
      intro hp i j hi hj hij
      exact absurd hi (by simp)
  | cons a l ih =>
      intro hp i j hi hj hij
      simp only [List.length_cons] at hi hj
      have hhead : ∀ b ∈ l, a < b := (List.pairwise_cons.mp hp).1
      have hptail : l.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      rcases i with _ | i'
      · rcases j with _ | j'
        · omega
        · have hget : (a :: l)[j' + 1] = l[j']'(by omega) :=
            List.getElem_cons_succ a l j' (by simp only [List.length_cons]; omega)
          rw [hget]
          exact hhead (l[j']'(by omega)) (List.getElem_mem (by omega))
      · rcases j with _ | j''
        · omega
        · have h1 : (a :: l)[i' + 1] = l[i']'(by omega) :=
            List.getElem_cons_succ a l i' (by simp only [List.length_cons]; omega)
          have h2 : (a :: l)[j'' + 1] = l[j'']'(by omega) :=
            List.getElem_cons_succ a l j'' (by simp only [List.length_cons]; omega)
          rw [h1, h2]
          exact ih hptail i' j'' (by omega) (by omega) (by omega)

set_option maxRecDepth 200000 in
lemma gap_not_prime (i : ℕ) (hi : i < 99) (q : ℕ)
    (h1 : primeList100.getD i 0 < q)
    (h2 : q < primeList100.getD (i + 1) 0) : ¬ Nat.Prime q := by
  have hc : ∀ x ∈ Finset.Ico (primeList100.getD i 0 + 1)
      (primeList100.getD (i + 1) 0), ¬ Nat.Prime x := by
    interval_cases i <;> decide
  exact hc q (Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt h1, h2⟩)

lemma take_succ' (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a l ih =>
      match k with
      | 0 => simp
      | j + 1 =>
          have hj : j < l.length := by simpa using hk
          have h1 : (a :: l).take (j + 2) = a :: l.take (j + 1) := by simp
          have h2 : (a :: l).take (j + 1) = a :: l.take j := by simp
          have h3 : (a :: l)[j + 1] = l[j]'(by omega) :=
            List.getElem_cons_succ a l j (by simpa using hk)
          rw [h1, h2, h3, ih j hj, ← List.cons_append]

lemma take_succ'_getD (k : ℕ) (hk : k < 100) :
    primeList100.take (k + 1) = primeList100.take k ++ [primeList100.getD k 0] := by
  rw [take_succ' primeList100 k (by rw [primeList100_length]; exact hk),
    ← List.getD_eq_getElem primeList100 0 (by rw [primeList100_length]; exact hk)]


lemma mem_take_iff : ∀ (k : ℕ), k ≤ 100 → ∀ (q : ℕ),
    q ∈ primeList100.take k ↔ ∃ j ∈ Finset.range k, primeList100.getD j 0 = q := by
  intro k
  induction k with
  | zero =>
      intro hk q
      simp
  | succ k ih =>
      intro hk q
      have ht : primeList100.take (k + 1)
          = primeList100.take k ++ [primeList100.getD k 0] :=
        take_succ'_getD k (by omega)
      rw [ht, List.mem_append, List.mem_singleton, ih (by omega) q]
      constructor
      · intro h
        rcases h with h | h
        · obtain ⟨j, hj, hjq⟩ := h
          exact ⟨j, Finset.mem_range.mpr (by
            have : j < k := Finset.mem_range.mp hj
            omega), hjq⟩
        · exact ⟨k, Finset.mem_range.mpr (by omega), h.symm⟩
      · intro h
        obtain ⟨j, hj, hjq⟩ := h
        have hjk : j < k ∨ j = k := by
          have : j < k + 1 := Finset.mem_range.mp hj
          omega
        rcases hjk with h | h
        · exact Or.inl ⟨j, Finset.mem_range.mpr (by omega), hjq⟩
        · exact Or.inr (by rw [h] at hjq; exact hjq.symm)

lemma primeList100_pairwise : primeList100.Pairwise (· < ·) := by decide


lemma primeList100_ge7 : ∀ q ∈ primeList100, 7 ≤ q := by decide


lemma primeList100_lt (i j : ℕ) (hi : i < 100) (hj : j < 100) (hij : i < j) :
    primeList100[i]'(by simp only [primeList100_length]; omega)
      < primeList100[j]'(by simp only [primeList100_length]; omega) :=
  pairwise_getElem_lt primeList100 primeList100_pairwise i j
    (by rw [primeList100_length]; exact hi)
    (by rw [primeList100_length]; exact hj) hij


lemma primeList100_getD_lt (i j : ℕ) (hi : i < 100) (hj : j < 100) (hij : i < j) :
    primeList100.getD i 0 < primeList100.getD j 0 := by
  have hb1 : primeList100.getD i 0
      = primeList100[i]'(by simp only [primeList100_length]; omega) :=
    List.getD_eq_getElem primeList100 0 (by simp only [primeList100_length]; omega)
  have hb2 : primeList100.getD j 0
      = primeList100[j]'(by simp only [primeList100_length]; omega) :=
    List.getD_eq_getElem primeList100 0 (by simp only [primeList100_length]; omega)
  rw [hb1, hb2]
  exact primeList100_lt i j hi hj hij


lemma getD_ge7 (i : ℕ) (hi : i < 100) : 7 ≤ primeList100.getD i 0 := by
  rcases i with _ | i'
  · exact le_rfl
  · have h0 : (7 : ℕ) = primeList100.getD 0 0 := by rfl
    rw [h0]
    exact le_of_lt (primeList100_getD_lt 0 (i' + 1) (by omega) (by omega) (by omega))


lemma list_minimal : ∀ (i : ℕ), i < 100 → ∀ (q : ℕ), 7 ≤ q → Nat.Prime q →
    q < primeList100.getD i 0 → q ∈ primeList100.take i := by
  intro i
  induction i with
  | zero =>
      intro hi q hq7 hq h
      have h7 : primeList100.getD 0 0 = (7 : ℕ) := by rfl
      rw [h7] at h
      omega
  | succ i ih =>
      intro hi q hq7 hq h
      have hi' : i < 100 := by omega
      have ht : primeList100.take (i + 1)
          = primeList100.take i ++ [primeList100.getD i 0] :=
        take_succ'_getD i (by omega)
      rcases Nat.lt_trichotomy q (primeList100.getD i 0) with hlt | heq | hgt
      · have := ih hi' q hq7 hq hlt
        rw [ht]
        exact List.mem_append.mpr (Or.inl this)
      · rw [ht, List.mem_append, List.mem_singleton]
        exact Or.inr heq
      · rw [ht, List.mem_append, List.mem_singleton]
        exact absurd hq (gap_not_prime i (by omega) q hgt h)


lemma notMem_take_self (k : ℕ) (hk : k < 100) :
    primeList100.getD k 0 ∉ primeList100.take k := by
  intro h
  rw [mem_take_iff k (by omega)] at h
  obtain ⟨j, hj, hjq⟩ := h
  have hjk : j < k := Finset.mem_range.mp hj
  have hlt : primeList100.getD j 0 < primeList100.getD k 0 :=
    primeList100_getD_lt j k (by omega) (by omega) hjk
  rw [hjq] at hlt
  exact lt_irrefl _ hlt


lemma card_take_toFinset : ∀ (k : ℕ), k ≤ 100 → (primeList100.take k).toFinset.card = k := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
      intro hk
      have ht : primeList100.take (k + 1)
          = primeList100.take k ++ [primeList100.getD k 0] :=
        take_succ'_getD k (by omega)
      have hext : (primeList100.take k ++ [primeList100.getD k 0]).toFinset
          = insert (primeList100.getD k 0) (primeList100.take k).toFinset := by
        ext y
        simp [List.mem_toFinset]
      rw [ht, hext, Finset.card_insert_of_notMem, ih (by omega)]
      intro h
      exact notMem_take_self k (by omega) (List.mem_toFinset.mp h)


/-- t266: THE MOD-3 TRICHOTOMY of the core. q*m + 1 = 3*phi(m)*(q-1) forces
    3 | q*m+1, and q, m are both nonzero mod 3 (q >= 239 is prime; 3 !| m),
    so q*m = 2 [MOD 3] pins exactly one of:
      (a) q = 1 [MOD 3], m = 2 [MOD 3], and then 9 | q*m+1 (3 | q-1);
      (b) q = 2 [MOD 3], m = 1 [MOD 3].
    (In case (b), t268: 9 | q*m+1 iff 3 | phi(m) iff some prime factor of
    m is 1 [MOD 3], and if no prime factor is 1 [MOD 3] then omega(m) is
    EVEN - kernel theorems core_caseb_rigidity / core_nine_or_even.) -/
lemma core_mod3_cases (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq3 : q % 3 ≠ 0) (hm3 : m % 3 ≠ 0) :
    (q % 3 = 1 ∧ m % 3 = 2 ∧ 9 ∣ q * m + 1) ∨ (q % 3 = 2 ∧ m % 3 = 1) := by
  have h3 : q * m % 3 = 2 := by
    have hdvd : 3 ∣ q * m + 1 := ⟨m.totient * (q - 1), by
      rw [← heq]
      ring⟩
    obtain ⟨t, ht⟩ := hdvd
    have hmod : (3 * t) % 3 = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
    omega
  have hq1 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hm1 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hmul : (q % 3) * (m % 3) % 3 = 2 := by
    rw [← Nat.mul_mod]
    exact h3
  rcases hq1 with hqa | hqa <;> rcases hm1 with hma | hma
  · exfalso
    rw [hqa, hma] at hmul
    omega
  · left
    refine ⟨hqa, hma, ?_⟩
    have hq1' : 3 ∣ q - 1 := by
      have hmod : (q - 1) % 3 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨s, hs⟩ := hq1'
    refine ⟨m.totient * s, ?_⟩
    rw [← heq, hs]
    ring
  · right
    exact ⟨hqa, hma⟩
  · exfalso
    rw [hqa, hma] at hmul
    omega


/-- t268: CASE-(b) PARITY RIGIDITY. In the q = 2 [MOD 3], m = 1 [MOD 3]
    world of core_mod3_cases: (1) 9 | q*m+1 iff 3 | phi(m) - since
    q*m+1 = 3*phi(m)*(q-1) with 3 !| q-1, v_3(q*m+1) = 1 + v_3(phi(m));
    (2) 3 | phi(m) iff some prime factor of m is 1 [MOD 3] (phi = prod
    (p-1); p = 2 [MOD 3] gives p-1 = 1 [MOD 3], so an all-2 world has
    phi = 1 [MOD 3]); (3) if no prime factor of m is 1 [MOD 3] then every
    p | m is 2 [MOD 3], so m = prod p = 2^omega(m) = 1 [MOD 3] forces
    omega(m) EVEN. -/
lemma core_caseb_rigidity (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq2 : q % 3 = 2) (hm1 : m % 3 = 1) (hm0 : m ≠ 0) (hmsq : Squarefree m) :
    (9 ∣ q * m + 1 ↔ 3 ∣ m.totient)
    ∧ (3 ∣ m.totient ↔ ∃ p ∈ m.primeFactors, p % 3 = 1)
    ∧ (¬ 3 ∣ m.totient → m.primeFactors.card % 2 = 0) := by
  have hq1 : ¬ 3 ∣ q - 1 := by
    intro h
    have hmod : (q - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    have hdiv := Nat.mod_add_div q 3
    omega
  have hnorm : 3 * m.totient * (q - 1) = 3 * (m.totient * (q - 1)) := by ring
  rw [hnorm] at heq
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := phi_eq_prod_pred m hm0 hmsq
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hmsq
  have hp0 : ∀ p ∈ m.primeFactors, p % 3 ≠ 0 := by
    intro p hp hz
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have h3m : 3 ∣ m := Nat.dvd_trans h3p (Nat.dvd_of_mem_primeFactors hp)
    have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
    omega
  have h3sub : ∀ p ∈ m.primeFactors, p % 3 = 1 → 3 ∣ p - 1 := by
    intro p hp hp1
    have hmod : (p - 1) % 3 = 0 := by
      have hdiv := Nat.mod_add_div p 3
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  constructor
  · constructor
    · intro h9
      obtain ⟨t, ht⟩ := h9
      rw [← heq] at ht
      have hcancel : m.totient * (q - 1) = 3 * t := by omega
      have hdiv : 3 ∣ m.totient * (q - 1) := ⟨t, hcancel⟩
      rcases (Nat.prime_three.dvd_mul.mp hdiv) with h3φ | h3q1
      · exact h3φ
      · exact absurd h3q1 hq1
    · intro h3φ
      obtain ⟨t, ht⟩ := h3φ
      refine ⟨t * (q - 1), ?_⟩
      rw [← heq, ht]
      ring
  · constructor
    · constructor
      · intro h3φ
        by_contra hcon
        have hne1 : ∀ p ∈ m.primeFactors, p % 3 ≠ 1 :=
          fun p hp h1 => hcon ⟨p, hp, h1⟩
        have h2 : ∀ p ∈ m.primeFactors, p % 3 = 2 := by
          intro p hp
          have hne0 := hp0 p hp
          have hne1' := hne1 p hp
          omega
        have hφ3 : m.totient % 3 = 1 := by
          rw [hphi, Finset.prod_nat_mod]
          rw [Finset.prod_congr rfl (fun p hp => show (p - 1) % 3 = 1 from by
            have := h2 p hp
            have hdiv := Nat.mod_add_div p 3
            omega)]
          rw [Finset.prod_const_one]
          norm_num
        have hnd : ¬ 3 ∣ m.totient := by
          intro h
          have : m.totient % 3 = 0 := Nat.mod_eq_zero_of_dvd h
          omega
        exact hnd h3φ
      · intro hex
        obtain ⟨p, hp, hp1⟩ := hex
        have h3p1 : 3 ∣ p - 1 := h3sub p hp hp1
        rw [hphi]
        exact Nat.dvd_trans h3p1 (Finset.dvd_prod_of_mem _ hp)
    · intro h3φ
      by_contra hodd
      have hcard1 : m.primeFactors.card % 2 = 1 := by omega
      have h2 : ∀ p ∈ m.primeFactors, p % 3 = 2 := by
        intro p hp
        have hne0 := hp0 p hp
        have hne1 : p % 3 ≠ 1 := by
          intro h1
          have h3p1 : 3 ∣ p - 1 := h3sub p hp h1
          have : 3 ∣ m.totient := by
            rw [hphi]
            exact Nat.dvd_trans h3p1 (Finset.dvd_prod_of_mem _ hp)
          exact h3φ this
        omega
      have hmpow : m % 3 = (2 : ℕ) ^ m.primeFactors.card % 3 := by
        have h1 : (∏ p ∈ m.primeFactors, p) % 3
            = (2 : ℕ) ^ m.primeFactors.card % 3 := by
          rw [Finset.prod_nat_mod,
            Finset.prod_congr rfl (fun p hp => h2 p hp), Finset.prod_const]
        rwa [hprod] at h1
      have hpow2 : (2 : ℕ) ^ m.primeFactors.card % 3 = 2 := by
        have h4 : ∀ t : ℕ, (4 : ℕ) ^ t % 3 = 1 := by
          intro t
          induction t with
          | zero => norm_num
          | succ t ih =>
              rw [pow_succ', Nat.mul_mod, ih]
        obtain ⟨t, ht⟩ : ∃ t, m.primeFactors.card = 2 * t + 1 :=
          ⟨m.primeFactors.card / 2, by
            have := Nat.mod_add_div m.primeFactors.card 2
            omega⟩
        rw [ht, pow_succ']
        have h22 : (2 : ℕ) ^ (2 * t) = 4 ^ t := by
          rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
        rw [h22, Nat.mul_mod, h4]
      omega


-- ============================================================
-- t270 CHUNK A: the factor-count feedback loop, kernel level.
-- All arithmetic pre-verified in Python (t270_feedback_precheck.py,
-- zero failures): compositeness batches 504..508 / 510..520 / 522 /
-- 524..540 / 542..546; primality of 509 / 521 / 523 / 541; getD
-- literals 92 -> 503, 93 -> 509, 94 -> 521, 95 -> 523, 96 -> 541.
-- ============================================================

lemma getD92 : primeList100.getD 92 0 = 503 := by rfl
lemma getD93 : primeList100.getD 93 0 = 509 := by rfl
lemma getD94 : primeList100.getD 94 0 = 521 := by rfl
lemma getD95 : primeList100.getD 95 0 = 523 := by rfl
lemma getD96 : primeList100.getD 96 0 = 541 := by rfl

set_option maxRecDepth 200000 in
lemma prime_509 : Nat.Prime 509 := by decide
set_option maxRecDepth 200000 in
lemma prime_521 : Nat.Prime 521 := by decide
set_option maxRecDepth 200000 in
lemma prime_523 : Nat.Prime 523 := by decide
set_option maxRecDepth 200000 in
lemma prime_541 : Nat.Prime 541 := by decide

set_option maxRecDepth 200000 in
lemma not_prime_504_508 (r : ℕ) (h1 : 504 ≤ r) (h2 : r ≤ 508) : ¬ Nat.Prime r := by
  interval_cases r <;> decide
set_option maxRecDepth 200000 in
lemma not_prime_510_520 (r : ℕ) (h1 : 510 ≤ r) (h2 : r ≤ 520) : ¬ Nat.Prime r := by
  interval_cases r <;> decide
set_option maxRecDepth 200000 in
lemma not_prime_522 : ¬ Nat.Prime 522 := by decide
set_option maxRecDepth 200000 in
lemma not_prime_524_540 (r : ℕ) (h1 : 524 ≤ r) (h2 : r ≤ 540) : ¬ Nat.Prime r := by
  interval_cases r <;> decide
set_option maxRecDepth 200000 in
lemma not_prime_542_546 (r : ℕ) (h1 : 542 ≤ r) (h2 : r ≤ 546) : ¬ Nat.Prime r := by
  interval_cases r <;> decide

/-- t270 gate (counting, 93): if every prime factor of x lies in [7, r) and
    x has >= 93 distinct prime factors, then r >= 504. Otherwise x's factors
    would live in the 92-element prime set of [7, 503) - contradiction. -/
lemma core_count93 (x r : ℕ)
    (hge : ∀ p ∈ x.primeFactors, 7 ≤ p)
    (hlt : ∀ p ∈ x.primeFactors, p < r)
    (hcard : 93 ≤ x.primeFactors.card) : 504 ≤ r := by
  by_contra h
  rw [not_le] at h
  have hsub : x.primeFactors ⊆ (primeList100.take 92).toFinset := by
    intro p hp
    have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hgep : 7 ≤ p := hge p hp
    have hp503 : p < 503 := by have := hlt p hp; omega
    have hgoal : p < primeList100.getD 92 0 := by rw [getD92]; exact hp503
    rw [List.mem_toFinset]
    exact list_minimal 92 (by omega) p hgep hpr hgoal
  have hcard2 : x.primeFactors.card ≤ ((primeList100.take 92).toFinset).card :=
    Finset.card_le_card hsub
  rw [card_take_toFinset 92 (by omega)] at hcard2
  omega

/-- t270 gate (93 -> 509): the first application of the feedback loop.
    omega(x) >= 93 with all factors in [7, r) forces r >= 509 (r prime,
    504..508 composite). -/
lemma core_r_ge_509 (x r : ℕ) (hr : Nat.Prime r)
    (hge : ∀ p ∈ x.primeFactors, 7 ≤ p)
    (hlt : ∀ p ∈ x.primeFactors, p < r)
    (hcard : 93 ≤ x.primeFactors.card) : 509 ≤ r := by
  have h1 : 504 ≤ r := core_count93 x r hge hlt hcard
  by_contra h
  rw [not_le] at h
  exact absurd hr (not_prime_504_508 r (by omega) (by omega))

/-- t270 gate (counting, 94): omega(x) >= 94 forces r >= 510, hence
    (510..520 composite, r prime) r >= 521. -/
lemma core_r_ge_521 (x r : ℕ)
    (hge : ∀ p ∈ x.primeFactors, 7 ≤ p)
    (hlt : ∀ p ∈ x.primeFactors, p < r)
    (hcard : 94 ≤ x.primeFactors.card) (hr : Nat.Prime r) : 521 ≤ r := by
  -- stage 1: r >= 510 (else factors fit in the 93 primes of [7, 509))
  have h1 : 510 ≤ r := by
    by_contra h
    rw [not_le] at h
    have hsub : x.primeFactors ⊆ (primeList100.take 93).toFinset := by
      intro p hp
      have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hgep : 7 ≤ p := hge p hp
      have hp509 : p < 509 := by have := hlt p hp; omega
      have hgoal : p < primeList100.getD 93 0 := by rw [getD93]; exact hp509
      rw [List.mem_toFinset]
      exact list_minimal 93 (by omega) p hgep hpr hgoal
    have hcard2 : x.primeFactors.card ≤ ((primeList100.take 93).toFinset).card :=
      Finset.card_le_card hsub
    rw [card_take_toFinset 93 (by omega)] at hcard2
    omega
  -- stage 2: 510..520 composite, r prime
  by_contra h
  rw [not_le] at h
  exact absurd hr (not_prime_510_520 r (by omega) (by omega))


/-- t270 gate (counting, 95): omega(x) >= 95 forces r >= 522, hence
    (522 composite, r prime) r >= 523. -/
lemma core_r_ge_523 (x r : ℕ)
    (hge : ∀ p ∈ x.primeFactors, 7 ≤ p)
    (hlt : ∀ p ∈ x.primeFactors, p < r)
    (hcard : 95 ≤ x.primeFactors.card) (hr : Nat.Prime r) : 523 ≤ r := by
  -- stage 1: r >= 522 (else factors fit in the 94 primes of [7, 521))
  have h1 : 522 ≤ r := by
    by_contra h
    rw [not_le] at h
    have hsub : x.primeFactors ⊆ (primeList100.take 94).toFinset := by
      intro p hp
      have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
      have hgep : 7 ≤ p := hge p hp
      have hp521 : p < 521 := by have := hlt p hp; omega
      have hgoal : p < primeList100.getD 94 0 := by rw [getD94]; exact hp521
      rw [List.mem_toFinset]
      exact list_minimal 94 (by omega) p hgep hpr hgoal
    have hcard2 : x.primeFactors.card ≤ ((primeList100.take 94).toFinset).card :=
      Finset.card_le_card hsub
    rw [card_take_toFinset 94 (by omega)] at hcard2
    omega
  -- stage 2: 522 composite, r prime
  by_contra h
  rw [not_le] at h
  have hr522 : r = 522 := by omega
  rw [hr522] at hr
  exact absurd hr not_prime_522


/-- q-side gate: r < q, r >= 509, q prime force q >= 521 (510..520 composite). -/
lemma core_q_ge_521 (q r : ℕ) (hq : Nat.Prime q) (hr509 : 509 ≤ r) (hrq : r < q) :
    521 ≤ q := by
  by_contra h
  rw [not_le] at h
  exact absurd hq (not_prime_510_520 q (by omega) (by omega))

/-- q-side gate: r < q, r >= 521, q prime force q >= 523 (q >= 522, 522 composite). -/
lemma core_q_ge_523 (q r : ℕ) (hq : Nat.Prime q) (hr521 : 521 ≤ r) (hrq : r < q) :
    523 ≤ q := by
  by_contra h
  rw [not_le] at h
  have hq522 : q = 522 := by omega
  rw [hq522] at hq
  exact absurd hq not_prime_522

/-- q-side gate: r < q, r >= 523, q prime force q >= 541 (524..540 composite).
    Together with the G96 stall (leaf-side, G96 <= 541/1620 + 1/(1620*P96))
    this is the SHARP end of the feedback loop: q >= 541, omega(m) >= 96. -/
lemma core_q_ge_541 (q r : ℕ) (hq : Nat.Prime q) (hr523 : 523 ≤ r) (hrq : r < q) :
    541 ≤ q := by
  by_contra h
  rw [not_le] at h
  exact absurd hq (not_prime_524_540 q (by omega) (by omega))
