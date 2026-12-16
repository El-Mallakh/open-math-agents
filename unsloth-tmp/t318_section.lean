-- ============================================================================
-- t318 SECTION (new): TIGHTENED T-bound via extended wheel screens.
-- The parent's cutoff screens only r in {7,11,13}; the leaf's hmut is the FULL
-- mutual sieve (q % r != 1 for ALL r,q in primeFactors). Extending the
-- membership screens to {17,19,23,29,31} shrinks headSet' and the ratio bound:
-- Python 256-combo scan (t318_precheck.json): max 200*ratio over w=true
-- combos = 472.1448 (at 7in,11in,13in,17out,19in,23in,29out,31out) -> the
-- binding combo is kernel-verified at 473 by probe_t318a.lean (decide +kernel,
-- RC=0 15.5 s). New kill threshold: the spaced(1022) route with C=473 caps at
-- |v| <= 309 (exact-integer chain: 367920000*n^2 <= 366915560*(n+1)^2, n >=
-- 1024 -> 385792081920000 <= 385490660225000 FALSE, margin 3.01e11 - exact
-- integer check in t318_precheck.json) => leaf_vbound_310_full proves
-- 310 <= |v| UNCONDITIONALLY from the leaf's own hypotheses - SIXTY-FIVE past
-- t317's 245 and 66 past the parent's 244-era route. Advisory (Python, not
-- kernelized): full-sieve max-conflict-free product floor 200*T* >= 468.13
-- (t318_bb.json) -> C*_full in [469,473]; true-product route would reach
-- |v| >= 693 at C=473 (needs order-statistics machinery - future work).
-- ============================================================================

def headSet' (u v w x y z aa bb : Bool) : Finset ℕ :=
  (Finset.range 1024).filter fun q => wheel q ∧ screen 7 q u ∧ screen 11 q v ∧ screen 13 q w ∧
    screen 17 q x ∧ screen 19 q y ∧ screen 23 q z ∧ screen 29 q aa ∧ screen 31 q bb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem headBound' (u v x y z aa bb : Bool) :
    200 * (∏ q ∈ headSet' u v true x y z aa bb, q) ≤
    473 * (∏ q ∈ headSet' u v true x y z aa bb, (q-1)) := by
  cases u <;> cases v <;> cases x <;> cases y <;> cases z <;> cases aa <;> cases bb <;> decide +kernel

theorem cutoff' (s : Finset ℕ) (hp : ∀ q ∈ s, q.Prime ∧ Odd q)
    (no3 : 3 ∉ s) (no5 : 5 ∉ s) (excl : ∀ r ∈ s, ∀ q ∈ s, q%r ≠ 1)
    (h13s : 13 ∈ s) :
    let T := s.filter (fun q => q < 1024)
    200 * (∏ q ∈ T, q) ≤ 473 * ∏ q ∈ T, (q-1) := by
  let u := decide (7 ∈ s)
  let v := decide (11 ∈ s)
  let x := decide (17 ∈ s)
  let y := decide (19 ∈ s)
  let z := decide (23 ∈ s)
  let aa := decide (29 ∈ s)
  let bb := decide (31 ∈ s)
  have h := headBound' u v x y z aa bb
  have hs (r q : ℕ) (hq : q ∈ s) : screen r q (decide (r ∈ s)) := by
    by_cases hr : r ∈ s
    · simpa [screen,hr] using excl r hr q hq
    · simpa [screen,hr] using (show q ≠ r from fun h => hr (h ▸ hq))
  have hs13 (q : ℕ) (hq : q ∈ s) : screen 13 q true := by
    simpa [screen] using excl 13 h13s q hq
  have sub : s.filter (fun q => q < 1024) ⊆ headSet' u v true x y z aa bb := by
    intro q hq
    obtain ⟨m,lt⟩ := Finset.mem_filter.mp hq
    have h3 := (noSmallDiv Nat.prime_three (hp q m).1).resolve_left (fun h => no3 (h ▸ m))
    have h5 := (noSmallDiv (by decide : (5:ℕ).Prime) (hp q m).1).resolve_left (fun h => no5 (h ▸ m))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, ?_, hs 7 q m, hs 11 q m, hs13 q m,
      hs 17 q m, hs 19 q m, hs 23 q m, hs 29 q m, hs 31 q m⟩
    exact ⟨Nat.odd_iff.mp (hp q m).2,h3,h5,(hp q m).1.ne_one,
      noSmallDiv (by decide : (7:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (11:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (13:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (17:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (19:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (23:ℕ).Prime) (hp q m).1,
      noSmallDiv (by decide : (29:ℕ).Prime) (hp q m).1, noSmallDiv (by decide : (31:ℕ).Prime) (hp q m).1⟩
  have pos : ∀ q ∈ headSet' u v true x y z aa bb, 0 < q := by
    intro q hq
    have hq' : wheel q := (Finset.mem_filter.mp hq).2.1
    have := hq'.1
    omega
  exact subsetBound _ _ sub 473 h pos

theorem leaf_vbound_310 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card)
    (hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 473 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)))
    (eqn : n + 1 = 3 * n.totient) :
    310 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  by_contra! hneg
  set T := n.primeFactors.filter (fun q => q < 1024) with hTdef
  set v := n.primeFactors.filter (fun q => 1024 ≤ q) with hvdef
  have few : v.card ≤ 309 := by omega
  have hvp : ∀ q ∈ v, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hvo : ∀ q ∈ v, q % 2 = 1 := by
    intro q hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    rcases (hvp q hq).eq_two_or_odd with h2 | h
    · exact absurd h2 hq2
    · exact h
  have hv1025 : ∀ q ∈ v, 1025 ≤ q := by
    intro q hq
    have h1 : 1024 ≤ q := (Finset.mem_filter.mp hq).2
    have h2 : q % 2 = 1 := hvo q hq
    omega
  have sp' : 1022 * (∏ q ∈ v, q)^2 ≤ 1640 * (∏ q ∈ v, (q-1))^2 :=
    (spaced v 1022 (fun q hq => ⟨hv1025 q hq, hvo q hq⟩)).trans
      (Nat.mul_le_mul_right _ (by omega : 1022 + 2 * v.card ≤ 1640))
  have hT2 : (200 * ∏ q ∈ T, q)^2 ≤ (473 * ∏ q ∈ T, (q-1))^2 :=
    Nat.pow_le_pow_left hT 2
  have hvsdiff : v = n.primeFactors \ T := by
    ext q
    simp only [hvdef, hTdef, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      obtain ⟨_, h3⟩ := h
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      exact h2 ⟨h1, by omega⟩
  have splitP : n = (∏ q ∈ T, q) * (∏ q ∈ v, q) := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  have splitD : n.totient = (∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)) := by
    rw [totientProduct hsq (Nat.pos_of_ne_zero hn0), hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  have key : 1022 * (200 * n)^2 ≤ 473^2 * 1640 * n.totient^2 := by
    calc
      1022 * (200 * n)^2
          = (1022 * (∏ q ∈ v, q)^2) * (200 * ∏ q ∈ T, q)^2 := by rw [splitP]; ring
      _ ≤ (1640 * (∏ q ∈ v, (q-1))^2) * (473 * ∏ q ∈ T, (q-1))^2 :=
        Nat.mul_le_mul sp' hT2
      _ = 473^2 * 1640 * ((∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)))^2 := by ring
      _ = 473^2 * 1640 * n.totient^2 := by rw [← splitD]
  have h9 : 9 * n.totient^2 = (n+1)^2 := by
    calc
      9 * n.totient^2 = (3 * n.totient)^2 := by ring
      _ = (n+1)^2 := by rw [eqn]
  have big : 1024 ≤ n := by
    calc
      1024 = 2^10 := by decide
      _ ≤ 2^n.primeFactors.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ q ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ n.primeFactors, q :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ = n := Nat.prod_primeFactors_of_squarefree hsq
  have hstep : 1024 * (n+1) ≤ 1025 * n := by omega
  have hsq_step : 1024^2 * (n+1)^2 ≤ 1025^2 * n^2 := by
    calc
      1024^2 * (n+1)^2 = (1024 * (n+1))^2 := by ring
      _ ≤ (1025 * n)^2 := Nat.pow_le_pow_left hstep 2
      _ = 1025^2 * n^2 := by ring
  have key' : 1022 * 40000 * n^2 ≤ 366915560 * n.totient^2 := by
    calc
      1022 * 40000 * n^2 = 1022 * (200 * n)^2 := by ring
      _ ≤ 473^2 * 1640 * n.totient^2 := key
      _ = 366915560 * n.totient^2 := by norm_num
  have chain0 : 367920000 * n^2 ≤ 366915560 * (n+1)^2 := by
    calc
      367920000 * n^2 = 9 * (1022 * 40000 * n^2) := by ring
      _ ≤ 9 * (366915560 * n.totient^2) := Nat.mul_le_mul_left _ key'
      _ = 366915560 * (9 * n.totient^2) := by ring
      _ = 366915560 * (n+1)^2 := by rw [h9]
  have chain1 : 1024^2 * 367920000 * n^2 ≤ 1024^2 * 366915560 * (n+1)^2 := by
    calc
      1024^2 * 367920000 * n^2 = 1024^2 * (367920000 * n^2) := by ring
      _ ≤ 1024^2 * (366915560 * (n+1)^2) := Nat.mul_le_mul_left _ chain0
      _ = 1024^2 * 366915560 * (n+1)^2 := by ring
  have contra : 1024^2 * 367920000 * n^2 ≤ 366915560 * 1025^2 * n^2 := by
    calc
      1024^2 * 367920000 * n^2 ≤ 1024^2 * 366915560 * (n+1)^2 := chain1
      _ = 366915560 * (1024^2 * (n+1)^2) := by ring
      _ ≤ 366915560 * (1025^2 * n^2) := Nat.mul_le_mul_left _ hsq_step
      _ = 366915560 * 1025^2 * n^2 := by ring
  have npos : 0 < n^2 := by
    rw [pow_two]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hn0)
  have contra' : 1024^2 * 367920000 ≤ 366915560 * 1025^2 := by
    by_contra hbig
    push Not at hbig
    have := Nat.mul_lt_mul_of_pos_right hbig npos
    omega
  have : ¬(1024^2 * 367920000 ≤ 366915560 * 1025^2) := by decide
  exact this contra'

theorem leaf_vbound_310_full (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (eqn : n + 1 = 3 * n.totient) :
    310 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  have hp : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    refine ⟨prime, ?_⟩
    rcases prime.eq_two_or_odd with h2 | h
    · rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    · exact Nat.odd_iff.mpr h
  have no3' : 3 ∉ n.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
  have no5' : 5 ∉ n.primeFactors := fun h => h5 (Nat.dvd_of_mem_primeFactors h)
  have hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 473 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)) :=
    cutoff' n.primeFactors hp no3' no5' hmut h13
  exact leaf_vbound_310 n hn0 hsq hodd hcard hT eqn

-- t318 axiom profiles (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms headBound'
#print axioms cutoff'
#print axioms leaf_vbound_310
#print axioms leaf_vbound_310_full
