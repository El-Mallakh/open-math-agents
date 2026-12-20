import bandC_k2_dfs_core
import FacTableAllMini

/-
bandCRecDiv_stage.lean (t27)

bandCRec with the LEAF level patched for the divisor-certificate architecture
(NOTES t16 section 3 / t24 queue 4 / t26 queue 2):

  * leaf call (f = 0): the scan window is CLAMPED to `min bnd (min cap 1000000)`
    (the t380 reference DFS clamps identically), and a `gapCheckDiv C D P Q lo bnd`
    certificate conjunct fires exactly when the clamp bites
    (`1000000 <= cap` and `1000000 < bnd`).  The conjunct also guards the
    `lo > hiScan` prune branch, because there the WHOLE window lies above 1e6.
  * recursive calls (f >= 1): byte-identical window logic to bandCRec
    (`if cap < 1000000 then min bnd cap else bnd`), so the t13 spine carries
    over verbatim; t16 KEY FACT (i): in the two big trees ALL gap nodes are at
    the leaf level, and internal levels have caps < 1e6 (clamped identically)
    or bnd <= 1e6 at every reachable state.

Soundness (bandCRecDiv_sound = t13 spine + patched leaf case):
  by_cases x <= 1000000 inside the leaf call:
    * narrow branch: x is in the clamped scan -> bandC_leafNoSol x = true ->
      bandC_leaf_no_sol (the t13 tail lemma) contradicts the leaf equation;
    * gap branch (x > 1e6): bnd > 1e6 and cap >= 1e6 are forced (cap < 1e6
      gives x <= cap <= 1e6 via hxcap_imp), so the certificate conjunct
      evaluates to gapCheckDiv C D P Q lo bnd = true, and gapCheckDiv_sound
      (FacTableAllMini, proved t26) kills the solution.  The hN side condition
      (2DQ-CP)(2DQ+1) <= 4(DQ)^2 follows from CP >= 1 alone:
      k <= 2DQ-1 -> k(2DQ+1) <= (2DQ-1)(2DQ+1) = 4(DQ)^2 - 1.
-/

-- * The patched search.  Only the `f == 0` branch differs from bandCRec.
def bandCRecDiv (m C D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, _, _ => (true, 1)
  | f + 1, i, prev, P, Q =>
    let D2 := 2 * D
    let k := D2 * Q - C * P
    if k == 0 then (true, 1)
    else
      let lo := max 41 (max (prev + 2) (D2 * Q / k + 1))
      match bandCapAt m C D i with
      | none => (true, 1)
      | some cap =>
        let okp := bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q
        let X0 := f + 1 + 3 + (f + 2) * C * P / k
        if okp lo = false then (true, 1)
        else
          let bnd := bandBsearch okp lo X0 (X0 - lo)
          if f == 0 then
            let hiScan := min bnd (min cap 1000000)
            if lo > hiScan then
              (if 1000000 ≤ cap then
                 (if 1000000 < bnd then gapCheckDiv C D P Q lo bnd else true) else true, 1)
            else
              let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
              let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
              (results.all Prod.fst &&
                 (if 1000000 ≤ cap then
                   (if 1000000 < bnd then gapCheckDiv C D P Q lo bnd else true) else true),
                1 + results.foldr (fun r acc => r.2 + acc) 0)
          else
            let hiScan := if cap < 1000000 then min bnd cap else bnd
            if lo > hiScan then (true, 1)
            else
              let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
              let results := xs.map (fun x => bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1)))
              (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)

/-- The hN side condition of gapCheckDiv_sound, at any DFS node: it follows from
`1 <= C * P` alone (k = 2DQ - CP <= 2DQ - 1, and (a-1)(a+1) = a^2 - 1). -/
theorem bandC_hN_bound (C D P Q : ℕ) (hC1 : 1 ≤ C) (hD1 : 1 ≤ D) (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P) :
    (2 * D * Q - C * P) * (2 * D * Q + 1) ≤ 4 * (D * Q) ^ 2 := by
  have hCP1 : 1 ≤ C * P := by
    have := Nat.mul_le_mul hC1 hP1
    omega
  have hklt : 2 * D * Q - C * P ≤ 2 * D * Q - 1 := by omega
  calc (2 * D * Q - C * P) * (2 * D * Q + 1)
      ≤ (2 * D * Q - 1) * (2 * D * Q + 1) :=
        Nat.mul_le_mul hklt (Nat.le_refl _)
    _ = 4 * (D * Q) ^ 2 - 1 := by
        have e1 : (2 * D * Q - 1) * (2 * D * Q + 1)
            = (2 * D * Q) * (2 * D * Q + 1) - (2 * D * Q + 1) := by
          rw [Nat.sub_mul, Nat.one_mul]
        have e2 : (2 * D * Q) * (2 * D * Q + 1) = 4 * (D * Q) ^ 2 + 2 * D * Q := by ring
        rw [e1, e2]
        have e3 : 1 ≤ 4 * (D * Q) ^ 2 := by
          have h1 : 1 ≤ D * Q := by nlinarith
          nlinarith
        omega
    _ ≤ 4 * (D * Q) ^ 2 := Nat.sub_le _ _

/-- A one-element chain equation, in leaf form: rest = [] is forced by the length. -/
theorem bandC_leafEq (C D P Q x w : ℕ) (rest : List ℕ)
    (hlen : rest.length = 0)
    (heq : C * P * (x :: rest).prod * w = 2 * D * Q * ((x :: rest).map (· - 1)).prod * (w - 1) + 1) :
    C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 := by
  have hrnil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons] at hlen
      omega
  subst hrnil
  have h1 : (x :: []).prod = x * 1 := by simp
  have h2 : ((x :: []).map (· - 1)).prod = (x - 1) * 1 := by simp
  rw [h1, h2] at heq
  have e1 : C * (P * x) * w = C * P * (x * 1) * w := by ring
  have e2 : 2 * D * (Q * (x - 1)) * (w - 1) + 1 =
      2 * D * Q * ((x - 1) * 1) * (w - 1) + 1 := by ring
  rw [e1, e2]
  exact heq

def bandC_rootRunDiv (m C D : ℕ) : Bool × ℕ := bandCRecDiv m C D (m - 1) 0 39 1 1

set_option maxHeartbeats 4000000
theorem bandCRecDiv_sound (m C D : ℕ) :
    ∀ (fuel i prev P Q : ℕ), m - 1 = fuel + i → 1 ≤ fuel → i + fuel ≤ bandCG.length →
      (bandCRecDiv m C D fuel i prev P Q).1 = true →
      ¬ BandCNodeSol m C D fuel i prev P Q := by
  intro fuel
  induction fuel with
  | zero => intro i prev P Q _ hf _ _ _; omega
  | succ f ih =>
    intro i prev P Q hmf hf hG hrun hsol
    obtain ⟨xs, w, hlen, h41, hpr, hg, hprev, hpw, hwx, heq, hinv, hgi⟩ := hsol
    obtain ⟨x, rest, rfl⟩ : ∃ x rest, xs = x :: rest := by
      cases xs with
      | nil => exfalso; simp at hlen
      | cons => exact ⟨_, _, rfl⟩
    have hrest_len : rest.length = f := by
      simp only [List.length_cons] at hlen
      omega
    have hhead : (x :: rest).head! = x := by simp
    rw [hhead] at hprev hgi
    have hx41 : 41 ≤ x := h41 x (List.mem_cons.mpr (Or.inl rfl))
    have hpx : Nat.Prime x := hpr x (List.mem_cons.mpr (Or.inl rfl))
    have hwx0 : x < w := hwx x (List.mem_cons.mpr (Or.inl rfl))
    have hw42 : 42 ≤ w := by omega
    have hprod41 : 41 ≤ (x :: rest).prod := bandC_prod_ge_41 (x :: rest) (by simp) h41
    -- positivity of C, D, P, Q from the node equation itself
    have hC1 : 1 ≤ C := by
      by_contra hc
      have hC0 : C = 0 := by omega
      have hz : C * P * (x :: rest).prod * w = 0 := by rw [hC0]; ring
      omega
    have hP1 : 1 ≤ P := by
      by_contra hc
      have hP0 : P = 0 := by omega
      have hz : C * P * (x :: rest).prod * w = 0 := by rw [hP0]; ring
      omega
    have hL41 : 41 ≤ C * P * (x :: rest).prod * w := by
      have hCP : 1 * 1 ≤ C * P := Nat.mul_le_mul hC1 hP1
      have h1 : 1 * 1 * (x :: rest).prod * 42 ≤ C * P * (x :: rest).prod * w :=
        Nat.mul_le_mul (Nat.mul_le_mul hCP (Nat.le_refl _)) hw42
      have h42 : 42 ≤ 1 * 1 * (x :: rest).prod * 42 := by
        calc 42 ≤ 41 * 42 := by norm_num
          _ ≤ (x :: rest).prod * 42 := Nat.mul_le_mul_right 42 hprod41
          _ = 1 * 1 * (x :: rest).prod * 42 := by ring
      omega
    have hD1 : 1 ≤ D := by
      by_contra hc
      have hD0 : D = 0 := by omega
      have hr : 2 * D * Q * ((x :: rest).map (· - 1)).prod * (w - 1) + 1 = 1 := by
        rw [hD0]; simp
      omega
    have hQ1 : 1 ≤ Q := by
      by_contra hc
      have hQ0 : Q = 0 := by omega
      have hr : 2 * D * Q * ((x :: rest).map (· - 1)).prod * (w - 1) + 1 = 1 := by
        rw [hQ0]; simp
      omega
    -- (R)-necessity: k > 0 and D2*Q < x*k
    obtain ⟨hk0, hbig0⟩ := bandC_r_nec C D P Q hC1 hD1 hP1 hQ1
      (by simp only [List.length_cons]; omega : 1 ≤ (x :: rest).length)
      h41 hwx heq
    set k := 2 * D * Q - C * P with hk
    have hk0k : 0 < k := by rw [hk]; exact hk0
    have hbig' : 2 * D * Q < x * k := by
      rw [hhead] at hbig0
      exact hbig0
    set lo := max 41 (max (prev + 2) (2 * D * Q / k + 1)) with hlo
    have hdiv : 2 * D * Q / k < x := by
      by_contra hc
      push Not at hc
      have hmul : x * k ≤ (2 * D * Q / k) * k := Nat.mul_le_mul_right k hc
      have hdm : 2 * D * Q % k + k * (2 * D * Q / k) = 2 * D * Q := Nat.mod_add_div _ _
      have ecm : k * (2 * D * Q / k) = (2 * D * Q / k) * k := Nat.mul_comm _ _
      omega
    have hlox : lo ≤ x := by
      rw [hlo, max_le_iff]
      exact ⟨hx41, by rw [max_le_iff]; exact ⟨hprev, by omega⟩⟩
    have hlo2 : 2 ≤ lo := by
      have h41lo : 41 ≤ lo := by rw [hlo]; exact Nat.le_max_left _ _
      omega
    -- cap-necessity (level-i), via the invariant hkm
    have hkm : m - 1 - i = rest.length + 1 := by
      have h1 : m - 1 = (f + 1) + i := hmf
      omega
    have hrestgap : ∀ y ∈ rest, x + 2 ≤ y := by
      intro y hy
      obtain ⟨n, hn1, hn2⟩ := bandC_mem_getD rest y hy
      have e1 : (x :: rest).getD (n + 1) 0 = rest.getD n 0 := List.getD_cons_succ
      have e2 : (x :: rest).getD 0 0 + 2 * (n + 1) ≤ (x :: rest).getD (n + 1) 0 :=
        bandC_gap_walk (x :: rest) hg (n + 1) (by simp only [List.length_cons]; omega)
      have e3 : (x :: rest).getD 0 0 = x := by simp
      omega
    have hw2 : x + 2 ≤ w := bandC_next_ge x w hx41 hpx hpw hwx0
    have heqcap : C * P * x * rest.prod * w =
        2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 := by
      have e1 : C * P * x * rest.prod * w = C * P * (x * rest.prod) * w := by ring
      have e2 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 =
          2 * D * Q * ((x - 1) * (rest.map (· - 1)).prod) * (w - 1) + 1 := by ring
      rw [e1, e2]
      have h1 : (x :: rest).prod = x * rest.prod := by simp
      have h2 : ((x :: rest).map (· - 1)).prod = (x - 1) * (rest.map (· - 1)).prod := by simp
      rw [h1, h2] at heq
      exact heq
    have hnd1 : 1 ≤ bandC_nG C D := bandC_nG_pos C D hD1
    have hcn : 2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) <
        C * bandCTN i * x * (x + 2) ^ (m - 1 - i) :=
      bandC_cap_nec m C D i hC1 hD1 (by omega) hP1 hQ1 hinv hkm hrestgap hw2 heqcap
    have hcapx : bandCapPred m i (bandC_nG C D) (bandC_dG C D) x = true :=
      (bandCapPred_iff m i C D x hC1).mpr hcn
    -- (C)-necessity: the head passes the node ok-predicate
    have hcne : 2 * D * Q * ((x :: rest).head! - 1) * ((x :: rest).head! + 1) ^ (f + 1) <
        C * P * (x :: rest).head! * ((x :: rest).head! + 2) ^ (f + 1) :=
      bandC_c_nec C D hC1 hD1 hlen (by omega) hP1 hQ1 h41 hpr hg hpw hwx heq
    rw [hhead] at hcne
    -- * Branch analysis over the search's decisions.
    by_cases hcd : (k == 0) = true
    · -- k = 0: contradicts r-necessity
      have hkz : k = 0 := by cases h : k <;> simp_all
      omega
    · -- k != 0
      have hcdB : (k == 0) = false := by cases h : (k == 0) <;> simp_all
      rcases hex : bandCapAt m C D i with _ | cap
      · -- cap = none: the level-41 cap predicate is false, but the solution
        -- head passes it and the predicate is downward closed.
        have hc41false : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = false := by
          cases h41c : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41
          · rfl
          · exfalso
            have hne : bandCapAt m C D i ≠ none := by
              by_cases h1c : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = true
              · simp [bandCapAt, h41c, h1c]
              · simp [bandCapAt, h41c, h1c]
            exact absurd hex hne
        have hraw : bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D <
            bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D := by
          simp only [bandCapPred, decide_eq_true_iff] at hcapx
          exact hcapx
        have hdown41 : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = true := by
          simp only [bandCapPred, decide_eq_true_iff]
          exact bandC_shape_down (bandCTN i) (bandCTD i) (bandC_dG C D) (bandC_nG C D)
            (m - 1 - i) x 41 (bandCTD_pos i (by omega)) hnd1 (by norm_num) hx41 hraw
        simp only [hc41false] at hdown41
        exact Bool.false_ne_true hdown41
      · -- some cap
        set okp := bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q with hkpd
        set X0 := f + 1 + 3 + (f + 2) * C * P / k with hX0d
        set bnd := bandBsearch okp lo X0 (X0 - lo) with hbnd
        -- the head passes okp
        have hokx : okp x = true := by
          have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q x = true :=
            (bandC_ok_iff C D (f + 1) P Q x hC1).mpr hcne
          exact hb
        -- X0 facts: okp X0 = false and X0 >= 2
        have hA : 1 ≤ C * P := by
          have h1 := Nat.mul_le_mul hC1 hP1
          omega
        have hX0def : X0 = (f + 1) + 3 + ((f + 1) + 1) * (C * P) / k := by
          rw [hX0d]
          have e1 : (f + 2) * C * P / k = (f + 2) * (C * P) / k := by
            rw [show (f + 2) * C * P = (f + 2) * (C * P) from by ring]
          have e2 : (f + 1) + 1 = f + 2 := by omega
          rw [e1, e2]
        have hsum : C * P + k = 2 * D * Q := by
          rw [hk]
          omega
        have hX0f : ¬ (C * P * X0 * (X0 + 2) ^ (f + 1) >
            2 * D * Q * (X0 - 1) * (X0 + 1) ^ (f + 1)) := by
          have h1 := bandC_okX0_false (C * P) k (f + 1) X0 hA hk0k hX0def
          rwa [hsum] at h1
        have hX02 : 2 ≤ X0 := by
          have h1 : f + 1 + 3 ≤ f + 1 + 3 + (f + 2) * C * P / k := Nat.le_add_right _ _
          rw [hX0d]
          omega
        -- raw -> reduced conversion for shape_down outputs (ok-shape)
        have hraw2red : ∀ {z : ℕ}, Q * (z - 1) * (z + 1) ^ (f + 1) * bandC_nG C D <
            P * z * (z + 2) ^ (f + 1) * bandC_dG C D →
            2 * D * Q * (z - 1) * (z + 1) ^ (f + 1) < C * P * z * (z + 2) ^ (f + 1) := by
          intro z hraw
          have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q z = true := by
            simp only [bandC_ok, decide_eq_true_iff]
            exact hraw
          exact (bandC_ok_iff C D (f + 1) P Q z hC1).mp hb
        -- downward closedness of okp
        have hdc_ok : ∀ {z1 z2 : ℕ}, 1 ≤ z2 → z2 ≤ z1 → okp z1 = true → okp z2 = true := by
          intro z1 z2 hz21 hz2z1 hok
          rcases Nat.eq_or_lt_of_le hz21 with rfl | h1
          · have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q 1 = true := by
              simp only [bandC_ok, decide_eq_true_iff]
              have h0 : Q * (1 - 1) * (1 + 1) ^ (f + 1) * bandC_nG C D = 0 := by simp
              have hpos : 0 < P * 1 * (1 + 2) ^ (f + 1) * bandC_dG C D := by
                have hp : 0 < P := by omega
                have hd : 0 < bandC_dG C D := by
                  have := bandC_dG_pos C D hC1
                  omega
                have hp2 : 0 < (1 + 2) ^ (f + 1) := pow_pos (by omega) (f + 1)
                positivity
              omega
            exact hb
          · have hz2' : 2 ≤ z2 := by omega
            have hraw : Q * (z1 - 1) * (z1 + 1) ^ (f + 1) * bandC_nG C D <
                P * z1 * (z1 + 2) ^ (f + 1) * bandC_dG C D := by
              have h2 : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q z1 = true := hok
              simp only [bandC_ok, decide_eq_true_iff] at h2
              exact h2
            have hdown := bandC_shape_down P Q (bandC_dG C D) (bandC_nG C D) (f + 1) z1 z2
              hQ1 hnd1 hz2' hz2z1 hraw
            have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q z2 = true := by
              simp only [bandC_ok, decide_eq_true_iff]
              exact hdown
            exact hb
        by_cases hok : okp lo = false
        · -- prune: the head passes okp and lo <= x, so okp lo = true
          have hoklo_t : okp lo = true := hdc_ok (by omega) hlox hokx
          rw [hok] at hoklo_t
          exact Bool.false_ne_true hoklo_t
        · -- okp lo = true
          have hokB : okp lo = true := by
            cases hle : okp lo
            · exfalso
              exact hok hle
            · rfl
          -- lo < X0 (else okp X0 true contradicts okX0_false)
          have hlt : lo < X0 := by
            by_contra hc
            push Not at hc
            have hrawlo : Q * (lo - 1) * (lo + 1) ^ (f + 1) * bandC_nG C D <
                P * lo * (lo + 2) ^ (f + 1) * bandC_dG C D := by
              have h2 : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q lo = true := hokB
              simp only [bandC_ok, decide_eq_true_iff] at h2
              exact h2
            have hdownX0 : Q * (X0 - 1) * (X0 + 1) ^ (f + 1) * bandC_nG C D <
                P * X0 * (X0 + 2) ^ (f + 1) * bandC_dG C D :=
              bandC_shape_down P Q (bandC_dG C D) (bandC_nG C D) (f + 1) lo X0
                hQ1 hnd1 hX02 hc hrawlo
            exact hX0f (hraw2red hdownX0)
          have hokX0false : okp X0 = false := by
            cases h : okp X0
            · rfl
            · exfalso
              have hred : 2 * D * Q * (X0 - 1) * (X0 + 1) ^ (f + 1) <
                  C * P * X0 * (X0 + 2) ^ (f + 1) :=
                (bandC_ok_iff C D (f + 1) P Q X0 hC1).mp h
              exact hX0f hred
          obtain ⟨_, hlo_bnd, _, hmax⟩ :=
            bandBsearch_spec okp hdc_ok hlt (by omega : X0 - lo ≤ (X0 - lo) + 1) hokB hokX0false
          have hlo_bnd' : lo ≤ bnd := hlo_bnd
          -- x <= X0 and x <= bnd
          have hxbnd : x ≤ bnd := by
            have h1 : x ≤ X0 := by
              by_contra hc
              push Not at hc
              have hrawx : Q * (x - 1) * (x + 1) ^ (f + 1) * bandC_nG C D <
                  P * x * (x + 2) ^ (f + 1) * bandC_dG C D := by
                have h2 : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q x = true := hokx
                simp only [bandC_ok, decide_eq_true_iff] at h2
                exact h2
              have hdownX0 : Q * (X0 - 1) * (X0 + 1) ^ (f + 1) * bandC_nG C D <
                  P * X0 * (X0 + 2) ^ (f + 1) * bandC_dG C D :=
                bandC_shape_down P Q (bandC_dG C D) (bandC_nG C D) (f + 1) x X0
                  hQ1 hnd1 hX02 hc.le hrawx
              exact hX0f (hraw2red hdownX0)
            exact hmax x hlox h1 hokx
          have hxcap_imp : cap < 1000000 → x ≤ cap := by
            intro hclt
            have hxcap : x ≤ cap := by
                have hc41true : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = true := by
                  cases h41v : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41
                  · exfalso
                    have hnone : bandCapAt m C D i = none := by
                      simp [bandCapAt, h41v]
                    rw [hnone] at hex
                    cases hex
                  · rfl
                have hc1M : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = false := by
                  cases h1v : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000
                  · rfl
                  · exfalso
                    have hcap1M : bandCapAt m C D i = some 1000000 := by
                      simp [bandCapAt, hc41true, h1v]
                    rw [hcap1M] at hex
                    have hceq : cap = 1000000 := Option.some.inj hex.symm
                    omega
                have hcapEq : cap = bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                    41 1000000 (1000000 - 41) := by
                  have hcapbs : bandCapAt m C D i =
                      some (bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                        41 1000000 (1000000 - 41)) := by
                    simp [bandCapAt, hc41true, hc1M]
                  rw [hcapbs] at hex
                  exact (Option.some.inj hex).symm
                have hdc_cap : ∀ {z1 z2 : ℕ}, 1 ≤ z2 → z2 ≤ z1 →
                    bandCapPred m i (bandC_nG C D) (bandC_dG C D) z1 = true →
                    bandCapPred m i (bandC_nG C D) (bandC_dG C D) z2 = true := by
                  intro z1 z2 hz21 hz2z1 hok
                  rcases Nat.eq_or_lt_of_le hz21 with rfl | h1
                  · simp only [bandCapPred, decide_eq_true_iff]
                    have h0 : bandCTD i * (1 - 1) * (1 + 1) ^ (m - 1 - i) * bandC_nG C D = 0 := by
                      simp
                    have hctn : 1 ≤ bandCTN i := bandCTN_pos i (by omega)
                    have hd : 0 < bandC_dG C D := by
                      have := bandC_dG_pos C D hC1
                      omega
                    have hpos : 0 < bandCTN i * 1 * (1 + 2) ^ (m - 1 - i) * bandC_dG C D := by
                      have h2' : 0 < (1 + 2) ^ (m - 1 - i) := pow_pos (by omega) (m - 1 - i)
                      positivity
                    omega
                  · have hraw : bandCTD i * (z1 - 1) * (z1 + 1) ^ (m - 1 - i) * bandC_nG C D <
                      bandCTN i * z1 * (z1 + 2) ^ (m - 1 - i) * bandC_dG C D := by
                      simp only [bandCapPred, decide_eq_true_iff] at hok
                      exact hok
                    have hraw' : bandCTD i * (z2 - 1) * (z2 + 1) ^ (m - 1 - i) * bandC_nG C D <
                        bandCTN i * z2 * (z2 + 2) ^ (m - 1 - i) * bandC_dG C D :=
                      bandC_shape_down (bandCTN i) (bandCTD i) (bandC_dG C D) (bandC_nG C D)
                        (m - 1 - i) z1 z2 (bandCTD_pos i (by omega)) hnd1 (by omega) hz2z1 hraw
                    simp only [bandCapPred, decide_eq_true_iff]
                    exact hraw'
                have hx1M : x ≤ 1000000 := by
                  by_contra hc
                  push Not at hc
                  have hdown : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = true := by
                    simp only [bandCapPred, decide_eq_true_iff]
                    have hraw : bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D <
                        bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D := by
                      simp only [bandCapPred, decide_eq_true_iff] at hcapx
                      exact hcapx
                    exact bandC_shape_down (bandCTN i) (bandCTD i) (bandC_dG C D) (bandC_nG C D)
                      (m - 1 - i) x 1000000 (bandCTD_pos i (by omega)) hnd1
                      (by norm_num) hc.le hraw
                  simp only [hc1M] at hdown
                  exact Bool.false_ne_true hdown
                obtain ⟨_, _, _, hmax⟩ :=
                  bandBsearch_spec (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                    hdc_cap (by norm_num : 41 < 1000000)
                    (by omega : 1000000 - 41 ≤ (1000000 - 41) + 1) hc41true hc1M
                have h1 : x ≤ bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                    41 1000000 (1000000 - 41) := hmax x hx41 hx1M hcapx
                rw [← hcapEq] at h1
                exact h1
            exact hxcap
          by_cases hf0' : f = 0
          · -- ===== f = 0: the leaf call; clamped scan + gapCheckDiv conjunct =====
            subst hf0'
            have hstep : bandCRecDiv m C D (0 + 1) i prev P Q =
                (if lo > min bnd (min cap 1000000) then
                   (if 1000000 ≤ cap then
                      (if 1000000 < bnd then gapCheckDiv C D P Q lo bnd else true) else true, 1)
                 else
                   let xs := (List.range' lo (min bnd (min cap 1000000) - lo + 1)).filter Nat.Prime
                   let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
                   (results.all Prod.fst &&
                      (if 1000000 ≤ cap then
                        (if 1000000 < bnd then gapCheckDiv C D P Q lo bnd else true) else true),
                    1 + results.foldr (fun r acc => r.2 + acc) 0)) := by
              simp [bandCRecDiv, ← hk, ← hlo, ← hX0d, ← hkpd, ← hbnd, hex, hcdB, hokB]
            rw [hstep] at hrun
            by_cases hclt : cap < 1000000
            · -- cap < 1e6: the certificate conjunct is vacuous; window = min bnd cap
              have hnge : ¬ (1000000 ≤ cap) := by omega
              have hmin : min cap 1000000 = cap := min_eq_left hclt.le
              have hred : (if lo > min bnd cap then (true, 1)
                  else
                    let xs := (List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime
                    let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
                    (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)).1 = true := by
                simpa [hnge, hmin] using hrun
              have hxmin : x ≤ min bnd cap := le_min hxbnd (hxcap_imp hclt)
              by_cases hhi : lo > min bnd cap
              · omega
              · simp [hhi] at hred
                have hall : (((List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime).map
                    (fun x => (bandC_leafNoSol C D P Q x, 0))).all Prod.fst = true := by
                  simpa using hred
                have hmem : x ∈ (List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime :=
                  List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩,
                    decide_eq_true_iff.mpr hpx⟩
                have hres := bandC_all_true _ Prod.fst hall _ (List.mem_map.mpr ⟨x, hmem, rfl⟩)
                have hres' : bandC_leafNoSol C D P Q x = true := by simpa using hres
                have hleaf : bandC_leafFound C D P Q x = false := by
                  cases hle : bandC_leafFound C D P Q x
                  · rfl
                  · exfalso
                    rw [bandC_leafNoSol, hle] at hres'
                    exact Bool.false_ne_true hres'
                have hrnil : rest = [] := by
                  cases rest with
                  | nil => rfl
                  | cons y ys =>
                    simp only [List.length_cons] at hrest_len
                    omega
                subst hrnil
                have heq' : C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 := by
                  have h1 : (x :: []).prod = x * 1 := by simp
                  have h2 : ((x :: []).map (· - 1)).prod = (x - 1) * 1 := by simp
                  rw [h1, h2] at heq
                  have e1 : C * (P * x) * w = C * P * (x * 1) * w := by ring
                  have e2 : 2 * D * (Q * (x - 1)) * (w - 1) + 1 =
                      2 * D * Q * ((x - 1) * 1) * (w - 1) + 1 := by ring
                  rw [e1, e2]
                  exact heq
                exact bandC_leaf_no_sol C D P Q x hC1 hD1 hQ1 hx41 w hleaf heq' hwx0
            · -- cap >= 1e6
              have hcap1e6 : 1000000 ≤ cap := by omega
              have hmin : min cap 1000000 = 1000000 := min_eq_right hcap1e6
              have hkcp : C * P < 2 * D * Q := by omega
              by_cases hbig : 1000000 < bnd
              · -- the clamp bites: the certificate is gapCheckDiv C D P Q lo bnd
                have hred : (if lo > min bnd 1000000 then (gapCheckDiv C D P Q lo bnd, 1)
                    else
                      let xs := (List.range' lo (min bnd 1000000 - lo + 1)).filter Nat.Prime
                      let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
                      (results.all Prod.fst && gapCheckDiv C D P Q lo bnd,
                        1 + results.foldr (fun r acc => r.2 + acc) 0)).1 = true := by
                  simpa [hmin, hcap1e6, hbig] using hrun
                by_cases hhi : lo > min bnd 1000000
                · -- prune branch: lo > min bnd 1e6, so the whole window is above 1e6
                  simp [hhi] at hred
                  have hgT : gapCheckDiv C D P Q lo bnd = true := by simpa using hred
                  by_cases hxe : x ≤ 1000000
                  · have hxb : x ≤ min bnd 1000000 := le_min hxbnd hxe
                    omega
                  · -- x > 1e6: killed by the table certificate
                    have heq' := bandC_leafEq C D P Q x w rest hrest_len heq
                    have hN := bandC_hN_bound C D P Q hC1 hD1 hQ1 hP1
                    exact gapCheckDiv_sound C D P Q lo bnd hgT x w hlox hxbnd hpx hx41
                      hkcp (by omega) (by omega) hN heq' hwx0
                · -- scan branch on [lo, min bnd 1e6]
                  have hboth : (((List.range' lo (min bnd 1000000 - lo + 1)).filter Nat.Prime).map
                      (fun x => (bandC_leafNoSol C D P Q x, 0))).all Prod.fst = true
                      ∧ gapCheckDiv C D P Q lo bnd = true := by
                    simp [hhi] at hred
                    simpa [Bool.and_eq_true] using hred
                  by_cases hxe : x ≤ 1000000
                  · -- narrow: x is inside the clamped scan
                    have hmem : x ∈ (List.range' lo (min bnd 1000000 - lo + 1)).filter Nat.Prime :=
                      List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩,
                        decide_eq_true_iff.mpr hpx⟩
                    have hres := bandC_all_true _ Prod.fst hboth.1 _ (List.mem_map.mpr ⟨x, hmem, rfl⟩)
                    have hres' : bandC_leafNoSol C D P Q x = true := by simpa using hres
                    have hleaf : bandC_leafFound C D P Q x = false := by
                      cases hle : bandC_leafFound C D P Q x
                      · rfl
                      · exfalso
                        rw [bandC_leafNoSol, hle] at hres'
                        exact Bool.false_ne_true hres'
                    have hrnil : rest = [] := by
                      cases rest with
                      | nil => rfl
                      | cons y ys =>
                        simp only [List.length_cons] at hrest_len
                        omega
                    subst hrnil
                    have heq' : C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 := by
                      have h1 : (x :: []).prod = x * 1 := by simp
                      have h2 : ((x :: []).map (· - 1)).prod = (x - 1) * 1 := by simp
                      rw [h1, h2] at heq
                      have e1 : C * (P * x) * w = C * P * (x * 1) * w := by ring
                      have e2 : 2 * D * (Q * (x - 1)) * (w - 1) + 1 =
                          2 * D * Q * ((x - 1) * 1) * (w - 1) + 1 := by ring
                      rw [e1, e2]
                      exact heq
                    exact bandC_leaf_no_sol C D P Q x hC1 hD1 hQ1 hx41 w hleaf heq' hwx0
                  · -- gap: x > 1e6, certified empty by the table
                    have heq' := bandC_leafEq C D P Q x w rest hrest_len heq
                    have hN := bandC_hN_bound C D P Q hC1 hD1 hQ1 hP1
                    exact gapCheckDiv_sound C D P Q lo bnd hboth.2 x w hlox hxbnd hpx hx41
                      hkcp (by omega) (by omega) hN heq' hwx0
              · -- bnd <= 1e6: the certificate is vacuous; window = bnd (narrow only)
                have hmin2 : min bnd 1000000 = bnd := min_eq_left (by omega)
                have hred : (if lo > bnd then (true, 1)
                    else
                      let xs := (List.range' lo (bnd - lo + 1)).filter Nat.Prime
                      let results := xs.map (fun x => (bandC_leafNoSol C D P Q x, 0))
                      (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)).1 = true := by
                  simpa [hmin, hcap1e6, hbig, hmin2] using hrun
                by_cases hhi : lo > bnd
                · omega
                · simp [hhi] at hred
                  have hall : (((List.range' lo (bnd - lo + 1)).filter Nat.Prime).map
                      (fun x => (bandC_leafNoSol C D P Q x, 0))).all Prod.fst = true := by
                    simpa using hred
                  have hmem : x ∈ (List.range' lo (bnd - lo + 1)).filter Nat.Prime :=
                    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩,
                      decide_eq_true_iff.mpr hpx⟩
                  have hres := bandC_all_true _ Prod.fst hall _ (List.mem_map.mpr ⟨x, hmem, rfl⟩)
                  have hres' : bandC_leafNoSol C D P Q x = true := by simpa using hres
                  have hleaf : bandC_leafFound C D P Q x = false := by
                    cases hle : bandC_leafFound C D P Q x
                    · rfl
                    · exfalso
                      rw [bandC_leafNoSol, hle] at hres'
                      exact Bool.false_ne_true hres'
                  have hrnil : rest = [] := by
                    cases rest with
                    | nil => rfl
                    | cons y ys =>
                      simp only [List.length_cons] at hrest_len
                      omega
                  subst hrnil
                  have heq' : C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 := by
                    have h1 : (x :: []).prod = x * 1 := by simp
                    have h2 : ((x :: []).map (· - 1)).prod = (x - 1) * 1 := by simp
                    rw [h1, h2] at heq
                    have e1 : C * (P * x) * w = C * P * (x * 1) * w := by ring
                    have e2 : 2 * D * (Q * (x - 1)) * (w - 1) + 1 =
                        2 * D * Q * ((x - 1) * 1) * (w - 1) + 1 := by ring
                    rw [e1, e2]
                    exact heq
                  exact bandC_leaf_no_sol C D P Q x hC1 hD1 hQ1 hx41 w hleaf heq' hwx0
          · -- ===== f >= 1: recursive call; bandCRecDiv coincides with bandCRec =====
            have hf0b : (f == 0) = false := by
              cases f with
              | zero => exact absurd rfl hf0'
              | succ n => rfl
            have hfinalDiv : ∀ (hi' : ℕ), lo ≤ hi' → x ≤ hi' →
                (((List.range' lo (hi' - lo + 1)).filter Nat.Prime).map
                  (fun x => bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1)))).all Prod.fst = true →
                False := by
              intro hi' hlohi hxi' hall
              have hmem : x ∈ (List.range' lo (hi' - lo + 1)).filter Nat.Prime :=
                List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩,
                  decide_eq_true_iff.mpr hpx⟩
              have hres := bandC_all_true _ Prod.fst hall _ (List.mem_map.mpr ⟨x, hmem, rfl⟩)
              have hres'' : (bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1))).1 = true := by
                simpa using hres
              have h1f : 1 ≤ f := by omega
              have hrest_ne : rest ≠ [] := by
                intro hcon
                rw [hcon] at hrest_len
                simp at hrest_len
                omega
              obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
              have hlen' : (y :: ys).length = f := hrest_len
              have hgap' : ∀ a, a + 1 < (y :: ys).length →
                  (y :: ys).getD a 0 + 2 ≤ (y :: ys).getD (a + 1) 0 := by
                intro a ha
                have h1 := hg (a + 1) (by simp only [List.length_cons] at ha ⊢; omega)
                rwa [List.getD_cons_succ, List.getD_cons_succ] at h1
              have hxy : x + 2 ≤ y := by
                have h1 := hg 0 (by simp only [List.length_cons]; omega)
                have e1 : (x :: y :: ys).getD 0 0 = x := by simp
                have e2 : (x :: y :: ys).getD 1 0 = y := by simp
                rw [e1, e2] at h1
                exact h1
              have hprev' : x + 2 ≤ (y :: ys).head! := by
                have e3 : (y :: ys).head! = y := by simp
                rwa [e3]
              have hgi' : bandCG.getD (i + 1) 0 ≤ (y :: ys).head! := by
                have e3 : (y :: ys).head! = y := by simp
                rw [e3]
                by_contra hc
                push Not at hc
                exact bandCG_step i (by omega) x y hgi (hpr y (by simp)) hxy hc
              have hgx : (bandCG.getD i 0 - 1) * x ≤ (x - 1) * bandCG.getD i 0 := by
                obtain ⟨z, rfl⟩ : ∃ z, x = bandCG.getD i 0 + z :=
                  Nat.exists_eq_add_of_le hgi
                have eL : (bandCG.getD i 0 - 1) * (bandCG.getD i 0 + z)
                    = (bandCG.getD i 0 + z) * bandCG.getD i 0 - (bandCG.getD i 0 + z) := by
                  rw [Nat.sub_mul, Nat.one_mul]
                  ring
                have eR : (bandCG.getD i 0 + z - 1) * bandCG.getD i 0
                    = (bandCG.getD i 0 + z) * bandCG.getD i 0 - bandCG.getD i 0 := by
                  rw [Nat.sub_mul, Nat.one_mul]
                rw [eL, eR]
                omega
              have hinv' : (P * x) * bandCTD (i + 1) ≤ (Q * (x - 1)) * bandCTN (i + 1) := by
                rw [bandCTD_succ, bandCTN_succ]
                calc (P * x) * (bandCTD i * (bandCG.getD i 0 - 1))
                    = (P * bandCTD i) * (bandCG.getD i 0 - 1) * x := by ring
                  _ ≤ (Q * bandCTN i) * (bandCG.getD i 0 - 1) * x :=
                      Nat.mul_le_mul_right x (Nat.mul_le_mul hinv (Nat.le_refl _))
                  _ = (Q * bandCTN i) * ((bandCG.getD i 0 - 1) * x) := by ring
                  _ ≤ (Q * bandCTN i) * ((x - 1) * bandCG.getD i 0) :=
                      Nat.mul_le_mul_left (Q * bandCTN i) hgx
                  _ = (Q * (x - 1)) * (bandCTN i * bandCG.getD i 0) := by ring
              have heq' : C * (P * x) * (y :: ys).prod * w =
                  2 * D * (Q * (x - 1)) * ((y :: ys).map (· - 1)).prod * (w - 1) + 1 := by
                have h1 : (x :: y :: ys).prod = x * (y :: ys).prod := by simp
                have h2 : ((x :: y :: ys).map (· - 1)).prod =
                    (x - 1) * ((y :: ys).map (· - 1)).prod := by simp
                rw [h1, h2] at heq
                have e1 : C * (P * x) * (y :: ys).prod * w =
                    C * P * (x * (y :: ys).prod) * w := by ring
                have e2 : 2 * D * (Q * (x - 1)) * ((y :: ys).map (· - 1)).prod * (w - 1) + 1 =
                    2 * D * Q * ((x - 1) * ((y :: ys).map (· - 1)).prod) * (w - 1) + 1 := by ring
                rw [e1, e2]
                exact heq
              have hwx' : ∀ z ∈ (y :: ys), z < w :=
                fun z hz => hwx z (List.mem_cons.mpr (Or.inr hz))
              have h41' : ∀ z ∈ (y :: ys), 41 ≤ z :=
                fun z hz => h41 z (List.mem_cons.mpr (Or.inr hz))
              have hpr' : ∀ z ∈ (y :: ys), Nat.Prime z :=
                fun z hz => hpr z (List.mem_cons.mpr (Or.inr hz))
              have hchild : BandCNodeSol m C D f (i + 1) x (P * x) (Q * (x - 1)) :=
                ⟨y :: ys, w, hlen', h41', hpr', hgap', hprev', hpw, hwx', heq', hinv', hgi'⟩
              exact ih (i + 1) x (P * x) (Q * (x - 1)) (by omega) h1f (by omega) hres'' hchild
            by_cases hclt : cap < 1000000
            · have hxmin : x ≤ min bnd cap := le_min hxbnd (hxcap_imp hclt)
              by_cases hhi : lo > min bnd cap
              · omega
              · have hstep : bandCRecDiv m C D (f + 1) i prev P Q =
                  (let xs := (List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime
                   let results := xs.map (fun x => bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1)))
                   (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)) := by
                  simp [bandCRecDiv, ← hk, ← hlo, ← hX0d, ← hkpd, ← hbnd, hex, hcdB, hokB,
                    hf0b, hclt, hhi]
                rw [hstep] at hrun
                have hrun' : (((List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime).map
                  (fun x => bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1)))).all Prod.fst = true := hrun
                exact hfinalDiv (min bnd cap) (by omega) hxmin hrun'
            · by_cases hhi : lo > bnd
              · omega
              · have hstep : bandCRecDiv m C D (f + 1) i prev P Q =
                  (let xs := (List.range' lo (bnd - lo + 1)).filter Nat.Prime
                   let results := xs.map (fun x => bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1)))
                   (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)) := by
                  simp [bandCRecDiv, ← hk, ← hlo, ← hX0d, ← hkpd, ← hbnd, hex, hcdB, hokB,
                    hf0b, hclt, hhi]
                rw [hstep] at hrun
                have hrun' : (((List.range' lo (bnd - lo + 1)).filter Nat.Prime).map
                  (fun x => bandCRecDiv m C D f (i + 1) x (P * x) (Q * (x - 1)))).all Prod.fst = true := hrun
                exact hfinalDiv bnd hlo_bnd' hxbnd hrun'
