-- (t387) gapCheckDiv + table + soundness lemmas.

import BandCFacEntry
import GapCheckBase
import bandC_k2_dfs_core
import facTablePart_00
import facTablePart_01
import facTablePart_02
import facTablePart_03
import facTablePart_04
import facTablePart_05
import facTablePart_06
import facTablePart_07
import facTablePart_08
import facTablePart_09
import facTablePart_10
import facTablePart_11
import facTablePart_12
import facTablePart_13
import facTablePart_14
import facTablePart_15
import facTablePart_16
import facTablePart_17
import facTablePart_18
import facTablePart_19
import facTablePart_20
import facTablePart_21
import facTablePart_22
import facTablePart_23
import facTablePart_24
import facTablePart_25
import facTablePart_26
import facTablePart_27
import facTablePart_28
import facTablePart_29
import facTablePart_30
import facTablePart_31
import facTablePart_32
import facTablePart_33
import facTablePart_34
import facTablePart_35

def BandCFacTable : List BandCFacEntry := facTablePart_00 ++ facTablePart_01 ++ facTablePart_02 ++ facTablePart_03 ++ facTablePart_04 ++ facTablePart_05 ++ facTablePart_06 ++ facTablePart_07 ++ facTablePart_08 ++ facTablePart_09 ++ facTablePart_10 ++ facTablePart_11 ++ facTablePart_12 ++ facTablePart_13 ++ facTablePart_14 ++ facTablePart_15 ++ facTablePart_16 ++ facTablePart_17 ++ facTablePart_18 ++ facTablePart_19 ++ facTablePart_20 ++ facTablePart_21 ++ facTablePart_22 ++ facTablePart_23 ++ facTablePart_24 ++ facTablePart_25 ++ facTablePart_26 ++ facTablePart_27 ++ facTablePart_28 ++ facTablePart_29 ++ facTablePart_30 ++ facTablePart_31 ++ facTablePart_32 ++ facTablePart_33 ++ facTablePart_34 ++ facTablePart_35


private def facMatch (e : BandCFacEntry) (C D P Q lo hi k : ℕ) : Bool :=
  decide (e.C = C) && decide (e.D = D) && decide (e.P = P) && decide (e.Q = Q) &&
  decide (e.lo = lo) && decide (e.hi = hi) && decide (e.k = k)

def gapCheckDiv (C D P Q lo hi : ℕ) : Bool :=
  match BandCFacTable.findSome? (fun e =>
      if facMatch e C D P Q lo hi (2 * D * Q - C * P) then some e else none) with
  | some e => t385_gapCheckBool e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe
  | none => false

theorem findSome?_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (b : β), l.findSome? f = some b → ∃ a ∈ l, f a = some b := by
  intro l
  induction l with
  | nil =>
      intro b h
      exact Option.noConfusion h
  | cons a l ih =>
      intro b h
      have hdef : (a :: l).findSome? f =
          match f a with | some b' => some b' | none => l.findSome? f := rfl
      rw [hdef] at h
      cases hfa : f a with
      | some b' =>
          have hbb : b' = b := by injection h with h2; exact h2
          exact ⟨a, List.mem_cons_self a l, by rw [hfa, hbb]⟩
      | none =>
          have h' : l.findSome? f = some b := by simpa [hfa] using h
          obtain ⟨c, hc, hc'⟩ := ih b h'
          exact ⟨c, List.mem_cons_of_mem a hc, hc'⟩

-- leafFound -> Dn | N0 : VERBATIM t16-r4 probe_t382_bridge (c), restated on the CORE
-- bandC_leafFound (syntactically identical body to the probe's bandC_leafFound').
theorem bandC_leafFound_dvd_N0 (C D P Q x : ℕ)
    (hC : C * P < 2 * D * Q) (hD : 0 < D) (hQ : 0 < Q) (hx2 : 2 ≤ x)
    (hN : (2 * D * Q - C * P) * (2 * D * Q + 1) ≤ 4 * (D * Q) ^ 2) :
    bandC_leafFound C D P Q x = true →
    ∃ w, w * ((2 * D * Q - C * P) * x - 2 * D * Q) = 2 * D * Q * (x - 1) - 1 ∧
      ((2 * D * Q - C * P) * x - 2 * D * Q) ∣
        (4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) := by
  intro h
  simp only [bandC_leafFound] at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  set P2 := P * x with hP2d
  set Q2 := Q * (x - 1) with hQ2d
  set E := 2 * D * Q2 with hEd
  set Dn := E - C * P2 with hDnd
  set wc := (E - 1) / Dn with hWcd
  have hEpos : 1 ≤ E := by omega
  have hCPx_le : C * P2 ≤ E := by omega
  have hE1 : E - 1 = wc * Dn := by
    have hdm : Dn ∣ E - 1 := Nat.dvd_of_mod_eq_zero h1
    rw [hWcd]
    exact (Nat.div_mul_cancel hdm).symm
  have hE : E = 2 * D * Q * (x - 1) := by
    rw [hEd, hQ2d]
    ring
  have hDne : Dn = (2 * D * Q - C * P) * x - 2 * D * Q := by
    have e1 : 2 * D * (Q * (x - 1)) = 2 * D * Q * x - 2 * D * Q := by
      rw [← Nat.mul_assoc, mul_tsub, mul_one]
    have e2 : (2 * D * Q - C * P) * x = 2 * D * Q * x - C * P * x := tsub_mul ..
    have e3 : C * P2 = C * P * x := by rw [hP2d, ← Nat.mul_assoc]
    rw [hDnd, hEd, hQ2d, e1, e2, e3]
    omega
  have hDnz : (Dn : ℤ) = (E : ℤ) - (C : ℤ) * (P : ℤ) * (x : ℤ) := by
    have hcast : ((E - C * P2 : ℕ) : ℤ) = (E : ℤ) - (C : ℤ) * (P : ℤ) * (x : ℤ) := by
      rw [Int.ofNat_sub hCPx_le]
      push_cast
      rw [hP2d]
      push_cast
      ring
    rw [hDnd]
    exact hcast
  have hEx : E = 2 * D * Q * x - 2 * D * Q := by
    rw [hE, mul_tsub, mul_one]
  have hx1 : 1 ≤ x := by omega
  have hle : 2 * D * Q ≤ 2 * D * Q * x := by
    have h1 : 2 * D * Q * 1 ≤ 2 * D * Q * x := by gcongr
    simpa using h1
  have hEz : (E : ℤ) = 2 * (D : ℤ) * (Q : ℤ) * (x : ℤ) - 2 * (D : ℤ) * (Q : ℤ) := by
    have hcast : ((2 * D * Q * x - 2 * D * Q : ℕ) : ℤ)
        = 2 * (D : ℤ) * (Q : ℤ) * (x : ℤ) - 2 * (D : ℤ) * (Q : ℤ) := by
      rw [Int.ofNat_sub hle]
      push_cast
      ring
    rw [hEx]
    exact hcast
  have hA' : (2 * D * Q - C * P) * (E - 1)
      = (4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) + 2 * D * Q * Dn := by
    have hz : (((2 * D * Q - C * P) * (E - 1) : ℕ) : ℤ)
        = ((((4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) + 2 * D * Q * Dn) : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      rw [Int.ofNat_sub hEpos, Int.ofNat_sub hN]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [Int.ofNat_sub hC.le]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linear_combination (-(2 * (D : ℤ) * (Q : ℤ))) * hDnz + (-(C : ℤ) * (P : ℤ)) * hEz
    exact_mod_cast hz
  have hB : (2 * D * Q - C * P) * wc * Dn
      = (4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)) + 2 * D * Q * Dn := by
    have hB0 := hA'
    rw [hE1] at hB0
    rw [mul_assoc]
    exact hB0
  refine ⟨wc, ?_, ?_⟩
  · rw [← hDne, ← hE]
    exact hE1.symm
  · use (2 * D * Q - C * P) * wc - 2 * D * Q
    have hgoal : 4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1)
        = Dn * ((2 * D * Q - C * P) * wc - 2 * D * Q) := by
      have e1 : Dn * ((2 * D * Q - C * P) * wc) = (2 * D * Q - C * P) * wc * Dn := by ring
      have e2 : Dn * (2 * D * Q) = 2 * D * Q * Dn := by ring
      rw [mul_tsub, e1, e2]
      omega
    rw [← hDne]
    exact hgoal

theorem gapCheckDiv_sound (C D P Q lo hi : ℕ) :
    gapCheckDiv C D P Q lo hi = true →
    ∀ x w, lo ≤ x → x ≤ hi → Nat.Prime x → 41 ≤ x →
      C * P < 2 * D * Q → 0 < D → 0 < Q →
      (2 * D * Q - C * P) * (2 * D * Q + 1) ≤ 4 * (D * Q) ^ 2 →
      C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 → x < w → False := by
  intro hdiv x w hlo hhi hpx hx41 hkpos hDpos hQpos hN heq hwx
  set k := 2 * D * Q - C * P with hk
  -- Step 1: fail-closed table lookup.
  have hlookup : ∃ e ∈ BandCFacTable,
      e.C = C ∧ e.D = D ∧ e.P = P ∧ e.Q = Q ∧ e.lo = lo ∧ e.hi = hi ∧
      e.k = k ∧ t385_gapCheckBool e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe = true := by
    have hdef : gapCheckDiv C D P Q lo hi =
        (match BandCFacTable.findSome? (fun e =>
            if facMatch e C D P Q lo hi (2 * D * Q - C * P) then some e else none) with
         | some e => t385_gapCheckBool e.C e.D e.P e.Q e.lo e.hi e.k e.N0 e.pe
         | none => false) := rfl
    rw [hdef] at hdiv
    cases hs : BandCFacTable.findSome? (fun e =>
        if facMatch e C D P Q lo hi (2 * D * Q - C * P) then some e else none) with
    | some e =>
        obtain ⟨a, ha, hfa⟩ := findSome?_some _ BandCFacTable e hs
        dsimp only at hfa
        split at hfa with
        | isTrue hmatch =>
            have hfc : decide (a.C = C) ∧ decide (a.D = D) ∧ decide (a.P = P) ∧
                decide (a.Q = Q) ∧ decide (a.lo = lo) ∧ decide (a.hi = hi) ∧
                decide (a.k = 2 * D * Q - C * P) = true := by
              simpa [facMatch, Bool.and_eq_true] using hmatch
            simp only [decide_eq_true_iff] at hfc
            obtain ⟨hCe, hDe, hPe, hQe, hloe, hgie, hke⟩ := hfc
            exact ⟨a, ha, hCe, hDe, hPe, hQe, hloe, hgie, hke, hdiv⟩
        | isFalse hmatch =>
            exact absurd hdiv (by simp [hmatch])
    | none =>
        exact absurd hdiv (by simp [hs])
  obtain ⟨a, ha, hCe, hDe, hPe, hQe, hloe, hgie, hke, hgap⟩ := hlookup
  -- Step 2: gapCheckBool = true -> prod == N0 and cascade empty.
  have hgb : ((a.pe.map (fun x => x.1 ^ x.2)).prod == a.N0) &&
      (List.all (bandEnumPow a.pe)
        (fun d => !t385_cascadeBool C D P Q lo hi k d)) = true := by
  sorry
  -- Step 3: leafFound x = true from the leaf equation.
  sorry

