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
      simp [List.findSome?] at h
  | cons a l ih =>
      intro b h
      have hdef : (a :: l).findSome? f =
          match f a with | some b' => some b' | none => l.findSome? f := rfl
      rw [hdef] at h
      cases hfa : f a with
      | some b' =>
          have h' : some b' = some b := by simpa [hfa] using h
          have hbb : b' = b := by injection h'
          exact ⟨a, by simp, by rw [hfa, hbb]⟩
      | none =>
          have h' : l.findSome? f = some b := by simpa [hfa] using h
          obtain ⟨c, hc, hc'⟩ := ih b h'
          exact ⟨c, List.mem_cons_of_mem a hc, hc'⟩

-- leafFound -> Dn | N0 : VERBATIM t16-r4 probe_t382_bridge (c), restated on the CORE
-- bandC_leafFound (syntactically identical body to the probe's bandC_leafFound').
theorem bandC_leafFound_dvd_N0 (C D P Q x : ℕ)
    (hC : C * P < 2 * D * Q) (_hD : 0 < D) (_hQ : 0 < Q) (hx2 : 2 ≤ x)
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
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      rw [Int.ofNat_sub hEpos, Int.ofNat_sub hN]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [Int.ofNat_sub hC.le]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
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

private theorem bandE_bound (D Q x : ℕ) (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hx : 40 ≤ x - 1) :
    80 ≤ 2 * D * Q * (x - 1) := by
  have h1 : 1 ≤ D * Q := Nat.mul_le_mul hD hQ
  have h2 : 2 ≤ 2 * (D * Q) := Nat.mul_le_mul_left 2 h1
  have h3 : 2 * (D * Q) * 40 ≤ 2 * (D * Q) * (x - 1) :=
    Nat.mul_le_mul_left (2 * (D * Q)) hx
  have h4 : 80 ≤ 2 * (D * Q) * 40 := by
    have := Nat.mul_le_mul_right 40 h2
    simpa using this
  calc 80 ≤ 2 * (D * Q) * 40 := h4
    _ ≤ 2 * (D * Q) * (x - 1) := h3
    _ = 2 * D * Q * (x - 1) := by ring

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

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
        cases hfac : facMatch a C D P Q lo hi (2 * D * Q - C * P) with
        | true =>
            rw [hfac] at hfa
            have hfa' : some a = some e := by simpa using hfa
            have hae : a = e := by injection hfa'
            have hgap2 : t385_gapCheckBool e.C e.D e.P e.Q e.lo e.hi e.k e.N0
                e.pe = true := by
              have h2 : (match BandCFacTable.findSome?
                    (fun e => if facMatch e C D P Q lo hi
                        (2 * D * Q - C * P) = true then some e else none) with
                  | some e' => t385_gapCheckBool e'.C e'.D e'.P e'.Q e'.lo
                      e'.hi e'.k e'.N0 e'.pe
                  | none => false) = true := hdiv
              rw [hs] at h2
              exact h2
            rw [← hae] at hgap2
            have hfc0 : (((((a.C = C ∧ a.D = D) ∧ a.P = P) ∧ a.Q = Q) ∧
                a.lo = lo) ∧ a.hi = hi) ∧ a.k = 2 * D * Q - C * P := by
              simpa [facMatch, Bool.and_eq_true] using hfac
            have hfc : a.C = C ∧ a.D = D ∧ a.P = P ∧ a.Q = Q ∧ a.lo = lo ∧
                a.hi = hi ∧ a.k = 2 * D * Q - C * P := by
              tauto
            obtain ⟨hCe, hDe, hPe, hQe, hloe, hgie, hke⟩ := hfc
            exact ⟨a, ha, hCe, hDe, hPe, hQe, hloe, hgie, hke, hgap2⟩
        | false =>
            rw [hfac] at hfa
            simp at hfa
    | none =>
        exact absurd hdiv (by simp [hs])
  obtain ⟨a, ha, hCe, hDe, hPe, hQe, hloe, hgie, hke, hgap⟩ := hlookup
  -- Step 2: gapCheckBool = true -> (prod == N0) && cascade-empty (def unfold + field eqs).
  have hgb : (((a.pe.map (fun x => x.1 ^ x.2)).prod == a.N0) &&
      (List.all (bandEnumPow a.pe)
        (fun d => !t385_cascadeBool C D P Q lo hi k d))) = true := by
    simp only [t385_gapCheckBool] at hgap
    rwa [hCe, hDe, hPe, hQe, hloe, hgie, hke] at hgap
  rw [Bool.and_eq_true] at hgb
  obtain ⟨hbeq, hall⟩ := hgb
  have hprod : (a.pe.map (fun x => x.1 ^ x.2)).prod = a.N0 := by
    rwa [Nat.beq_eq_true_eq] at hbeq
  -- Step 3: leaf equation -> leafFound x = true -> Dn | prod pe -> cascade contradiction.
  -- 3a. C * P < 2 * D * Q is forced by the leaf equation.
  have hC : C * P < 2 * D * Q := by
    by_contra hge
    push Not at hge
    have hw42 : 42 ≤ w := by omega
    have h1 : 2 * D * Q * x * w ≤ C * (P * x) * w := by
      have h2 : 2 * D * Q * x ≤ C * (P * x) := by
        have e : C * (P * x) = (C * P) * x := by ring
        rw [e]
        exact Nat.mul_le_mul_right x hge
      exact Nat.mul_le_mul_right _ h2
    have h4 : (x - 1) * (w - 1) + 1 ≤ x * w := by
      have e1 : (x - 1) * (w - 1) = x * w - w - (x - 1) := by
        calc (x - 1) * (w - 1) = (x - 1) * w - (x - 1) * 1 := by
              rw [mul_tsub]
          _ = (x - 1) * w - (x - 1) := by rw [Nat.mul_one]
          _ = (x * w - 1 * w) - (x - 1) := by rw [Nat.sub_mul]
          _ = x * w - w - (x - 1) := by rw [Nat.one_mul]
      rw [e1]
      have hle : w + (x - 1) ≤ x * w := by
        have h1 : w + (x - 1) ≤ w + x := by omega
        have h2 : w + x ≤ x * w := by
          have hw1 : 1 ≤ w := by omega
          have e1' : x * w = x + x * (w - 1) := by
            calc x * w = x * (1 + (w - 1)) := by
                  rw [show 1 + (w - 1) = w from by omega]
              _ = x * 1 + x * (w - 1) := by rw [Nat.mul_add]
              _ = x + x * (w - 1) := by rw [Nat.mul_one]
          have e2 : x * (w - 1) ≥ w := by
            have e3 : 41 * (w - 1) ≥ w := by
              have : 41 * (w - 1) = 41 * w - 41 := by rw [mul_tsub, Nat.mul_one]
              omega
            calc x * (w - 1) ≥ 41 * (w - 1) := by gcongr
              _ ≥ w := e3
          omega
        omega
      omega
    have h6 : (x - 1) * (w - 1) ≤ x * w - 1 := by omega
    have h8 : 2 * D * Q * (x * w - 1) = 2 * D * Q * x * w - 2 * D * Q := by
      rw [mul_tsub]; ring
    have h3 : 2 * D * (Q * (x - 1)) * (w - 1) + 1
        ≤ 2 * D * Q * x * w - 2 * D * Q + 1 := by
      calc 2 * D * (Q * (x - 1)) * (w - 1) + 1
          = 2 * D * Q * ((x - 1) * (w - 1)) + 1 := by ring
        _ ≤ 2 * D * Q * (x * w - 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left (2 * D * Q) h6) 1
        _ = (2 * D * Q * x * w - 2 * D * Q) + 1 := by rw [h8]
    have h9 : 2 * D * Q * x * w ≤ 2 * D * Q * x * w - 2 * D * Q + 1 := by
      calc 2 * D * Q * x * w ≤ C * (P * x) * w := h1
        _ = 2 * D * (Q * (x - 1)) * (w - 1) + 1 := heq
        _ ≤ 2 * D * Q * x * w - 2 * D * Q + 1 := h3
    have h10 : 2 * D * Q ≤ 1 := by
      have hle2 : 2 * D * Q ≤ 2 * D * Q * x * w := by
        have hx1 : 1 ≤ x := by omega
        have hw1 : 1 ≤ w := by omega
        have s1 : 2 * D * Q ≤ 2 * D * Q * x := by
          have := Nat.mul_le_mul_left (2 * D * Q) hx1
          simpa using this
        have s2 : 2 * D * Q * x ≤ 2 * D * Q * x * w := by
          have := Nat.mul_le_mul_left (2 * D * Q * x) hw1
          simpa using this
        omega
      omega
    have h11 : 2 ≤ 2 * D * Q := by
      have hD1 : 1 ≤ D := by omega
      have hQ1 : 1 ≤ Q := by omega
      have hDQ : 1 ≤ D * Q := Nat.mul_le_mul hD1 hQ1
      calc 2 = 2 * 1 := by ring
        _ ≤ 2 * (D * Q) := Nat.mul_le_mul_left 2 hDQ
        _ = 2 * D * Q := by ring
    omega
  -- 3b. bandC_leafFound C D P Q x = true.
  have hx2 : 2 ≤ x := by omega
  set P2 := P * x with hP2d
  set Q2 := Q * (x - 1) with hQ2d
  set E := 2 * D * Q2 with hEd
  set Dn := E - C * P2 with hDnd
  set wc := (E - 1) / Dn with hWcd
  have hE80 : 80 ≤ E := by
    rw [hEd, hQ2d]
    have hle := bandE_bound D Q x (by omega) (by omega) (by omega)
    have e : 2 * D * Q * (x - 1) = 2 * D * (Q * (x - 1)) := by ring
    omega
  have hE1 : 1 ≤ E := by omega
  have hCPx_le : C * P2 ≤ E := by
    have h3 : E * (w - 1) + 1 ≤ E * (w - 1) + E := by omega
    have h4 : E * (w - 1) + E = E * w := by
      have hwp : w - 1 + 1 = w := by omega
      calc E * (w - 1) + E = E * (w - 1) + E * 1 := by ring
        _ = E * (w - 1 + 1) := (Nat.mul_add E (w - 1) 1).symm
        _ = E * w := by rw [hwp]
    have h1 : C * P2 * w ≤ E * w := by omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega : 0 < w)
  have hwDn : w * Dn = E - 1 := by
    have e1 : E * (w - 1) = E * w - E := by rw [mul_tsub, Nat.mul_one]
    have h2 : C * P2 * w = E * w - E + 1 := by rw [← e1]; exact heq
    have e3 : w * Dn = E * w - C * P2 * w := by
      rw [hDnd, Nat.mul_comm, tsub_mul]
    rw [e3]
    have hX : E ≤ E * w := by
      calc E = E * 1 := by ring
        _ ≤ E * w := Nat.mul_le_mul_left E (by omega : 1 ≤ w)
    omega
  have hDn0 : 0 < Dn := by
    by_contra hc
    have hDn0' : Dn = 0 := by omega
    have hE1' : E - 1 = 0 := by rw [← hwDn, hDn0']; simp
    omega
  have hwc : wc = w := by
    rw [hWcd]
    refine Nat.div_eq_of_eq_mul_right hDn0 ?_
    rw [Nat.mul_comm]
    exact hwDn.symm
  have hlf : bandC_leafFound C D P Q x = true := by
    simp only [bandC_leafFound]
    rw [decide_eq_true_iff]
    simp only [← hP2d, ← hQ2d, ← hEd, ← hDnd, ← hWcd]
    refine ⟨hDn0, ?_, ?_, by rw [hwc]; exact hwx⟩
    · have hdvd1 : Dn ∣ E - 1 :=
        ⟨w, by rw [Nat.mul_comm]; exact hwDn.symm⟩
      exact Nat.mod_eq_zero_of_dvd hdvd1
    · rw [hwc]; exact heq
  -- 3c. table entry -> Dn | prod pe -> cascade Dn both false and true.
  obtain ⟨w', hw1', c, hc⟩ :=
    bandC_leafFound_dvd_N0 C D P Q x hC hDpos hQpos hx2 hN hlf
  have hDne : Dn = k * x - 2 * D * Q := by
    have e1 : 2 * D * (Q * (x - 1)) = 2 * D * Q * x - 2 * D * Q := by
      rw [← Nat.mul_assoc, mul_tsub, mul_one]
    have e2 : (2 * D * Q - C * P) * x = 2 * D * Q * x - C * P * x := tsub_mul ..
    have e3 : C * P2 = C * P * x := by rw [hP2d, ← Nat.mul_assoc]
    rw [hDnd, hEd, hQ2d, e1, e2, e3]
    have hle : 2 * D * Q ≤ 2 * D * Q * x := by
      have hx1 : 1 ≤ x := by omega
      have h1 := Nat.mul_le_mul_left (2 * D * Q) hx1
      simpa using h1
    have hBle : C * P * x ≤ 2 * D * Q * x - 2 * D * Q := by
      have hcp := hCPx_le
      rw [hEd, hQ2d, e1, hP2d] at hcp
      have e4 : C * (P * x) = C * P * x := by ring
      rw [e4] at hcp
      exact hcp
    omega
  have hk0 : 0 < k := by rw [hk]; omega
  have hkmul : Dn + 2 * D * Q = k * x := by
    have h1 : 2 * D * Q < k * x := by
      by_contra hle
      have hsub : k * x - 2 * D * Q = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hDn0'' : Dn = 0 := by omega
      omega
    omega
  have hxD : (Dn + 2 * D * Q) / k = x := by
    rw [hkmul]
    exact Nat.div_eq_of_eq_mul_right hk0 (show k * x = k * x from rfl)
  have hN0e : a.N0 = 4 * (D * Q) ^ 2 - k * (2 * D * Q + 1) := by
    have := a.heq
    rw [hDe, hQe, hke] at this
    exact this
  have hdvd : Dn ∣ (a.pe.map (fun x => x.1 ^ x.2)).prod := by
    rw [hprod, hN0e]
    use c
    have e2 : ((2 * D * Q - C * P) * x - 2 * D * Q) * c = Dn * c :=
      congrArg (fun t => t * c) hDne.symm
    calc 4 * (D * Q) ^ 2 - k * (2 * D * Q + 1)
        = 4 * (D * Q) ^ 2 - (2 * D * Q - C * P) * (2 * D * Q + 1) := by rfl
      _ = ((2 * D * Q - C * P) * x - 2 * D * Q) * c := hc
      _ = Dn * c := e2
  have hmem : Dn ∈ bandEnumPow a.pe :=
    bandEnumPow_complete a.pe a.hprime Dn hdvd
  have hallDn : (!t385_cascadeBool C D P Q lo hi k Dn) = true :=
    List.all_eq_true.mp hall Dn hmem
  have hcf : t385_cascadeBool C D P Q lo hi k Dn = false := by
    cases hc2 : t385_cascadeBool C D P Q lo hi k Dn with
    | true => simp [hc2] at hallDn
    | false => rfl
  have hct : t385_cascadeBool C D P Q lo hi k Dn = true := by
    simp only [t385_cascadeBool]
    rw [show (Dn + 2 * D * Q) / k = x from hxD]
    have h_ap : ((Dn + 2 * D * Q) % k == 0) = true := by
      rw [Nat.beq_eq_true_eq, hkmul]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right k x)
    have h_rng : (decide (lo ≤ x) && decide (x ≤ hi)) = true := by
      rw [Bool.and_eq_true]
      exact ⟨by rwa [decide_eq_true_iff], by rwa [decide_eq_true_iff]⟩
    have h_prm : decide (Nat.Prime x) = true := by rwa [decide_eq_true_iff]
    have h_wgt : decide (x * Dn < (2 * D) * Q * (x - 1) - 1) = true := by
      rw [decide_eq_true_iff]
      have hEE : (2 * D) * Q * (x - 1) = E := by rw [hEd, hQ2d]; ring
      rw [hEE, ← hwDn]
      exact Nat.mul_lt_mul_of_pos_right (by omega : x < w) hDn0
    simp [h_ap, h_rng, h_prm, h_wgt]
  rw [hct] at hcf
  simp at hcf

