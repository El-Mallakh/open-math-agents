-- fac_part_mini.lean (t387): probe table (2 nodes, hprime decide/native_decide).

import BandCFacEntry

private theorem hprime_0 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (31, 1), (1033, 1), (1423, 1), (2591, 1), (7457, 1), (9907, 1), (36073, 1), (115601, 1), (444109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide

private theorem hprime_1 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (229, 1), (587, 1), (25163, 1), (25469, 1), (204923, 1), (2023547, 1), (2088139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide
  · exact by native_decide

def facTablePart_mini : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 125680580041, Q := 119638713600, lo := 1871999, hi := 3743995, k := 8396655569785, N0 := 247072006912852260640047456446133294215, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (31, 1), (1033, 1), (1423, 1), (2591, 1), (7457, 1), (9907, 1), (36073, 1), (115601, 1), (444109, 1)], hprime := hprime_0, heq := rfl },
  { C := 3380195, D := 1824768, P := 2540674900787, Q := 2353173338880, lo := 604014, hi := 1208024, k := 14218217046215, N0 := 73753464123722862774036821319118044985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (229, 1), (587, 1), (25163, 1), (25469, 1), (204923, 1), (2023547, 1), (2088139, 1)], hprime := hprime_1, heq := rfl }]
