-- fac_part_22.lean (t387): gap-table entries 8800..9199 (400 entries).
-- hprime_8800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

import BandCFacEntry
import gen.gen_t386_facp_00
import gen.gen_t386_facp_01
import gen.gen_t386_facp_02
import gen.gen_t386_facp_03
import gen.gen_t386_facp_04
import gen.gen_t386_facp_05
import gen.gen_t386_facp_06
import gen.gen_t386_facp_07
import gen.gen_t386_facp_08
import gen.gen_t386_facp_09
import gen.gen_t386_facp_10
import gen.gen_t386_facp_11
import gen.gen_t386_facp_12
import gen.gen_t386_facp_13
import gen.gen_t386_facp_14
import gen.gen_t386_facp_15
import gen.gen_t386_facp_16
import gen.gen_t386_facp_17
import gen.gen_t386_facp_18
import gen.gen_t386_facp_19
import gen.gen_t386_facp_20
import gen.gen_t386_facp_21
import gen.gen_t386_facp_22
import gen.gen_t386_facp_23
import gen.gen_t386_facp_24
import gen.gen_t386_facp_25
import gen.gen_t386_facp_26
import gen.gen_t386_facp_27
import gen.gen_t386_facp_28
import gen.gen_t386_facp_29
import gen.gen_t386_facp_30
import gen.gen_t386_facp_31

private theorem hprime_8800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3209, 1), (516991, 1), (58573385575398468655633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3209
  · exact FacP5.primeP516991
  · exact FacP24.primeP58573385575398468655633

private theorem hprime_8801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (467, 1), (347177921, 1), (442991947768054144249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP10.primeP347177921
  · exact FacP23.primeP442991947768054144249

private theorem hprime_8802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (240989179859, 1), (6854511347614953045251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP240989179859
  · exact FacP24.primeP6854511347614953045251

private theorem hprime_8803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (9311, 1), (27417460859, 1), (77948412897416077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP9311
  · exact FacP13.primeP27417460859
  · exact FacP20.primeP77948412897416077

private theorem hprime_8804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (22153, 1), (44084534481803525269972283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP22153
  · exact FacP26.primeP44084534481803525269972283

private theorem hprime_8805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2287, 1), (1977573154399, 1), (19874509556156579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2287
  · exact FacP16.primeP1977573154399
  · exact FacP20.primeP19874509556156579

private theorem hprime_8806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (517501, 1), (3190974336348176735492838559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP517501
  · exact FacP27.primeP3190974336348176735492838559

private theorem hprime_8807 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (3673, 1), (94799479514346543545911131409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP3673
  · exact FacP28.primeP94799479514346543545911131409

private theorem hprime_8808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (307, 1), (2287, 1), (408677, 1), (1148171, 1), (172807052475047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP2287
  · exact FacP5.primeP408677
  · exact FacP6.primeP1148171
  · exact FacP18.primeP172807052475047

private theorem hprime_8809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (157, 1), (5591, 1), (283979, 1), (13809709, 1), (11153549871209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP5591
  · exact FacP4.primeP283979
  · exact FacP8.primeP13809709
  · exact FacP16.primeP11153549871209

private theorem hprime_8810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (4302203, 1), (59757617, 1), (6052210154505799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP7.primeP4302203
  · exact FacP9.primeP59757617
  · exact FacP19.primeP6052210154505799

private theorem hprime_8811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1049, 1), (1709, 1), (2971, 1), (44273053965692995526357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP0.primeP1709
  · exact FacP0.primeP2971
  · exact FacP24.primeP44273053965692995526357

private theorem hprime_8812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3341817619291523, 1), (493887974343269393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3341817619291523
  · exact FacP21.primeP493887974343269393

private theorem hprime_8813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (863, 1), (28587756083, 1), (5145644238235960307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP13.primeP28587756083
  · exact FacP22.primeP5145644238235960307

private theorem hprime_8814 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (16189, 1), (108080257123, 1), (90465794719247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP16189
  · exact FacP14.primeP108080257123
  · exact FacP17.primeP90465794719247

private theorem hprime_8815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (4021, 1), (7742483181323480790586654393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4021
  · exact FacP27.primeP7742483181323480790586654393

private theorem hprime_8816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (31657455804641, 1), (106148557746027319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP17.primeP31657455804641
  · exact FacP20.primeP106148557746027319

private theorem hprime_8817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (386891, 1), (203188896397, 1), (2998303924429531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP386891
  · exact FacP14.primeP203188896397
  · exact FacP19.primeP2998303924429531

private theorem hprime_8818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1371015377, 1), (1203195492284618838348457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1371015377
  · exact FacP25.primeP1203195492284618838348457

private theorem hprime_8819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (19, 1), (29, 1), (53, 1), (5521, 1), (30893, 1), (599303, 1), (321821240990681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP5521
  · exact FacP2.primeP30893
  · exact FacP5.primeP599303
  · exact FacP18.primeP321821240990681

private theorem hprime_8820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (500559324739, 1), (19727687052674321753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP15.primeP500559324739
  · exact FacP22.primeP19727687052674321753

private theorem hprime_8821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (370753829, 1), (1591345501, 1), (2794685244189271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP370753829
  · exact FacP11.primeP1591345501
  · exact FacP19.primeP2794685244189271

private theorem hprime_8822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1301, 1), (6635195795830208258606377849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP1301
  · exact FacP27.primeP6635195795830208258606377849

private theorem hprime_8823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (733, 1), (2053, 1), (57664505370914008762524419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP0.primeP2053
  · exact FacP26.primeP57664505370914008762524419

private theorem hprime_8824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (859, 1), (43397, 1), (84697, 1), (53016287, 1), (13113815987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP0.primeP859
  · exact FacP2.primeP43397
  · exact FacP3.primeP84697
  · exact FacP9.primeP53016287
  · exact FacP13.primeP13113815987

private theorem hprime_8825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (311, 1), (5059, 1), (25550917552429717328434271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP5059
  · exact FacP26.primeP25550917552429717328434271

private theorem hprime_8826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16640933227, 1), (91805704612120997769917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP16640933227
  · exact FacP24.primeP91805704612120997769917

private theorem hprime_8827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (194221574137, 1), (9349420307661314071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP14.primeP194221574137
  · exact FacP22.primeP9349420307661314071

private theorem hprime_8828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5189, 1), (45341764249187240629068569593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5189
  · exact FacP28.primeP45341764249187240629068569593

private theorem hprime_8829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (40165177333952640199779867546929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP40165177333952640199779867546929

private theorem hprime_8830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (686977, 1), (342380844259080284492046601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP686977
  · exact FacP27.primeP342380844259080284492046601

private theorem hprime_8831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (8951, 1), (2021024247429843006009681949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8951
  · exact FacP27.primeP2021024247429843006009681949

private theorem hprime_8832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (821, 1), (67607, 1), (318002565121, 1), (3215415982393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP3.primeP67607
  · exact FacP15.primeP318002565121
  · exact FacP16.primeP3215415982393

private theorem hprime_8833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (45613, 1), (207618535307, 1), (1068236162455349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP2.primeP45613
  · exact FacP14.primeP207618535307
  · exact FacP18.primeP1068236162455349

private theorem hprime_8834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (141843131, 1), (1684424787547, 1), (6887128158137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP141843131
  · exact FacP15.primeP1684424787547
  · exact FacP16.primeP6887128158137

private theorem hprime_8835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (44053, 1), (2708851, 1), (165436499, 1), (230871858167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP2.primeP44053
  · exact FacP6.primeP2708851
  · exact FacP10.primeP165436499
  · exact FacP14.primeP230871858167

private theorem hprime_8836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (449, 1), (3677, 1), (36071381, 1), (3664278965324796229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP0.primeP3677
  · exact FacP9.primeP36071381
  · exact FacP21.primeP3664278965324796229

private theorem hprime_8837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241363, 1), (18538906621, 1), (338902961282923393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP241363
  · exact FacP13.primeP18538906621
  · exact FacP21.primeP338902961282923393

private theorem hprime_8838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1645183007762224490423967284062039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1645183007762224490423967284062039

private theorem hprime_8839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (599, 1), (70134409, 1), (14193687197653093061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP599
  · exact FacP9.primeP70134409
  · exact FacP22.primeP14193687197653093061

private theorem hprime_8840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1644547517420641408861099166676259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1644547517420641408861099166676259

private theorem hprime_8841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (142097, 1), (1838312123, 1), (6293917779880787939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP142097
  · exact FacP12.primeP1838312123
  · exact FacP22.primeP6293917779880787939

private theorem hprime_8842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (61, 1), (4484911, 1), (17519409719603178572663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP4484911
  · exact FacP24.primeP17519409719603178572663

private theorem hprime_8843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (15616669687261, 1), (4576509533377948163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP17.primeP15616669687261
  · exact FacP22.primeP4576509533377948163

private theorem hprime_8844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (133447, 1), (32500742464961562596644403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP3.primeP133447
  · exact FacP26.primeP32500742464961562596644403

private theorem hprime_8845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (281, 1), (5854245119, 1), (142722171230950042183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP12.primeP5854245119
  · exact FacP23.primeP142722171230950042183

private theorem hprime_8846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (5466052498909, 1), (6815273492877497981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP16.primeP5466052498909
  · exact FacP22.primeP6815273492877497981

private theorem hprime_8847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (67065151, 1), (12610753719591907085123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP9.primeP67065151
  · exact FacP24.primeP12610753719591907085123

private theorem hprime_8848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4793, 1), (145559413, 1), (3726274549, 1), (632022032879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4793
  · exact FacP10.primeP145559413
  · exact FacP12.primeP3726274549
  · exact FacP15.primeP632022032879

private theorem hprime_8849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (2657, 1), (2683, 1), (24247, 1), (3213439, 1), (5612752573429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP0.primeP2683
  · exact FacP1.primeP24247
  · exact FacP7.primeP3213439
  · exact FacP16.primeP5612752573429

private theorem hprime_8850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5867, 1), (260324583359815978284643688917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5867
  · exact FacP28.primeP260324583359815978284643688917

private theorem hprime_8851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6449, 1), (254745460795585694958046720691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6449
  · exact FacP28.primeP254745460795585694958046720691

private theorem hprime_8852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (274357, 1), (315131542213199442135533333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP274357
  · exact FacP27.primeP315131542213199442135533333

private theorem hprime_8853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (113, 1), (183089, 1), (115227187953936816386393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP4.primeP183089
  · exact FacP25.primeP115227187953936816386393

private theorem hprime_8854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1051, 1), (1814737, 1), (27241401101, 1), (4516080370951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP6.primeP1814737
  · exact FacP13.primeP27241401101
  · exact FacP16.primeP4516080370951

private theorem hprime_8855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (631, 1), (464332711, 1), (37118920482256681129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP631
  · exact FacP11.primeP464332711
  · exact FacP22.primeP37118920482256681129

private theorem hprime_8856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (1231707193827247138924508969183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP28.primeP1231707193827247138924508969183

private theorem hprime_8857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (11057, 1), (174281, 1), (1147021, 1), (53149621311419849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11057
  · exact FacP4.primeP174281
  · exact FacP6.primeP1147021
  · exact FacP20.primeP53149621311419849

private theorem hprime_8858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (311, 1), (15733, 1), (30341, 1), (5216747, 1), (2520701234099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP1.primeP15733
  · exact FacP2.primeP30341
  · exact FacP7.primeP5216747
  · exact FacP16.primeP2520701234099

private theorem hprime_8859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (828431561, 1), (4394838751, 1), (1031634786037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP11.primeP828431561
  · exact FacP12.primeP4394838751
  · exact FacP15.primeP1031634786037

private theorem hprime_8860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34313, 1), (47834250569645869337803561453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34313
  · exact FacP28.primeP47834250569645869337803561453

private theorem hprime_8861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (937, 1), (17789, 1), (672233187319, 1), (20925212918861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP1.primeP17789
  · exact FacP15.primeP672233187319
  · exact FacP17.primeP20925212918861

private theorem hprime_8862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (176977, 1), (9273097881849692116353146057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP176977
  · exact FacP27.primeP9273097881849692116353146057

private theorem hprime_8863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1640596113610845918713033209478339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1640596113610845918713033209478339

private theorem hprime_8864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1640490337795809196860661076702309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1640490337795809196860661076702309

private theorem hprime_8865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (6806574960127709698153601940599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP29.primeP6806574960127709698153601940599

private theorem hprime_8866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7625237842533229, 1), (215116444394552671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP7625237842533229
  · exact FacP20.primeP215116444394552671

private theorem hprime_8867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4122736191913, 1), (13718778929359975217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP16.primeP4122736191913
  · exact FacP22.primeP13718778929359975217

private theorem hprime_8868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (1543384532873, 1), (12341370116696529767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP15.primeP1543384532873
  · exact FacP22.primeP12341370116696529767

private theorem hprime_8869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (123771503, 1), (1762524541532718547932479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP123771503
  · exact FacP25.primeP1762524541532718547932479

private theorem hprime_8870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (67, 1), (52223, 1), (245477, 1), (10984483, 1), (260570207507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP52223
  · exact FacP4.primeP245477
  · exact FacP8.primeP10984483
  · exact FacP15.primeP260570207507

private theorem hprime_8871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (379, 1), (5821, 1), (1638056929, 1), (1404451072369913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP5821
  · exact FacP11.primeP1638056929
  · exact FacP19.primeP1404451072369913

private theorem hprime_8872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2579, 1), (3559, 1), (6562058761, 1), (27215614324849009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2579
  · exact FacP0.primeP3559
  · exact FacP12.primeP6562058761
  · exact FacP20.primeP27215614324849009

private theorem hprime_8873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (71209, 1), (23018871293800923214727092801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP71209
  · exact FacP27.primeP23018871293800923214727092801

private theorem hprime_8874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1638904109770925838682573936031459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1638904109770925838682573936031459

private theorem hprime_8875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (347, 1), (15773, 1), (11836033343, 1), (588323848414781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP1.primeP15773
  · exact FacP13.primeP11836033343
  · exact FacP18.primeP588323848414781

private theorem hprime_8876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (16249, 1), (3477620712094312074567092429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP16249
  · exact FacP27.primeP3477620712094312074567092429

private theorem hprime_8877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10139, 1), (615848489, 1), (262427793878389297729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10139
  · exact FacP11.primeP615848489
  · exact FacP23.primeP262427793878389297729

private theorem hprime_8878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (93319, 1), (16995856561130263241743667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP3.primeP93319
  · exact FacP26.primeP16995856561130263241743667

private theorem hprime_8879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (6563, 1), (108674407, 1), (5232283060600912741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP6563
  · exact FacP10.primeP108674407
  · exact FacP22.primeP5232283060600912741

private theorem hprime_8880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3863, 1), (116744137, 1), (3632042495013400673969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3863
  · exact FacP10.primeP116744137
  · exact FacP24.primeP3632042495013400673969

private theorem hprime_8881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (278041, 1), (31704752651951, 1), (185789620889429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP278041
  · exact FacP17.primeP31704752651951
  · exact FacP18.primeP185789620889429

private theorem hprime_8882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (1985128241, 1), (1680255238124342503739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP12.primeP1985128241
  · exact FacP23.primeP1680255238124342503739

private theorem hprime_8883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2503, 1), (9802033883, 1), (66748305172130981911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2503
  · exact FacP13.primeP9802033883
  · exact FacP22.primeP66748305172130981911

private theorem hprime_8884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (659, 1), (6533715394639, 1), (3195994464923461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP16.primeP6533715394639
  · exact FacP19.primeP3195994464923461

private theorem hprime_8885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (661, 1), (32987, 1), (887849, 1), (1609558195041314927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP2.primeP32987
  · exact FacP5.primeP887849
  · exact FacP21.primeP1609558195041314927

private theorem hprime_8886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (201251, 1), (12524903513021, 1), (22396288747901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP201251
  · exact FacP16.primeP12524903513021
  · exact FacP17.primeP22396288747901

private theorem hprime_8887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (857, 1), (21517, 1), (147547555769, 1), (46282898292313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP1.primeP21517
  · exact FacP14.primeP147547555769
  · exact FacP17.primeP46282898292313

private theorem hprime_8888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1636790332573028147466984397131659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1636790332573028147466984397131659

private theorem hprime_8889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (10093, 1), (14983, 1), (9126613, 1), (2152210422338797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP10093
  · exact FacP1.primeP14983
  · exact FacP8.primeP9126613
  · exact FacP19.primeP2152210422338797

private theorem hprime_8890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (665560897130031807143131807451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP28.primeP665560897130031807143131807451

private theorem hprime_8891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29483, 1), (48023, 1), (2933839057, 1), (393908748380393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP29483
  · exact FacP2.primeP48023
  · exact FacP12.primeP2933839057
  · exact FacP18.primeP393908748380393

private theorem hprime_8892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (3061, 1), (5541121, 1), (8949937, 1), (1938207824117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP3061
  · exact FacP7.primeP5541121
  · exact FacP8.primeP8949937
  · exact FacP16.primeP1938207824117

private theorem hprime_8893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (233691368262814294231159965008027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP233691368262814294231159965008027

private theorem hprime_8894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4943, 1), (43049, 1), (53231, 1), (201253867, 1), (717469416431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4943
  · exact FacP2.primeP43049
  · exact FacP2.primeP53231
  · exact FacP10.primeP201253867
  · exact FacP15.primeP717469416431

private theorem hprime_8895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1831, 1), (893240153454591744461836392869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1831
  · exact FacP28.primeP893240153454591744461836392869

private theorem hprime_8896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (2879, 1), (965989, 1), (11091533797, 1), (56944883117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2879
  · exact FacP5.primeP965989
  · exact FacP13.primeP11091533797
  · exact FacP14.primeP56944883117

private theorem hprime_8897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (191, 1), (27867247, 1), (42974653, 1), (230621070744349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP8.primeP27867247
  · exact FacP9.primeP42974653
  · exact FacP18.primeP230621070744349

private theorem hprime_8898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (3413, 1), (449409037277, 1), (2000171087471173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP3413
  · exact FacP15.primeP449409037277
  · exact FacP19.primeP2000171087471173

private theorem hprime_8899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (40317691, 1), (132088077921472947433657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP9.primeP40317691
  · exact FacP25.primeP132088077921472947433657

private theorem hprime_8900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (59409689, 1), (14115510281, 1), (3741697405801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP9.primeP59409689
  · exact FacP13.primeP14115510281
  · exact FacP16.primeP3741697405801

private theorem hprime_8901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1146642967, 1), (1277737523, 1), (35985358536329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP1146642967
  · exact FacP11.primeP1277737523
  · exact FacP17.primeP35985358536329

private theorem hprime_8902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (355731274497029, 1), (4291278488908655021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP355731274497029
  · exact FacP22.primeP4291278488908655021

private theorem hprime_8903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (431, 1), (307833531767, 1), (115110503403594031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP431
  · exact FacP15.primeP307833531767
  · exact FacP20.primeP115110503403594031

private theorem hprime_8904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (5333, 1), (1139998963619, 1), (402968730839221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP5333
  · exact FacP15.primeP1139998963619
  · exact FacP18.primeP402968730839221

private theorem hprime_8905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (19687282667458884005189566311973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP19687282667458884005189566311973

private theorem hprime_8906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (479, 1), (21907492231, 1), (112907985808186279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP479
  · exact FacP13.primeP21907492231
  · exact FacP20.primeP112907985808186279

private theorem hprime_8907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (767670947, 1), (710783600584672651193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP11.primeP767670947
  · exact FacP23.primeP710783600584672651193

private theorem hprime_8908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (500597795431411, 1), (2296511488878289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP500597795431411
  · exact FacP19.primeP2296511488878289

private theorem hprime_8909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (751, 1), (3667759740651631732845631573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP0.primeP751
  · exact FacP27.primeP3667759740651631732845631573

private theorem hprime_8910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (85965303325211813921114441446861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP85965303325211813921114441446861

private theorem hprime_8911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1367, 1), (3593, 1), (80849, 1), (77600251424114721677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1367
  · exact FacP0.primeP3593
  · exact FacP3.primeP80849
  · exact FacP22.primeP77600251424114721677

private theorem hprime_8912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (59419, 1), (77747, 1), (14569019, 1), (20756237, 1), (1092677021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP59419
  · exact FacP3.primeP77747
  · exact FacP8.primeP14569019
  · exact FacP8.primeP20756237
  · exact FacP11.primeP1092677021

private theorem hprime_8913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3527, 1), (463026511087910646531467060167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3527
  · exact FacP28.primeP463026511087910646531467060167

private theorem hprime_8914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (207160411001237, 1), (606337493621724239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP207160411001237
  · exact FacP21.primeP606337493621724239

private theorem hprime_8915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (369287979319447, 1), (631672504948185941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP369287979319447
  · exact FacP21.primeP631672504948185941

private theorem hprime_8916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (332743, 1), (92391809, 1), (231447641, 1), (229478137327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP332743
  · exact FacP9.primeP92391809
  · exact FacP10.primeP231447641
  · exact FacP14.primeP229478137327

private theorem hprime_8917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (425130361, 1), (3839659525715889863616599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP425130361
  · exact FacP25.primeP3839659525715889863616599

private theorem hprime_8918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1162372147763, 1), (82598837193606278959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP15.primeP1162372147763
  · exact FacP22.primeP82598837193606278959

private theorem hprime_8919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (789031, 1), (134695549, 1), (17874503709690209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP5.primeP789031
  · exact FacP10.primeP134695549
  · exact FacP20.primeP17874503709690209

private theorem hprime_8920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1526303894932551916522542727301339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1526303894932551916522542727301339

private theorem hprime_8921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (14207, 1), (694910873, 1), (989517675433479947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP1.primeP14207
  · exact FacP11.primeP694910873
  · exact FacP21.primeP989517675433479947

private theorem hprime_8922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (1056151703, 1), (1533866846541286473829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP1056151703
  · exact FacP23.primeP1533866846541286473829

private theorem hprime_8923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (232987738242862631236182823766227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP232987738242862631236182823766227

private theorem hprime_8924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (941491, 1), (575890409, 1), (73363808524843721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP5.primeP941491
  · exact FacP11.primeP575890409
  · exact FacP20.primeP73363808524843721

private theorem hprime_8925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (2046051749871589647547809259997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP28.primeP2046051749871589647547809259997

private theorem hprime_8926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2639789, 1), (8956397, 1), (610331598023720291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP6.primeP2639789
  · exact FacP8.primeP8956397
  · exact FacP21.primeP610331598023720291

private theorem hprime_8927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (64303, 1), (193556102411695733209901263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP64303
  · exact FacP26.primeP193556102411695733209901263

private theorem hprime_8928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (107, 1), (16449117437279, 1), (54489819971824739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP17.primeP16449117437279
  · exact FacP20.primeP54489819971824739

private theorem hprime_8929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (2273, 1), (2128301972795023448978528609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP2273
  · exact FacP27.primeP2128301972795023448978528609

private theorem hprime_8930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (2963, 1), (1642009432411, 1), (13523941347031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP2963
  · exact FacP15.primeP1642009432411
  · exact FacP17.primeP13523941347031

private theorem hprime_8931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (3713545083129121949622071570801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP29.primeP3713545083129121949622071570801

private theorem hprime_8932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (9377, 1), (90109080407, 1), (3028744149243913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9377
  · exact FacP14.primeP90109080407
  · exact FacP19.primeP3028744149243913

private theorem hprime_8933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (2286164672699448604186511268403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP2286164672699448604186511268403

private theorem hprime_8934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2859733, 1), (530231903263346868778707683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2859733
  · exact FacP27.primeP530231903263346868778707683

private theorem hprime_8935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (9924277747, 1), (12762814370571410213153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP13.primeP9924277747
  · exact FacP24.primeP12762814370571410213153

private theorem hprime_8936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3673136966386987899616265225496989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3673136966386987899616265225496989

private theorem hprime_8937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3672873180196989583785727424666539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3672873180196989583785727424666539

private theorem hprime_8938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (80669, 1), (18987808739, 1), (342502690845231047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP80669
  · exact FacP13.primeP18987808739
  · exact FacP21.primeP342502690845231047

private theorem hprime_8939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (149771, 1), (906206737, 1), (239409546146558059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP3.primeP149771
  · exact FacP11.primeP906206737
  · exact FacP20.primeP239409546146558059

private theorem hprime_8940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4099, 1), (895616596464191640845646961291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4099
  · exact FacP28.primeP895616596464191640845646961291

private theorem hprime_8941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (229, 1), (859, 1), (953, 1), (2039, 1), (2761590899, 1), (8893296673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP859
  · exact FacP0.primeP953
  · exact FacP0.primeP2039
  · exact FacP12.primeP2761590899
  · exact FacP13.primeP8893296673

private theorem hprime_8942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (487, 1), (1894727, 1), (675321007, 1), (66182483736617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP487
  · exact FacP6.primeP1894727
  · exact FacP11.primeP675321007
  · exact FacP17.primeP66182483736617

private theorem hprime_8943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29157017, 1), (21003001001, 1), (5992659533060327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP29157017
  · exact FacP13.primeP21003001001
  · exact FacP19.primeP5992659533060327

private theorem hprime_8944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1117, 1), (8676169, 1), (81046409, 1), (2090527409358607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1117
  · exact FacP8.primeP8676169
  · exact FacP9.primeP81046409
  · exact FacP19.primeP2090527409358607

private theorem hprime_8945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (80611, 1), (18630533, 1), (58912507, 1), (41474938486049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP80611
  · exact FacP8.primeP18630533
  · exact FacP9.primeP58912507
  · exact FacP17.primeP41474938486049

private theorem hprime_8946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (23, 1), (53, 1), (151, 1), (919, 1), (3117106913579, 1), (4053038555113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP919
  · exact FacP16.primeP3117106913579
  · exact FacP16.primeP4053038555113

private theorem hprime_8947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (54759963045007993958766691515967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP54759963045007993958766691515967

private theorem hprime_8948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (347, 1), (17271451, 1), (311841839526534570199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP347
  · exact FacP8.primeP17271451
  · exact FacP23.primeP311841839526534570199

private theorem hprime_8949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (398933, 1), (9811656707305517023134559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP5.primeP398933
  · exact FacP26.primeP9811656707305517023134559

private theorem hprime_8950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (499, 1), (641, 1), (881959733289674847834543767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP641
  · exact FacP27.primeP881959733289674847834543767

private theorem hprime_8951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (118294354686952669989419627985719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP118294354686952669989419627985719

private theorem hprime_8952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (61, 1), (169195913, 1), (352778102826255070259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP10.primeP169195913
  · exact FacP23.primeP352778102826255070259

private theorem hprime_8953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (573872221141, 1), (220305381670069021181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP15.primeP573872221141
  · exact FacP23.primeP220305381670069021181

private theorem hprime_8954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (10427, 1), (187634233, 1), (45705058526373506989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP1.primeP10427
  · exact FacP10.primeP187634233
  · exact FacP22.primeP45705058526373506989

private theorem hprime_8955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3209, 1), (7868431, 1), (2225410224158858816029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3209
  · exact FacP7.primeP7868431
  · exact FacP23.primeP2225410224158858816029

private theorem hprime_8956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (105733, 1), (58469496290521989242919931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP3.primeP105733
  · exact FacP26.primeP58469496290521989242919931

private theorem hprime_8957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (83, 1), (89, 1), (9522740947, 1), (73087613515892477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP89
  · exact FacP13.primeP9522740947
  · exact FacP20.primeP73087613515892477

private theorem hprime_8958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (659, 1), (2741, 1), (2621020823, 1), (110609944588734901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP0.primeP2741
  · exact FacP12.primeP2621020823
  · exact FacP20.primeP110609944588734901

private theorem hprime_8959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (751, 1), (611189, 1), (614254522176829139577077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP5.primeP611189
  · exact FacP25.primeP614254522176829139577077

private theorem hprime_8960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (439, 1), (64482007, 1), (1778825927, 1), (1193155687039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP439
  · exact FacP9.primeP64482007
  · exact FacP11.primeP1778825927
  · exact FacP15.primeP1193155687039

private theorem hprime_8961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (863, 1), (16843, 1), (2312699961147773784186569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP863
  · exact FacP1.primeP16843
  · exact FacP25.primeP2312699961147773784186569

private theorem hprime_8962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (30130501, 1), (22961765023, 1), (170842718990243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP30130501
  · exact FacP13.primeP22961765023
  · exact FacP18.primeP170842718990243

private theorem hprime_8963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (7753, 1), (24359, 1), (32359, 1), (19938757, 1), (35755173599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP7753
  · exact FacP1.primeP24359
  · exact FacP2.primeP32359
  · exact FacP8.primeP19938757
  · exact FacP13.primeP35755173599

private theorem hprime_8964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (947, 1), (283596101801, 1), (102563530780818209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP15.primeP283596101801
  · exact FacP20.primeP102563530780818209

private theorem hprime_8965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (88241, 1), (41515658093939782757847775379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP88241
  · exact FacP28.primeP41515658093939782757847775379

private theorem hprime_8966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3988193792288527, 1), (918504121745241557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3988193792288527
  · exact FacP21.primeP918504121745241557

private theorem hprime_8967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (113, 1), (599743637, 1), (244537820412965749459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP11.primeP599743637
  · exact FacP23.primeP244537820412965749459

private theorem hprime_8968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (122800787, 1), (56373578554494408922193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP122800787
  · exact FacP24.primeP56373578554494408922193

private theorem hprime_8969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (946605929, 1), (94352706006824588184731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP11.primeP946605929
  · exact FacP24.primeP94352706006824588184731

private theorem hprime_8970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (331, 1), (23789, 1), (236723, 1), (7469122238885097229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP331
  · exact FacP1.primeP23789
  · exact FacP4.primeP236723
  · exact FacP22.primeP7469122238885097229

private theorem hprime_8971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1629402853897907305409160848934359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1629402853897907305409160848934359

private theorem hprime_8972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16993, 1), (148651397, 1), (1449438057306761373209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16993
  · exact FacP10.primeP148651397
  · exact FacP23.primeP1449438057306761373209

private theorem hprime_8973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (32141, 1), (4408813, 1), (197219051220143344243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP32141
  · exact FacP7.primeP4408813
  · exact FacP23.primeP197219051220143344243

private theorem hprime_8974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (792551, 1), (1479551756161, 1), (8236963549961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP5.primeP792551
  · exact FacP15.primeP1479551756161
  · exact FacP16.primeP8236963549961

private theorem hprime_8975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (677, 1), (17053, 1), (3819794007246639225545593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP677
  · exact FacP1.primeP17053
  · exact FacP25.primeP3819794007246639225545593

private theorem hprime_8976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (349, 1), (1613, 1), (106585743734527141608942137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP349
  · exact FacP0.primeP1613
  · exact FacP26.primeP106585743734527141608942137

private theorem hprime_8977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (849271, 1), (817160923, 1), (170087806641992543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP849271
  · exact FacP11.primeP817160923
  · exact FacP20.primeP170087806641992543

private theorem hprime_8978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1187, 1), (4597, 1), (699089, 1), (1876093, 1), (9644274904021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1187
  · exact FacP0.primeP4597
  · exact FacP5.primeP699089
  · exact FacP6.primeP1876093
  · exact FacP16.primeP9644274904021

private theorem hprime_8979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1629297439543460181710075834514809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1629297439543460181710075834514809

private theorem hprime_8980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (2963, 1), (4931, 1), (2308032191, 1), (283204538304451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP2963
  · exact FacP0.primeP4931
  · exact FacP12.primeP2308032191
  · exact FacP18.primeP283204538304451

private theorem hprime_8981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (4831, 1), (47417, 1), (52009090441507254301481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP4831
  · exact FacP2.primeP47417
  · exact FacP24.primeP52009090441507254301481

private theorem hprime_8982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3657379205555586105226235462379439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3657379205555586105226235462379439

private theorem hprime_8983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (281, 1), (619, 1), (1546679, 1), (438535633784544725999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP619
  · exact FacP6.primeP1546679
  · exact FacP23.primeP438535633784544725999

private theorem hprime_8984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (215127566411626982978109939624727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP215127566411626982978109939624727

private theorem hprime_8985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (11046939382771206014495106225869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP29.primeP11046939382771206014495106225869

private theorem hprime_8986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19991944787, 1), (182884714241738457056257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP19991944787
  · exact FacP25.primeP182884714241738457056257

private theorem hprime_8987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1223, 1), (3467, 1), (1934858171, 1), (63657371893285057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP0.primeP3467
  · exact FacP12.primeP1934858171
  · exact FacP20.primeP63657371893285057

private theorem hprime_8988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (17448433, 1), (3952700025298895579657141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP17448433
  · exact FacP25.primeP3952700025298895579657141

private theorem hprime_8989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (130860259, 1), (416851189584854730318653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP10.primeP130860259
  · exact FacP25.primeP416851189584854730318653

private theorem hprime_8990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (39161, 1), (457943, 1), (38961271, 1), (6562880261789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP2.primeP39161
  · exact FacP5.primeP457943
  · exact FacP9.primeP38961271
  · exact FacP16.primeP6562880261789

private theorem hprime_8991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1013, 1), (4129, 1), (63649, 1), (370067, 1), (5202103, 1), (1018688969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1013
  · exact FacP0.primeP4129
  · exact FacP2.primeP63649
  · exact FacP4.primeP370067
  · exact FacP7.primeP5202103
  · exact FacP11.primeP1018688969

private theorem hprime_8992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3653852847856606592561576296934609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3653852847856606592561576296934609

private theorem hprime_8993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (208016673719, 1), (10835554164693455761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1621
  · exact FacP14.primeP208016673719
  · exact FacP22.primeP10835554164693455761

private theorem hprime_8994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (214917044413788584327409430994927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP214917044413788584327409430994927

private theorem hprime_8995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5641, 1), (11351, 1), (23831, 1), (2394244656923994460009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5641
  · exact FacP1.primeP11351
  · exact FacP1.primeP23831
  · exact FacP23.primeP2394244656923994460009

private theorem hprime_8996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (31, 1), (53, 1), (13337, 1), (1216928599, 1), (45089077641749123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP13337
  · exact FacP11.primeP1216928599
  · exact FacP20.primeP45089077641749123

private theorem hprime_8997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (23741521, 1), (44008379, 1), (39274504864013789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP8.primeP23741521
  · exact FacP9.primeP44008379
  · exact FacP20.primeP39274504864013789

private theorem hprime_8998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (1899875123423483, 1), (7976089625396153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP19.primeP1899875123423483
  · exact FacP19.primeP7976089625396153

private theorem hprime_8999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (3617, 1), (2327131, 1), (2888746289573228360951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP3617
  · exact FacP6.primeP2327131
  · exact FacP24.primeP2888746289573228360951

private theorem hprime_9000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (565978789, 1), (10787579321, 1), (598043662509911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP565978789
  · exact FacP13.primeP10787579321
  · exact FacP18.primeP598043662509911

private theorem hprime_9001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (158748797647186751454198133325483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP158748797647186751454198133325483

private theorem hprime_9002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28418171, 1), (128469004961570831915007829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP28418171
  · exact FacP26.primeP128469004961570831915007829

private theorem hprime_9003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7039, 1), (518645966206225789754846250301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7039
  · exact FacP28.primeP518645966206225789754846250301

private theorem hprime_9004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17839, 1), (2962997207, 1), (69067536377499042433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17839
  · exact FacP12.primeP2962997207
  · exact FacP22.primeP69067536377499042433

private theorem hprime_9005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (1082259281, 1), (1523113217, 1), (1538668409153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP11.primeP1082259281
  · exact FacP11.primeP1523113217
  · exact FacP15.primeP1538668409153

private theorem hprime_9006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (7541, 1), (28753, 1), (317596058675360640428381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7541
  · exact FacP2.primeP28753
  · exact FacP25.primeP317596058675360640428381

private theorem hprime_9007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16673, 1), (107638121, 1), (2033624218283391280873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16673
  · exact FacP9.primeP107638121
  · exact FacP23.primeP2033624218283391280873

private theorem hprime_9008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (24889, 1), (1174267, 1), (2100409429, 1), (1917583495447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP24889
  · exact FacP6.primeP1174267
  · exact FacP12.primeP2100409429
  · exact FacP16.primeP1917583495447

private theorem hprime_9009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (2099, 1), (22531, 1), (406499, 1), (1012383469, 1), (1575591349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2099
  · exact FacP1.primeP22531
  · exact FacP5.primeP406499
  · exact FacP11.primeP1012383469
  · exact FacP11.primeP1575591349

private theorem hprime_9010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (61, 1), (353948559897898548728412712351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP353948559897898548728412712351

private theorem hprime_9011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (109, 1), (1949, 1), (50068883027457947618834303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1949
  · exact FacP26.primeP50068883027457947618834303

private theorem hprime_9012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (43237897163, 1), (84378060154190206316293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP43237897163
  · exact FacP24.primeP84378060154190206316293

private theorem hprime_9013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (444079705177, 1), (8214537209271182110207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP444079705177
  · exact FacP24.primeP8214537209271182110207

private theorem hprime_9014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (169531, 1), (5347444227299, 1), (135147518404259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP4.primeP169531
  · exact FacP16.primeP5347444227299
  · exact FacP18.primeP135147518404259

private theorem hprime_9015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (15289, 1), (17939, 1), (149424005297599467908911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP15289
  · exact FacP1.primeP17939
  · exact FacP25.primeP149424005297599467908911

private theorem hprime_9016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (568349, 1), (1162472411, 1), (28900991934545911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP5.primeP568349
  · exact FacP11.primeP1162472411
  · exact FacP20.primeP28900991934545911

private theorem hprime_9017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (1277, 1), (7184547367241, 1), (235624094156051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP1277
  · exact FacP16.primeP7184547367241
  · exact FacP18.primeP235624094156051

private theorem hprime_9018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5295419279, 1), (688641888076494664530521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP5295419279
  · exact FacP25.primeP688641888076494664530521

private theorem hprime_9019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3645228343249816152266963097789289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3645228343249816152266963097789289

private theorem hprime_9020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5659, 1), (174236119, 1), (160735852472251062973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP5659
  · exact FacP10.primeP174236119
  · exact FacP23.primeP160735852472251062973

private theorem hprime_9021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (569, 1), (1144695353, 1), (192974314635124395013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP11.primeP1144695353
  · exact FacP23.primeP192974314635124395013

private theorem hprime_9022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (561973, 1), (55782607, 1), (8943567134298923473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP561973
  · exact FacP9.primeP55782607
  · exact FacP22.primeP8943567134298923473

private theorem hprime_9023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (257, 1), (6599611, 1), (6998393, 1), (42379549, 1), (426083143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP7.primeP6599611
  · exact FacP7.primeP6998393
  · exact FacP9.primeP42379549
  · exact FacP11.primeP426083143

private theorem hprime_9024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (29, 1), (53, 1), (157, 1), (311, 1), (7127756192113883343825193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP311
  · exact FacP26.primeP7127756192113883343825193

private theorem hprime_9025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (109, 1), (65935951, 1), (563779650611702587879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP9.primeP65935951
  · exact FacP23.primeP563779650611702587879

private theorem hprime_9026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (42331, 1), (559711489, 1), (5311424549, 1), (28941110279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP42331
  · exact FacP11.primeP559711489
  · exact FacP12.primeP5311424549
  · exact FacP13.primeP28941110279

private theorem hprime_9027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (955271, 1), (492926146469, 1), (7734200872488611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP955271
  · exact FacP15.primeP492926146469
  · exact FacP19.primeP7734200872488611

private theorem hprime_9028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1091, 1), (20357, 1), (3260838389, 1), (7183655953919609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP1.primeP20357
  · exact FacP12.primeP3260838389
  · exact FacP19.primeP7183655953919609

private theorem hprime_9029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (110945130286933, 1), (1058729573864758993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP110945130286933
  · exact FacP21.primeP1058729573864758993

private theorem hprime_9030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (367, 1), (4119484241, 1), (83048019386863514143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP12.primeP4119484241
  · exact FacP22.primeP83048019386863514143

private theorem hprime_9031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (59685489517607808334887385671349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP59685489517607808334887385671349

private theorem hprime_9032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (601, 1), (6610587593, 1), (2417901381850174837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP601
  · exact FacP12.primeP6610587593
  · exact FacP21.primeP2417901381850174837

private theorem hprime_9033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (347, 1), (7999241, 1), (45224990202056991519373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP7.primeP7999241
  · exact FacP24.primeP45224990202056991519373

private theorem hprime_9034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1373, 1), (1889029, 1), (24488393, 1), (57310626842895619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP6.primeP1889029
  · exact FacP8.primeP24488393
  · exact FacP20.primeP57310626842895619

private theorem hprime_9035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5009, 1), (1642279, 1), (1557806737, 1), (284032471884037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5009
  · exact FacP6.primeP1642279
  · exact FacP11.primeP1557806737
  · exact FacP18.primeP284032471884037

private theorem hprime_9036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (229, 1), (279847069, 1), (1832073125768721947339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP10.primeP279847069
  · exact FacP23.primeP1832073125768721947339

private theorem hprime_9037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (6264293212675844901898747304189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP6264293212675844901898747304189

private theorem hprime_9038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (349, 1), (5779, 1), (168499, 1), (94754602322634537167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP349
  · exact FacP0.primeP5779
  · exact FacP4.primeP168499
  · exact FacP23.primeP94754602322634537167

private theorem hprime_9039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (2029, 1), (11263737016481, 1), (231074292979969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2029
  · exact FacP16.primeP11263737016481
  · exact FacP18.primeP231074292979969

private theorem hprime_9040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (227, 1), (11359454151222553345581541837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP227
  · exact FacP27.primeP11359454151222553345581541837

private theorem hprime_9041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (602401778861, 1), (10614340587524859851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP15.primeP602401778861
  · exact FacP22.primeP10614340587524859851

private theorem hprime_9042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (89, 1), (18413, 1), (1523536009, 1), (1025442626405233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP18413
  · exact FacP11.primeP1523536009
  · exact FacP18.primeP1025442626405233

private theorem hprime_9043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (953, 1), (1663, 1), (653220577, 1), (82800538722396577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP0.primeP1663
  · exact FacP11.primeP653220577
  · exact FacP20.primeP82800538722396577

private theorem hprime_9044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (170840611, 1), (56462288201938718216837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP170840611
  · exact FacP24.primeP56462288201938718216837

private theorem hprime_9045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (419, 2), (1090192084844755259938726151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP27.primeP1090192084844755259938726151

private theorem hprime_9046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (674789915021249, 1), (769815589148884013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP674789915021249
  · exact FacP21.primeP769815589148884013

private theorem hprime_9047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (56977321, 1), (24180652840846968788611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP56977321
  · exact FacP24.primeP24180652840846968788611

private theorem hprime_9048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12611, 1), (89819, 1), (101572873, 1), (31599674590435387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12611
  · exact FacP3.primeP89819
  · exact FacP9.primeP101572873
  · exact FacP20.primeP31599674590435387

private theorem hprime_9049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (94344028321, 1), (38532399256809702032359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP94344028321
  · exact FacP24.primeP38532399256809702032359

private theorem hprime_9050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (53, 1), (44131, 1), (10755831571892802327808867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP44131
  · exact FacP26.primeP10755831571892802327808867

private theorem hprime_9051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (5303, 1), (7046972718811, 1), (2261568976489861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP5303
  · exact FacP16.primeP7046972718811
  · exact FacP19.primeP2261568976489861

private theorem hprime_9052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (38723, 1), (59152488113, 1), (2730686371281161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP38723
  · exact FacP14.primeP59152488113
  · exact FacP19.primeP2730686371281161

private theorem hprime_9053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15541, 1), (30587549977, 1), (7643368261256016137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15541
  · exact FacP13.primeP30587549977
  · exact FacP22.primeP7643368261256016137

private theorem hprime_9054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2207, 1), (61467673, 1), (546528827846714368451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2207
  · exact FacP9.primeP61467673
  · exact FacP23.primeP546528827846714368451

private theorem hprime_9055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12799, 1), (361271, 1), (1151537, 1), (682254067341150533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12799
  · exact FacP4.primeP361271
  · exact FacP6.primeP1151537
  · exact FacP21.primeP682254067341150533

private theorem hprime_9056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (43594021, 1), (9813988313, 1), (8490791177652893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP43594021
  · exact FacP13.primeP9813988313
  · exact FacP19.primeP8490791177652893

private theorem hprime_9057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (402813832361321, 1), (9461513675398853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP18.primeP402813832361321
  · exact FacP19.primeP9461513675398853

private theorem hprime_9058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1699, 1), (1666081, 1), (183290097112451628818983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP6.primeP1666081
  · exact FacP25.primeP183290097112451628818983

private theorem hprime_9059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (863, 1), (4712287, 1), (643102751, 1), (998321059129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP863
  · exact FacP7.primeP4712287
  · exact FacP11.primeP643102751
  · exact FacP15.primeP998321059129

private theorem hprime_9060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (910661, 1), (20301913, 1), (333487758450916367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP910661
  · exact FacP8.primeP20301913
  · exact FacP21.primeP333487758450916367

private theorem hprime_9061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3631366400112175260138376021918489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3631366400112175260138376021918489

private theorem hprime_9062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3630894299334605840039790491855359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3630894299334605840039790491855359

private theorem hprime_9063 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (457, 1), (1489, 1), (524238044510534995402716013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP457
  · exact FacP0.primeP1489
  · exact FacP27.primeP524238044510534995402716013

private theorem hprime_9064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (701, 1), (16411471, 1), (16609270496384525630161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP8.primeP16411471
  · exact FacP24.primeP16609270496384525630161

private theorem hprime_9065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6121, 1), (1194443, 1), (496492687637438600600153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6121
  · exact FacP6.primeP1194443
  · exact FacP25.primeP496492687637438600600153

private theorem hprime_9066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (167, 1), (31778743496273, 1), (52611298502491433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP17.primeP31778743496273
  · exact FacP20.primeP52611298502491433

private theorem hprime_9067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1667, 1), (5227, 1), (265717, 1), (14353970217491938837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP0.primeP5227
  · exact FacP4.primeP265717
  · exact FacP22.primeP14353970217491938837

private theorem hprime_9068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (41178079, 1), (1247363535823, 1), (1723509799597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP9.primeP41178079
  · exact FacP15.primeP1247363535823
  · exact FacP15.primeP1723509799597

private theorem hprime_9069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75869, 1), (47838059518706059188870005011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP75869
  · exact FacP28.primeP47838059518706059188870005011

private theorem hprime_9070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (243437, 1), (2378801, 1), (3962843, 1), (5709446769737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP4.primeP243437
  · exact FacP6.primeP2378801
  · exact FacP7.primeP3962843
  · exact FacP16.primeP5709446769737

private theorem hprime_9071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (8378641, 1), (223392041387450617903811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP7.primeP8378641
  · exact FacP25.primeP223392041387450617903811

private theorem hprime_9072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5882827, 1), (616908082750115365624347967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5882827
  · exact FacP27.primeP616908082750115365624347967

private theorem hprime_9073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3929, 1), (234529447, 1), (23577496581075319609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP3929
  · exact FacP10.primeP234529447
  · exact FacP22.primeP23577496581075319609

private theorem hprime_9074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1204323746310283, 1), (430373977570110419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1204323746310283
  · exact FacP21.primeP430373977570110419

private theorem hprime_9075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24473, 1), (148238982073456160939424586483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24473
  · exact FacP28.primeP148238982073456160939424586483

private theorem hprime_9076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3433, 1), (766891211, 1), (1377937491836634719693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3433
  · exact FacP11.primeP766891211
  · exact FacP23.primeP1377937491836634719693

private theorem hprime_9077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (260761, 1), (1308490228651, 1), (10630376209520149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP260761
  · exact FacP15.primeP1308490228651
  · exact FacP19.primeP10630376209520149

private theorem hprime_9078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (446489359, 1), (22185910847, 1), (176270804009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP11.primeP446489359
  · exact FacP13.primeP22185910847
  · exact FacP14.primeP176270804009

private theorem hprime_9079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35677, 1), (101641949153326554178143055067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35677
  · exact FacP28.primeP101641949153326554178143055067

private theorem hprime_9080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3625388724583328166297826606908709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3625388724583328166297826606908709

private theorem hprime_9081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (14057, 1), (3107259780205738742951417969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP14057
  · exact FacP27.primeP3107259780205738742951417969

private theorem hprime_9082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (323789, 1), (1368553999, 1), (8179326131163591419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP323789
  · exact FacP11.primeP1368553999
  · exact FacP22.primeP8179326131163591419

private theorem hprime_9083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (417068189, 1), (76900811881906657274477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP11.primeP417068189
  · exact FacP24.primeP76900811881906657274477

private theorem hprime_9084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (109, 1), (7583, 1), (1377127, 1), (35773879614775504199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP109
  · exact FacP0.primeP7583
  · exact FacP6.primeP1377127
  · exact FacP22.primeP35773879614775504199

private theorem hprime_9085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (11959, 1), (289759, 1), (45463471663716926981053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP11959
  · exact FacP4.primeP289759
  · exact FacP24.primeP45463471663716926981053

private theorem hprime_9086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (582821, 1), (10833139, 1), (573870477294396564811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP582821
  · exact FacP8.primeP10833139
  · exact FacP23.primeP573870477294396564811

private theorem hprime_9087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (30109, 1), (49103, 1), (3298356977062533707149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP2.primeP30109
  · exact FacP2.primeP49103
  · exact FacP24.primeP3298356977062533707149

private theorem hprime_9088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (67, 1), (839, 1), (50711006945188764513643133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP839
  · exact FacP26.primeP50711006945188764513643133

private theorem hprime_9089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (41543, 1), (92699, 1), (233239543, 1), (11969078581547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP2.primeP41543
  · exact FacP3.primeP92699
  · exact FacP10.primeP233239543
  · exact FacP16.primeP11969078581547

private theorem hprime_9090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (983, 1), (216764367241308842870880324119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP28.primeP216764367241308842870880324119

private theorem hprime_9091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (23, 1), (53, 1), (347, 1), (2685553157218342964267953081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP27.primeP2685553157218342964267953081

private theorem hprime_9092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (19, 1), (53, 1), (62362837673, 1), (33587311554920726227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP14.primeP62362837673
  · exact FacP22.primeP33587311554920726227

private theorem hprime_9093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2111, 1), (2808702587, 1), (610760167780612519237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2111
  · exact FacP12.primeP2808702587
  · exact FacP23.primeP610760167780612519237

private theorem hprime_9094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23173, 1), (20735383, 1), (7535748442241768485601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23173
  · exact FacP8.primeP20735383
  · exact FacP24.primeP7535748442241768485601

private theorem hprime_9095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1777, 1), (2029, 1), (299107, 1), (479638524587096384767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP0.primeP2029
  · exact FacP4.primeP299107
  · exact FacP23.primeP479638524587096384767

private theorem hprime_9096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (13523, 1), (13553, 1), (37897, 1), (119183, 1), (153889, 1), (29822383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP1.primeP13523
  · exact FacP1.primeP13553
  · exact FacP2.primeP37897
  · exact FacP3.primeP119183
  · exact FacP3.primeP153889
  · exact FacP9.primeP29822383

private theorem hprime_9097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49811, 1), (21341602547, 1), (3405299633696165927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP49811
  · exact FacP13.primeP21341602547
  · exact FacP21.primeP3405299633696165927

private theorem hprime_9098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 2), (53, 1), (187139272755423464509926243823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP28.primeP187139272755423464509926243823

private theorem hprime_9099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (239635969897, 1), (1161865101321527900849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP239635969897
  · exact FacP23.primeP1161865101321527900849

private theorem hprime_9100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (521, 1), (7575741647598696299996284787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP521
  · exact FacP27.primeP7575741647598696299996284787

private theorem hprime_9101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (6047, 1), (33749, 1), (36415796014135696457599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP0.primeP6047
  · exact FacP2.primeP33749
  · exact FacP24.primeP36415796014135696457599

private theorem hprime_9102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (16550437, 1), (15838393146521729118315493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP16550437
  · exact FacP26.primeP15838393146521729118315493

private theorem hprime_9103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (6131, 1), (668312096059, 1), (4069395195201373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP6131
  · exact FacP15.primeP668312096059
  · exact FacP19.primeP4069395195201373

private theorem hprime_9104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10987, 1), (329293686606268638578880750347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10987
  · exact FacP28.primeP329293686606268638578880750347

private theorem hprime_9105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (9151, 1), (129047492897, 1), (62516986866834503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9151
  · exact FacP14.primeP129047492897
  · exact FacP20.primeP62516986866834503

private theorem hprime_9106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (383, 1), (726547199623805592916295030341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP28.primeP726547199623805592916295030341

private theorem hprime_9107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (29600879516353, 1), (17456838306352271909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP29600879516353
  · exact FacP22.primeP17456838306352271909

private theorem hprime_9108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (238079, 1), (302551, 1), (3231803, 1), (254704214285537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP238079
  · exact FacP4.primeP302551
  · exact FacP7.primeP3231803
  · exact FacP18.primeP254704214285537

private theorem hprime_9109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (681348221, 1), (5308218962651112931640879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP681348221
  · exact FacP26.primeP5308218962651112931640879

private theorem hprime_9110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (190346762825024025946131143504311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP190346762825024025946131143504311

private theorem hprime_9111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (188389, 1), (102091531, 1), (8174891483425064287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP188389
  · exact FacP9.primeP102091531
  · exact FacP22.primeP8174891483425064287

private theorem hprime_9112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (29, 1), (43, 1), (53, 1), (67, 1), (74929177943, 1), (2613713725375637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP14.primeP74929177943
  · exact FacP19.primeP2613713725375637

private theorem hprime_9113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (24611, 1), (11300253089969805307198571263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24611
  · exact FacP27.primeP11300253089969805307198571263

private theorem hprime_9114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (5070151681868604417777609570593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP5070151681868604417777609570593

private theorem hprime_9115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2273, 1), (773595317507, 1), (2055579762922219319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2273
  · exact FacP15.primeP773595317507
  · exact FacP21.primeP2055579762922219319

private theorem hprime_9116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (379, 1), (2421347, 1), (2603116268749475856031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP379
  · exact FacP6.primeP2421347
  · exact FacP23.primeP2603116268749475856031

private theorem hprime_9117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (516319014970850394653892816198037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP516319014970850394653892816198037

private theorem hprime_9118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (347, 1), (69899691971969210853991511213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP347
  · exact FacP28.primeP69899691971969210853991511213

private theorem hprime_9119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (947, 1), (22155451, 1), (366581587, 1), (16201690893919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP8.primeP22155451
  · exact FacP10.primeP366581587
  · exact FacP17.primeP16201690893919

private theorem hprime_9120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (67, 1), (1701577, 1), (70343171618315630839157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP1701577
  · exact FacP24.primeP70343171618315630839157

private theorem hprime_9121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (136383967, 1), (331949620423, 1), (79810710067229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP136383967
  · exact FacP15.primeP331949620423
  · exact FacP17.primeP79810710067229

private theorem hprime_9122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (516109702388318072843121533767277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP516109702388318072843121533767277

private theorem hprime_9123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (7963, 1), (4475041124153, 1), (930094849616609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP7963
  · exact FacP16.primeP4475041124153
  · exact FacP18.primeP930094849616609

private theorem hprime_9124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (23603, 1), (8288083, 1), (140966533565784809131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP1.primeP23603
  · exact FacP7.primeP8288083
  · exact FacP23.primeP140966533565784809131

private theorem hprime_9125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (981235242749, 1), (44353941873988327127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP15.primeP981235242749
  · exact FacP22.primeP44353941873988327127

private theorem hprime_9126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11710564855921, 1), (308415655445211007459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP11710564855921
  · exact FacP23.primeP308415655445211007459

private theorem hprime_9127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149, 1), (193, 1), (18694891514384679624581447389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP0.primeP193
  · exact FacP27.primeP18694891514384679624581447389

private theorem hprime_9128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3567517, 1), (303918140857, 1), (256214789724797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3567517
  · exact FacP15.primeP303918140857
  · exact FacP18.primeP256214789724797

private theorem hprime_9129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (167, 1), (281, 1), (79393, 1), (5665549, 1), (5898610581911539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP281
  · exact FacP3.primeP79393
  · exact FacP7.primeP5665549
  · exact FacP19.primeP5898610581911539

private theorem hprime_9130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1613, 1), (12899928073, 1), (5596830667122407381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP13.primeP12899928073
  · exact FacP22.primeP5596830667122407381

private theorem hprime_9131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55411, 1), (82609523, 1), (788631729740193410503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55411
  · exact FacP9.primeP82609523
  · exact FacP23.primeP788631729740193410503

private theorem hprime_9132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1847983, 1), (29287553, 1), (439985723, 1), (3093656143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1847983
  · exact FacP9.primeP29287553
  · exact FacP11.primeP439985723
  · exact FacP12.primeP3093656143

private theorem hprime_9133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17807, 1), (31601, 1), (105977, 1), (176930029, 1), (342049231919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17807
  · exact FacP2.primeP31601
  · exact FacP3.primeP105977
  · exact FacP10.primeP176930029
  · exact FacP15.primeP342049231919

private theorem hprime_9134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (241, 1), (38299515597148174337528171789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP28.primeP38299515597148174337528171789

private theorem hprime_9135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2521, 1), (14827, 1), (16097, 1), (5997957962440151079341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2521
  · exact FacP1.primeP14827
  · exact FacP1.primeP16097
  · exact FacP24.primeP5997957962440151079341

private theorem hprime_9136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 3), (2551, 1), (18950753, 1), (328883258692502623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP2551
  · exact FacP8.primeP18950753
  · exact FacP21.primeP328883258692502623

private theorem hprime_9137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (41981, 1), (174049, 1), (6240154787, 1), (11306752895929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP41981
  · exact FacP4.primeP174049
  · exact FacP12.primeP6240154787
  · exact FacP16.primeP11306752895929

private theorem hprime_9138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (16131959, 1), (27580653173, 1), (1187545352713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6829
  · exact FacP8.primeP16131959
  · exact FacP13.primeP27580653173
  · exact FacP15.primeP1187545352713

private theorem hprime_9139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (491, 1), (36473, 1), (3801412078009173000146041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP2.primeP36473
  · exact FacP25.primeP3801412078009173000146041

private theorem hprime_9140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (733, 1), (778907, 1), (5856662321789894671291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP733
  · exact FacP5.primeP778907
  · exact FacP24.primeP5856662321789894671291

private theorem hprime_9141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10753, 1), (13483387003, 1), (24883266379160595521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10753
  · exact FacP13.primeP13483387003
  · exact FacP22.primeP24883266379160595521

private theorem hprime_9142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3607432957901083158817637536172159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3607432957901083158817637536172159

private theorem hprime_9143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (61, 1), (1361, 1), (1519159, 1), (44900250276996967423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1361
  · exact FacP6.primeP1519159
  · exact FacP22.primeP44900250276996967423

private theorem hprime_9144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1032793, 1), (32040688024902631185037697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP6.primeP1032793
  · exact FacP26.primeP32040688024902631185037697

private theorem hprime_9145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2237, 1), (7488079, 1), (517157699, 1), (2113474975411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP2237
  · exact FacP7.primeP7488079
  · exact FacP11.primeP517157699
  · exact FacP16.primeP2113474975411

private theorem hprime_9146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (24202889407013431815200954049461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP29.primeP24202889407013431815200954049461

private theorem hprime_9147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5564693, 1), (643778591767, 1), (4958763675023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP5564693
  · exact FacP15.primeP643778591767
  · exact FacP16.primeP4958763675023

private theorem hprime_9148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (5442589299797131, 1), (50964385868540563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5442589299797131
  · exact FacP20.primeP50964385868540563

private theorem hprime_9149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3605760057670101798796336027184959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3605760057670101798796336027184959

private theorem hprime_9150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1367, 1), (45066587, 1), (58528493263594431696041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1367
  · exact FacP9.primeP45066587
  · exact FacP24.primeP58528493263594431696041

private theorem hprime_9151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (149, 1), (3449, 1), (9373983150817, 1), (11171191627831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP149
  · exact FacP0.primeP3449
  · exact FacP16.primeP9373983150817
  · exact FacP16.primeP11171191627831

private theorem hprime_9152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (89, 1), (9871, 1), (34487437581953805758441299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP9871
  · exact FacP26.primeP34487437581953805758441299

private theorem hprime_9153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (515011507539492342043768401613787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP515011507539492342043768401613787

private theorem hprime_9154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (17471, 1), (374451209086390699215750709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP17471
  · exact FacP27.primeP374451209086390699215750709

private theorem hprime_9155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (5575927683576987157432443592609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP29.primeP5575927683576987157432443592609

private theorem hprime_9156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (2705243, 1), (7976333517114220697126789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP6.primeP2705243
  · exact FacP26.primeP7976333517114220697126789

private theorem hprime_9157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (4555311548408954536114534553849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP29.primeP4555311548408954536114534553849

private theorem hprime_9158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (631, 1), (815686136946173394501973313177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP28.primeP815686136946173394501973313177

private theorem hprime_9159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (65423, 1), (821770868625181058227569199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP65423
  · exact FacP27.primeP821770868625181058227569199

private theorem hprime_9160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3034127, 1), (91316108593697011919944859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3034127
  · exact FacP26.primeP91316108593697011919944859

private theorem hprime_9161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (159311, 1), (126524037193, 1), (229376722368127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP159311
  · exact FacP14.primeP126524037193
  · exact FacP18.primeP229376722368127

private theorem hprime_9162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3967, 1), (15269, 1), (3497051205720467670782579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3967
  · exact FacP1.primeP15269
  · exact FacP25.primeP3497051205720467670782579

private theorem hprime_9163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (53, 1), (33421112731609, 1), (26130737504033927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP17.primeP33421112731609
  · exact FacP20.primeP26130737504033927

private theorem hprime_9164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (641, 1), (65809, 1), (33171972597064872594847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP641
  · exact FacP3.primeP65809
  · exact FacP24.primeP33171972597064872594847

private theorem hprime_9165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (237893891, 1), (308507384609, 1), (49054668920681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP237893891
  · exact FacP15.primeP308507384609
  · exact FacP17.primeP49054668920681

private theorem hprime_9166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3704041179117667, 1), (971886593087007317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3704041179117667
  · exact FacP21.primeP971886593087007317

private theorem hprime_9167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (2287, 1), (322279189, 1), (10876203274776303587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP0.primeP2287
  · exact FacP10.primeP322279189
  · exact FacP22.primeP10876203274776303587

private theorem hprime_9168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (15147919, 1), (18276816466373018004181187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP15147919
  · exact FacP26.primeP18276816466373018004181187

private theorem hprime_9169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (1787, 1), (74159, 1), (2272321, 1), (2942848990218733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1787
  · exact FacP3.primeP74159
  · exact FacP6.primeP2272321
  · exact FacP19.primeP2942848990218733

private theorem hprime_9170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (125956044559, 1), (71966542693361457893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP14.primeP125956044559
  · exact FacP22.primeP71966542693361457893

private theorem hprime_9171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (10139, 1), (1263011212527789451146815071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP1.primeP10139
  · exact FacP27.primeP1263011212527789451146815071

private theorem hprime_9172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2000969, 1), (18654266783, 1), (40880482824797467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2000969
  · exact FacP13.primeP18654266783
  · exact FacP20.primeP40880482824797467

private theorem hprime_9173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53596007, 1), (3219516343, 1), (719003259354271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP53596007
  · exact FacP12.primeP3219516343
  · exact FacP18.primeP719003259354271

private theorem hprime_9174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (73859, 1), (48704923626375531031797712121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP73859
  · exact FacP28.primeP48704923626375531031797712121

private theorem hprime_9175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23629, 1), (152234132792577566482070454721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23629
  · exact FacP28.primeP152234132792577566482070454721

private theorem hprime_9176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (2057264005297, 1), (4637882040888485131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP16.primeP2057264005297
  · exact FacP22.primeP4637882040888485131

private theorem hprime_9177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50033, 1), (8086883509, 1), (8889591964895594237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP50033
  · exact FacP13.primeP8086883509
  · exact FacP22.primeP8889591964895594237

private theorem hprime_9178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3596774866166086328305812328796039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3596774866166086328305812328796039

private theorem hprime_9179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (252323, 1), (7192106261, 1), (1981898497447978103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP252323
  · exact FacP12.primeP7192106261
  · exact FacP21.primeP1981898497447978103

private theorem hprime_9180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (331, 1), (4556741532395692722515185811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP331
  · exact FacP27.primeP4556741532395692722515185811

private theorem hprime_9181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (850184009582459, 1), (4229662949133035971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP850184009582459
  · exact FacP21.primeP4229662949133035971

private theorem hprime_9182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (439, 1), (911, 1), (3089, 1), (44207, 1), (2123959527589511467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP911
  · exact FacP0.primeP3089
  · exact FacP2.primeP44207
  · exact FacP21.primeP2123959527589511467

private theorem hprime_9183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16447, 1), (218612635110505472520542887337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16447
  · exact FacP28.primeP218612635110505472520542887337

private theorem hprime_9184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1153, 1), (972533, 1), (78201109726007204730121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP5.primeP972533
  · exact FacP24.primeP78201109726007204730121

private theorem hprime_9185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (263, 1), (887594639147, 1), (410086168792780897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP15.primeP887594639147
  · exact FacP21.primeP410086168792780897

private theorem hprime_9186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (1117, 1), (1133587670355215852014472593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1117
  · exact FacP27.primeP1133587670355215852014472593

private theorem hprime_9187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (467, 1), (22440102941594389252897804019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP27.primeP22440102941594389252897804019

private theorem hprime_9188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2753, 1), (4271067252679, 1), (305694002577990547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2753
  · exact FacP16.primeP4271067252679
  · exact FacP21.primeP305694002577990547

private theorem hprime_9189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (218599, 1), (366128387, 1), (3453952242852855881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP218599
  · exact FacP10.primeP366128387
  · exact FacP21.primeP3453952242852855881

private theorem hprime_9190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (499, 1), (209987, 1), (797578681505368329673621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP4.primeP209987
  · exact FacP25.primeP797578681505368329673621

private theorem hprime_9191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (3540323, 1), (129261188339, 1), (12444448011887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP7.primeP3540323
  · exact FacP14.primeP129261188339
  · exact FacP16.primeP12444448011887

private theorem hprime_9192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (77081, 1), (86280395141, 1), (1858530158889339983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP77081
  · exact FacP14.primeP86280395141
  · exact FacP21.primeP1858530158889339983

private theorem hprime_9193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (29, 1), (53, 1), (67, 1), (4241, 1), (1681891, 1), (191735057, 1), (8399183929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP4241
  · exact FacP6.primeP1681891
  · exact FacP10.primeP191735057
  · exact FacP13.primeP8399183929

private theorem hprime_9194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1667, 1), (17203, 1), (8912107, 1), (54268667, 1), (259076351411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP1.primeP17203
  · exact FacP8.primeP8912107
  · exact FacP9.primeP54268667
  · exact FacP15.primeP259076351411

private theorem hprime_9195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (11311, 1), (570249910117632066799971817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP1.primeP11311
  · exact FacP27.primeP570249910117632066799971817

private theorem hprime_9196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (107, 1), (22567, 1), (415187, 1), (115596786478520415823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP1.primeP22567
  · exact FacP5.primeP415187
  · exact FacP23.primeP115596786478520415823

private theorem hprime_9197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (60347303, 1), (59523418628657046829827013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP60347303
  · exact FacP26.primeP59523418628657046829827013

private theorem hprime_9198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (114405555270463, 1), (640742622993396107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP114405555270463
  · exact FacP21.primeP640742622993396107

private theorem hprime_9199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1719550727, 1), (8754973859, 1), (251938400159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP11.primeP1719550727
  · exact FacP13.primeP8754973859
  · exact FacP14.primeP251938400159

def facTablePart_22 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 1867251431399, Q := 1729446001920, lo := 4230614, hi := 8461226, k := 1491905366315, N0 := 39837237494766780265633776177704515285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3209, 1), (516991, 1), (58573385575398468655633, 1)], hprime := hprime_8800, heq := rfl },
  { C := 3380195, D := 1824768, P := 1867231435453, Q := 1729427481600, lo := 4231641, hi := 8463279, k := 1491527484265, N0 := 39836384282281601733555022553225411735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (467, 1), (347177921, 1), (442991947768054144249, 1)], hprime := hprime_8801, heq := rfl },
  { C := 3380195, D := 1824768, P := 1867191443561, Q := 1729390440960, lo := 4233695, hi := 8467388, k := 1490771720165, N0 := 39834677884722006047257472910742571035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (240989179859, 1), (6854511347614953045251, 1)], hprime := hprime_8802, heq := rfl },
  { C := 3380195, D := 1824768, P := 1867051471939, Q := 1729260798720, lo := 4240903, hi := 8481803, k := 1488126545815, N0 := 39828705781076415612745604030043975785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (9311, 1), (27417460859, 1), (77948412897416077, 1)], hprime := hprime_8803, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866951492209, Q := 1729168197120, lo := 4246067, hi := 8492131, k := 1486237135565, N0 := 39824440266865750509550988037155786035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (22153, 1), (44084534481803525269972283, 1)], hprime := hprime_8804, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795865904179, Q := 1663328459520, lo := 42489873, hi := 84979742, k := 142866447815, N0 := 36849477182057182146758355584000393785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2287, 1), (1977573154399, 1), (19874509556156579, 1)], hprime := hprime_8805, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866891504371, Q := 1729112636160, lo := 4249172, hi := 8498340, k := 1485103489415, N0 := 39821881067982396959074048867324337785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (517501, 1), (3190974336348176735492838559, 1)], hprime := hprime_8806, heq := rfl },
  { C := 3380195, D := 1824768, P := 59199842969, Q := 54830822400, lo := 4252729, hi := 8505455, k := 47053807445, N0 := 40042826149462408261075132351504555, pe := [(5, 1), (23, 1), (3673, 1), (94799479514346543545911131409, 1)], hprime := hprime_8807, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866711540857, Q := 1728945953280, lo := 4258514, hi := 8517025, k := 1481702550965, N0 := 39814203964726041109122468274386588235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (307, 1), (2287, 1), (408677, 1), (1148171, 1), (172807052475047, 1)], hprime := hprime_8808, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866691544911, Q := 1728927432960, lo := 4259555, hi := 8519107, k := 1481324668915, N0 := 39813350998937714977783333108185782285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (157, 1), (5591, 1), (283979, 1), (13809709, 1), (11153549871209, 1)], hprime := hprime_8809, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866631557073, Q := 1728871872000, lo := 4262680, hi := 8525357, k := 1480191022765, N0 := 39810792156394259339485842822534097235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (4302203, 1), (59757617, 1), (6052210154505799, 1)], hprime := hprime_8810, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866511581397, Q := 1728760750080, lo := 4268945, hi := 8537887, k := 1477923730465, N0 := 39805674718004200463630480709509024735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1049, 1), (1709, 1), (2971, 1), (44273053965692995526357, 1)], hprime := hprime_8811, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866411601667, Q := 1728668148480, lo := 4274181, hi := 8548358, k := 1476034320215, N0 := 39801410437277797364133957008012322985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3341817619291523, 1), (493887974343269393, 1)], hprime := hprime_8812, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866331617883, Q := 1728594067200, lo := 4278379, hi := 8556755, k := 1474522792015, N0 := 39797999177161243151696483685667159985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (863, 1), (28587756083, 1), (5145644238235960307, 1)], hprime := hprime_8813, heq := rfl },
  { C := 3380195, D := 1824768, P := 7467350459, Q := 6916250880, lo := 4287724, hi := 8575444, k := 5886832175, N0 := 637113312368290395663359972086225, pe := [(5, 2), (7, 1), (23, 1), (16189, 1), (108080257123, 1), (90465794719247, 1)], hprime := hprime_8814, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866151654369, Q := 1728427384320, lo := 4287856, hi := 8575709, k := 1471121853565, N0 := 39790324376408843041981342036660188035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (4021, 1), (7742483181323480790586654393, 1)], hprime := hprime_8815, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866111662477, Q := 1728390343680, lo := 4289968, hi := 8579933, k := 1470366089465, N0 := 39788618965636656958642266227290537735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (31657455804641, 1), (106148557746027319, 1)], hprime := hprime_8816, heq := rfl },
  { C := 3380195, D := 1824768, P := 1866091666531, Q := 1728371823360, lo := 4291025, hi := 8582047, k := 1469988207415, N0 := 39787766273955944605902707125843395785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (386891, 1), (203188896397, 1), (2998303924429531, 1)], hprime := hprime_8817, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865911703017, Q := 1728205140480, lo := 4300561, hi := 8601118, k := 1466587268965, N0 := 39780092459990954099146039309949614235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1371015377, 1), (1203195492284618838348457, 1)], hprime := hprime_8818, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865811723287, Q := 1728112538880, lo := 4305878, hi := 8611752, k := 1464697858715, N0 := 39775829549802619892647395932221232485, pe := [(5, 1), (7, 2), (13, 2), (19, 1), (29, 1), (53, 1), (5521, 1), (30893, 1), (599303, 1), (321821240990681, 1)], hprime := hprime_8819, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865631759773, Q := 1727945856000, lo := 4315483, hi := 8630962, k := 1461296920265, N0 := 39768156887089607256008947588292839735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (500559324739, 1), (19727687052674321753, 1)], hprime := hprime_8820, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865491788151, Q := 1727816213760, lo := 4322984, hi := 8645965, k := 1458651745915, N0 := 39762189772202587592009363086110929285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (370753829, 1), (1591345501, 1), (2794685244189271, 1)], hprime := hprime_8821, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865451796259, Q := 1727779173120, lo := 4325132, hi := 8650262, k := 1457895981815, N0 := 39760484964467151821589354619199339785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1301, 1), (6635195795830208258606377849, 1)], hprime := hprime_8822, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865431800313, Q := 1727760652800, lo := 4326207, hi := 8652412, k := 1457518099765, N0 := 39759632574304814625309329188981228235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (733, 1), (2053, 1), (57664505370914008762524419, 1)], hprime := hprime_8823, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865311824637, Q := 1727649530880, lo := 4332669, hi := 8665335, k := 1455250807465, N0 := 39754518425206121092648879853000123735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (859, 1), (43397, 1), (84697, 1), (53016287, 1), (13113815987, 1)], hprime := hprime_8824, heq := rfl },
  { C := 3380195, D := 1824768, P := 1865131861123, Q := 1727482848000, lo := 4342399, hi := 8684795, k := 1451849869015, N0 := 39746847818300211795507251994724210985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (311, 1), (5059, 1), (25550917552429717328434271, 1)], hprime := hprime_8825, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795665944719, Q := 1663143256320, lo := 43639405, hi := 87278806, k := 139087627315, N0 := 36841271656427214027365700493200014285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16640933227, 1), (91805704612120997769917, 1)], hprime := hprime_8826, heq := rfl },
  { C := 3380195, D := 1824768, P := 1864432003013, Q := 1726834636800, lo := 4380676, hi := 8761349, k := 1438623997265, N0 := 39717024715761540401790040430106370735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (194221574137, 1), (9349420307661314071, 1)], hprime := hprime_8827, heq := rfl },
  { C := 3380195, D := 1824768, P := 1864412007067, Q := 1726816116480, lo := 4381780, hi := 8763557, k := 1438246115215, N0 := 39716172791582146629129294309969487985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5189, 1), (45341764249187240629068569593, 1)], hprime := hprime_8828, heq := rfl },
  { C := 3380195, D := 1824768, P := 1864312027337, Q := 1726723514880, lo := 4387309, hi := 8774615, k := 1436356704965, N0 := 39711913307738984655125351741661906235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (40165177333952640199779867546929, 1)], hprime := hprime_8829, heq := rfl },
  { C := 3380195, D := 1824768, P := 1864132063823, Q := 1726556832000, lo := 4397297, hi := 8794591, k := 1432955766515, N0 := 39704246812447282036977364854690953485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (686977, 1), (342380844259080284492046601, 1)], hprime := hprime_8830, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863992092201, Q := 1726427189760, lo := 4405098, hi := 8810194, k := 1430310592165, N0 := 39698284494443503498470361485698163035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (8951, 1), (2021024247429843006009681949, 1)], hprime := hprime_8831, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863812128687, Q := 1726260506880, lo := 4415171, hi := 8830340, k := 1426909653715, N0 := 39690619314868347017600339709544797485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (821, 1), (67607, 1), (318002565121, 1), (3215415982393, 1)], hprime := hprime_8832, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795565964989, Q := 1663050654720, lo := 44237917, hi := 88475830, k := 137198217065, N0 := 36837169236246747190918843028741904535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (45613, 1), (207618535307, 1), (1068236162455349, 1)], hprime := hprime_8833, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863592173281, Q := 1726056783360, lo := 4427548, hi := 8855093, k := 1422752951165, N0 := 39681251767115517395846536442787452035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (141843131, 1), (1684424787547, 1), (6887128158137, 1)], hprime := hprime_8834, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863532185443, Q := 1726001222400, lo := 4430936, hi := 8861869, k := 1421619305015, N0 := 39678697173240075325842475160817558985, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (44053, 1), (2708851, 1), (165436499, 1), (230871858167, 1)], hprime := hprime_8835, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795545969043, Q := 1663032134400, lo := 44359603, hi := 88719203, k := 136820335015, N0 := 36836348779621415201489429142325648985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (449, 1), (3677, 1), (36071381, 1), (3664278965324796229, 1)], hprime := hprime_8836, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789027290647, Q := 1656994510080, lo := 443647256, hi := 887294509, k := 13630786715, N0 := 36569366926760587085367296418461168485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241363, 1), (18538906621, 1), (338902961282923393, 1)], hprime := hprime_8837, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863412209767, Q := 1725890100480, lo := 4437728, hi := 8875454, k := 1419352012715, N0 := 39673588232186043586573971055156070485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1645183007762224490423967284062039, 1)], hprime := hprime_8838, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863392213821, Q := 1725871580160, lo := 4438863, hi := 8877722, k := 1418974130665, N0 := 39672736773989593237532504245100416535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (599, 1), (70134409, 1), (14193687197653093061, 1)], hprime := hprime_8839, heq := rfl },
  { C := 3380195, D := 1824768, P := 1863052282739, Q := 1725556734720, lo := 4458236, hi := 8916469, k := 1412550135815, N0 := 39658263382598767574685406404397985785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1644547517420641408861099166676259, 1)], hprime := hprime_8840, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862792335441, Q := 1725315970560, lo := 4473171, hi := 8946338, k := 1407637669165, N0 := 39647197276764096334581928947112590035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (142097, 1), (1838312123, 1), (6293917779880787939, 1)], hprime := hprime_8841, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862732347603, Q := 1725260409600, lo := 4476632, hi := 8953261, k := 1406504023015, N0 := 39644643779319109378976171924157352985, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (61, 1), (4484911, 1), (17519409719603178572663, 1)], hprime := hprime_8842, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862632367873, Q := 1725167808000, lo := 4482413, hi := 8964823, k := 1404614612765, N0 := 39640388132982540305366294262401067235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (15616669687261, 1), (4576509533377948163, 1)], hprime := hprime_8843, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862612371927, Q := 1725149287680, lo := 4483571, hi := 8967139, k := 1404236730715, N0 := 39639537031125987868504276336525176485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (133447, 1), (32500742464961562596644403, 1)], hprime := hprime_8844, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862452404359, Q := 1725001125120, lo := 4492858, hi := 8985713, k := 1401213674315, N0 := 39632728545202704907927624207222447285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (281, 1), (5854245119, 1), (142722171230950042183, 1)], hprime := hprime_8845, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795445989313, Q := 1662939532800, lo := 44978257, hi := 89956510, k := 134930924765, N0 := 36832246633548562143642147742621203235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (5466052498909, 1), (6815273492877497981, 1)], hprime := hprime_8846, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862332428683, Q := 1724890003200, lo := 4499850, hi := 8999697, k := 1398946382015, N0 := 39627622564510901977534541600900529985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (67065151, 1), (12610753719591907085123, 1)], hprime := hprime_8847, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862212453007, Q := 1724778881280, lo := 4506864, hi := 9013726, k := 1396679089715, N0 := 39622516912748235581460950272283009485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4793, 1), (145559413, 1), (3726274549, 1), (632022032879, 1)], hprime := hprime_8848, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862152465169, Q := 1724723320320, lo := 4510380, hi := 9020757, k := 1395545443565, N0 := 39619964210215328583793963837113398035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (2657, 1), (2683, 1), (24247, 1), (3213439, 1), (5612752573429, 1)], hprime := hprime_8849, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795425993367, Q := 1662921012480, lo := 45104072, hi := 90208142, k := 134553042715, N0 := 36831426231744752909932649069155680485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5867, 1), (260324583359815978284643688917, 1)], hprime := hprime_8850, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862092477331, Q := 1724667759360, lo := 4513902, hi := 9027800, k := 1394411797415, N0 := 39617411589914705719706850221369885785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6449, 1), (254745460795585694958046720691, 1)], hprime := hprime_8851, heq := rfl },
  { C := 3380195, D := 1824768, P := 1862012493547, Q := 1724593678080, lo := 4518606, hi := 9037209, k := 1392900269215, N0 := 39614008224097428330937167563930245985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (274357, 1), (315131542213199442135533333, 1)], hprime := hprime_8852, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861912513817, Q := 1724501076480, lo := 4524501, hi := 9048998, k := 1391010858965, N0 := 39609754222406541928924746290695944235, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (113, 1), (183089, 1), (115227187953936816386393, 1)], hprime := hprime_8853, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861892517871, Q := 1724482556160, lo := 4525681, hi := 9051360, k := 1390632976915, N0 := 39608903449479126026382219642524450285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1051, 1), (1814737, 1), (27241401101, 1), (4516080370951, 1)], hprime := hprime_8854, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861732550303, Q := 1724334393600, lo := 4535151, hi := 9070300, k := 1387609920515, N0 := 39602097594988935340361497734856895485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (631, 1), (464332711, 1), (37118920482256681129, 1)], hprime := hprime_8855, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861532590843, Q := 1724149190400, lo := 4547047, hi := 9094091, k := 1383831100015, N0 := 39593591099199038318634323544533443985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (1231707193827247138924508969183, 1)], hprime := hprime_8856, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795366005529, Q := 1662865451520, lo := 45485796, hi := 90971588, k := 133419396565, N0 := 36828965081154847964524068261709845035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (11057, 1), (174281, 1), (1147021, 1), (53149621311419849, 1)], hprime := hprime_8857, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861492598951, Q := 1724112149760, lo := 4549434, hi := 9098865, k := 1383075335915, N0 := 39591889909684104425728719132370219285, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (311, 1), (15733, 1), (30341, 1), (5216747, 1), (2520701234099, 1)], hprime := hprime_8858, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861252647599, Q := 1723889905920, lo := 4563811, hi := 9127618, k := 1378540751315, N0 := 39581683540095819648373905640701130285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (828431561, 1), (4394838751, 1), (1031634786037, 1)], hprime := hprime_8859, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861232651653, Q := 1723871385600, lo := 4565013, hi := 9130023, k := 1378162869265, N0 := 39580833068686778902290912663758666735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34313, 1), (47834250569645869337803561453, 1)], hprime := hprime_8860, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861192659761, Q := 1723834344960, lo := 4567420, hi := 9134836, k := 1377407105165, N0 := 39579132153279458787984884316349106035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (937, 1), (17789, 1), (672233187319, 1), (20925212918861, 1)], hprime := hprime_8861, heq := rfl },
  { C := 3380195, D := 1824768, P := 1861112675977, Q := 1723760263680, lo := 4572241, hi := 9144479, k := 1375895576965, N0 := 39575730432107864070812658047431450235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (176977, 1), (9273097881849692116353146057, 1)], hprime := hprime_8862, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860812736787, Q := 1723482458880, lo := 4590415, hi := 9180827, k := 1370227346215, N0 := 39562975279725549329764795846570144985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1640596113610845918713033209478339, 1)], hprime := hprime_8863, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860752748949, Q := 1723426897920, lo := 4594068, hi := 9188132, k := 1369093700065, N0 := 39560424495945938782294841864676181535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1640490337795809196860661076702309, 1)], hprime := hprime_8864, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860692761111, Q := 1723371336960, lo := 4597727, hi := 9195450, k := 1367960053915, N0 := 39557873794398612368404760702208317285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (6806574960127709698153601940599, 1)], hprime := hprime_8865, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860652769219, Q := 1723334296320, lo := 4600169, hi := 9200336, k := 1367204289815, N0 := 39556173372384997055577969271355351785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7625237842533229, 1), (215116444394552671, 1)], hprime := hprime_8866, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860592781381, Q := 1723278735360, lo := 4603838, hi := 9207674, k := 1366070643665, N0 := 39553622807891477530987676141264319535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4122736191913, 1), (13718778929359975217, 1)], hprime := hprime_8867, heq := rfl },
  { C := 3380195, D := 1824768, P := 132082893557, Q := 122335012800, lo := 4608104, hi := 9216205, k := 96887157185, N0 := 199331875610650021841353112362634815, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (1543384532873, 1), (12341370116696529767, 1)], hprime := hprime_8868, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795266025799, Q := 1662772849920, lo := 46136623, hi := 92273244, k := 131529986315, N0 := 36824863346243415574576150959135895285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (123771503, 1), (1762524541532718547932479, 1)], hprime := hprime_8869, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860332834083, Q := 1723037971200, lo := 4619808, hi := 9239614, k := 1361158177015, N0 := 39542571311992620690241602935349214985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (67, 1), (52223, 1), (245477, 1), (10984483, 1), (260570207507, 1)], hprime := hprime_8870, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860112878677, Q := 1722834247680, lo := 4633412, hi := 9266820, k := 1357001474465, N0 := 39533221252305550143140752599875632735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (379, 1), (5821, 1), (1638056929, 1), (1404451072369913, 1)], hprime := hprime_8871, heq := rfl },
  { C := 3380195, D := 1824768, P := 1860032894893, Q := 1722760166400, lo := 4638379, hi := 9276755, k := 1355489946265, N0 := 39529821504708774631885473997184357735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2579, 1), (3559, 1), (6562058761, 1), (27215614324849009, 1)], hprime := hprime_8872, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859992903001, Q := 1722723125760, lo := 4640867, hi := 9281730, k := 1354734182165, N0 := 39528121685731909631977749908789453035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (71209, 1), (23018871293800923214727092801, 1)], hprime := hprime_8873, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859852931379, Q := 1722593483520, lo := 4649596, hi := 9299189, k := 1352089007815, N0 := 39522172607125876599830270467398633785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1638904109770925838682573936031459, 1)], hprime := hprime_8874, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859812939487, Q := 1722556442880, lo := 4652096, hi := 9304190, k := 1351333243715, N0 := 39520472952613579867082292017855927485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (347, 1), (15773, 1), (11836033343, 1), (588323848414781, 1)], hprime := hprime_8875, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859752951649, Q := 1722500881920, lo := 4655852, hi := 9311701, k := 1350199597565, N0 := 39517923539372038212610218359730284035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (16249, 1), (3477620712094312074567092429, 1)], hprime := hprime_8876, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859692963811, Q := 1722445320960, lo := 4659614, hi := 9319225, k := 1349065951415, N0 := 39515374208362780691718017521030739785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10139, 1), (615848489, 1), (262427793878389297729, 1)], hprime := hprime_8877, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859552992189, Q := 1722315678720, lo := 4668417, hi := 9336831, k := 1346420777065, N0 := 39509426089133395884669054306277744535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (93319, 1), (16995856561130263241743667, 1)], hprime := hprime_8878, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859493004351, Q := 1722260117760, lo := 4672200, hi := 9344398, k := 1345287130915, N0 := 39506877032231752142376429532331864285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (6563, 1), (108674407, 1), (5232283060600912741, 1)], hprime := hprime_8879, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859333036783, Q := 1722111955200, lo := 4682320, hi := 9364637, k := 1342264074515, N0 := 39500079949185202371542141696781557485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3863, 1), (116744137, 1), (3632042495013400673969, 1)], hprime := hprime_8880, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859213061107, Q := 1722000833280, lo := 4689940, hi := 9379877, k := 1339996782215, N0 := 39494982520650949333455832310773956985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (278041, 1), (31704752651951, 1), (185789620889429, 1)], hprime := hprime_8881, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859193065161, Q := 1721982312960, lo := 4691213, hi := 9382422, k := 1339618900165, N0 := 39494132981207795434611397953993951035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (1985128241, 1), (1680255238124342503739, 1)], hprime := hprime_8882, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859133077323, Q := 1721926752000, lo := 4695034, hi := 9390066, k := 1338485254015, N0 := 39491584417699856493798010096604665985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2503, 1), (9802033883, 1), (66748305172130981911, 1)], hprime := hprime_8883, heq := rfl },
  { C := 3380195, D := 1824768, P := 1859093085431, Q := 1721889711360, lo := 4697586, hi := 9395169, k := 1337729489915, N0 := 39489885421045832829689014202470753285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (659, 1), (6533715394639, 1), (3195994464923461, 1)], hprime := hprime_8884, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795126054177, Q := 1662643207680, lo := 47079840, hi := 94159677, k := 128884811965, N0 := 36819121301118069518688473226187495235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (661, 1), (32987, 1), (887849, 1), (1609558195041314927, 1)], hprime := hprime_8885, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858853134079, Q := 1721667467520, lo := 4712955, hi := 9425908, k := 1333194905315, N0 := 39479692208623009425113851818977536285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (201251, 1), (12524903513021, 1), (22396288747901, 1)], hprime := hprime_8886, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858793146241, Q := 1721611906560, lo := 4716814, hi := 9433625, k := 1332061259165, N0 := 39477144111098013907919743271669480035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (857, 1), (21517, 1), (147547555769, 1), (46282898292313, 1)], hprime := hprime_8887, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858653174619, Q := 1721482264320, lo := 4725843, hi := 9451684, k := 1329416084815, N0 := 39471198869998573776166328736829956785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1636790332573028147466984397131659, 1)], hprime := hprime_8888, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858593186781, Q := 1721426703360, lo := 4729724, hi := 9459445, k := 1328282438665, N0 := 39468651046581192037571796254275564535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (10093, 1), (14983, 1), (9126613, 1), (2152210422338797, 1)], hprime := hprime_8889, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858553194889, Q := 1721389662720, lo := 4732315, hi := 9464627, k := 1327526674565, N0 := 39466952543320873174942037276698247035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (665560897130031807143131807451, 1)], hprime := hprime_8890, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858353235429, Q := 1721204459520, lo := 4745313, hi := 9490624, k := 1323747854065, N0 := 39458460575234506418992394518318987535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29483, 1), (48023, 1), (2933839057, 1), (393908748380393, 1)], hprime := hprime_8891, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858313243537, Q := 1721167418880, lo := 4747922, hi := 9495841, k := 1322992089965, N0 := 39456762291260278579242296392544601235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (3061, 1), (5541121, 1), (8949937, 1), (1938207824117, 1)], hprime := hprime_8892, heq := rfl },
  { C := 3380195, D := 1824768, P := 1858113284077, Q := 1720982215680, lo := 4761010, hi := 9522016, k := 1319213269465, N0 := 39448271419604366937690957893179997735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (233691368262814294231159965008027, 1)], hprime := hprime_8893, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857953316509, Q := 1720834053120, lo := 4771534, hi := 9543065, k := 1316190213065, N0 := 39441479380137910693088869649097108535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4943, 1), (43049, 1), (53231, 1), (201253867, 1), (717469416431, 1)], hprime := hprime_8894, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857933320563, Q := 1720815532800, lo := 4772853, hi := 9545703, k := 1315812331015, N0 := 39440630416320745729303545028299796985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1831, 1), (893240153454591744461836392869, 1)], hprime := hprime_8895, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857833340833, Q := 1720722931200, lo := 4779459, hi := 9558915, k := 1313922920765, N0 := 39436385734288727799676709956690071235, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (2879, 1), (965989, 1), (11091533797, 1), (56944883117, 1)], hprime := hprime_8896, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857813344887, Q := 1720704410880, lo := 4780783, hi := 9561562, k := 1313545038715, N0 := 39435536825293085591611300548843492485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (191, 1), (27867247, 1), (42974653, 1), (230621070744349, 1)], hprime := hprime_8897, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857753357049, Q := 1720648849920, lo := 4784758, hi := 9569512, k := 1312411392565, N0 := 39432990153127681723134987538254489035, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (3413, 1), (449409037277, 1), (2000171087471173, 1)], hprime := hprime_8898, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857593389481, Q := 1720500687360, lo := 4795392, hi := 9590780, k := 1309388336165, N0 := 39426199429377771615810864404989187035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (40317691, 1), (132088077921472947433657, 1)], hprime := hprime_8899, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857513405697, Q := 1720426606080, lo := 4800727, hi := 9601451, k := 1307876807965, N0 := 39422804286788907585028463690159467235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (59409689, 1), (14115510281, 1), (3741697405801, 1)], hprime := hprime_8900, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857293450291, Q := 1720222882560, lo := 4815463, hi := 9630923, k := 1303720105415, N0 := 39413468398465469391525695902450313785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1146642967, 1), (1277737523, 1), (35985358536329, 1)], hprime := hprime_8901, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794966086609, Q := 1662495045120, lo := 48206348, hi := 96412693, k := 125861755565, N0 := 36812559512047187297730279375182366035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (355731274497029, 1), (4291278488908655021, 1)], hprime := hprime_8902, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857153478669, Q := 1720093240320, lo := 4824890, hi := 9649776, k := 1301074931065, N0 := 39407527954249270385264862500799910535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (431, 1), (307833531767, 1), (115110503403594031, 1)], hprime := hprime_8903, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857113486777, Q := 1720056199680, lo := 4827590, hi := 9655177, k := 1300319166965, N0 := 39405830766705497659913068634040180235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (5333, 1), (1139998963619, 1), (402968730839221, 1)], hprime := hprime_8904, heq := rfl },
  { C := 3380195, D := 1824768, P := 1857093490831, Q := 1720037679360, lo := 4828941, hi := 9657879, k := 1299941284915, N0 := 39404982186638991986167150503897998285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (19687282667458884005189566311973, 1)], hprime := hprime_8905, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856993511101, Q := 1719945077760, lo := 4835710, hi := 9671417, k := 1298051874665, N0 := 39400739423360270506737347885563920535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (479, 1), (21907492231, 1), (112907985808186279, 1)], hprime := hprime_8906, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788967302809, Q := 1656938949120, lo := 483875357, hi := 967750711, k := 12497140565, N0 := 36566914547614323055145149683132581035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (767670947, 1), (710783600584672651193, 1)], hprime := hprime_8907, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856853539479, Q := 1719815435520, lo := 4845219, hi := 9690435, k := 1295406700315, N0 := 39394799938520719725575030710551341285, pe := [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (500597795431411, 1), (2296511488878289, 1)], hprime := hprime_8908, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856733563803, Q := 1719704313600, lo := 4853400, hi := 9706798, k := 1293139408015, N0 := 39389709307855288396758207730434607985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (751, 1), (3667759740651631732845631573, 1)], hprime := hprime_8909, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856693571911, Q := 1719667272960, lo := 4856134, hi := 9712265, k := 1292383643915, N0 := 39388012504062174961445820354330007285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (85965303325211813921114441446861, 1)], hprime := hprime_8910, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856613588127, Q := 1719593191680, lo := 4861611, hi := 9723219, k := 1290872115715, N0 := 39384619006118993602260876028022271485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1367, 1), (3593, 1), (80849, 1), (77600251424114721677, 1)], hprime := hprime_8911, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794906098771, Q := 1662439484160, lo := 48642867, hi := 97285731, k := 124728109415, N0 := 36810098991904794043100723516669957785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (59419, 1), (77747, 1), (14569019, 1), (20756237, 1), (1092677021, 1)], hprime := hprime_8912, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856553600289, Q := 1719537630720, lo := 4865727, hi := 9731451, k := 1289738469565, N0 := 39382073978599272405382019405955252035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3527, 1), (463026511087910646531467060167, 1)], hprime := hprime_8913, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856453620559, Q := 1719445029120, lo := 4872603, hi := 9745203, k := 1287849059315, N0 := 39377832448804812929650309079012662285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (207160411001237, 1), (606337493621724239, 1)], hprime := hprime_8914, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856433624613, Q := 1719426508800, lo := 4873981, hi := 9747958, k := 1287471177265, N0 := 39376984170256682412363924620099510735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (369287979319447, 1), (631672504948185941, 1)], hprime := hprime_8915, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856393632721, Q := 1719389468160, lo := 4876738, hi := 9753474, k := 1286715413165, N0 := 39375287640571182755651113308748574035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (332743, 1), (92391809, 1), (231447641, 1), (229478137327, 1)], hprime := hprime_8916, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856133685423, Q := 1719148704000, lo := 4894743, hi := 9789483, k := 1281802946515, N0 := 39364261088465179767466461995416893485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (425130361, 1), (3839659525715889863616599, 1)], hprime := hprime_8917, heq := rfl },
  { C := 3380195, D := 1824768, P := 1856033705693, Q := 1719056102400, lo := 4901704, hi := 9803406, k := 1279913536265, N0 := 39360020518047368516833267895112127735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1162372147763, 1), (82598837193606278959, 1)], hprime := hprime_8918, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855833746233, Q := 1718870899200, lo := 4915689, hi := 9831376, k := 1276134715765, N0 := 39351540062480780462065819856386756235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (789031, 1), (134695549, 1), (17874503709690209, 1)], hprime := hprime_8919, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794826114987, Q := 1662365402880, lo := 49237387, hi := 98474770, k := 123216581215, N0 := 36806818426298489466941117868871789985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1526303894932551916522542727301339, 1)], hprime := hprime_8920, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855613790827, Q := 1718667175680, lo := 4931169, hi := 9862335, k := 1271978013215, N0 := 39342212616671846649429994863090453985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (14207, 1), (694910873, 1), (989517675433479947, 1)], hprime := hprime_8921, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855553802989, Q := 1718611614720, lo := 4935408, hi := 9870813, k := 1270844367065, N0 := 39339668959690194345549018564791754535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (1056151703, 1), (1533866846541286473829, 1)], hprime := hprime_8922, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855313851637, Q := 1718389370880, lo := 4952441, hi := 9904879, k := 1266309782465, N0 := 39329495154086426465823841565857948735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (232987738242862631236182823766227, 1)], hprime := hprime_8923, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855293855691, Q := 1718370850560, lo := 4953866, hi := 9907729, k := 1265931900415, N0 := 39328647396342762127876651629976758785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (941491, 1), (575890409, 1), (73363808524843721, 1)], hprime := hprime_8924, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855193875961, Q := 1718278248960, lo := 4961003, hi := 9922004, k := 1264042490165, N0 := 39324408744678247327440489982947641035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (2046051749871589647547809259997, 1)], hprime := hprime_8925, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855133888123, Q := 1718222688000, lo := 4965296, hi := 9930589, k := 1262908844015, N0 := 39321865663322583958618623420631635985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2639789, 1), (8956397, 1), (610331598023720291, 1)], hprime := hprime_8926, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855053904339, Q := 1718148606720, lo := 4971032, hi := 9942060, k := 1261397315815, N0 := 39318475016098585896869270167762005785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (64303, 1), (193556102411695733209901263, 1)], hprime := hprime_8927, heq := rfl },
  { C := 3380195, D := 1824768, P := 1855013912447, Q := 1718111566080, lo := 4973904, hi := 9947806, k := 1260641551715, N0 := 39316779747308109621714508754277923485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (107, 1), (16449117437279, 1), (54489819971824739, 1)], hprime := hprime_8928, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854953924609, Q := 1718056005120, lo := 4978220, hi := 9956438, k := 1259507905565, N0 := 39314236912649298653632260650240216035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (2273, 1), (2128301972795023448978528609, 1)], hprime := hprime_8929, heq := rfl },
  { C := 3380195, D := 1824768, P := 9385085443, Q := 8692454400, lo := 4978444, hi := 9956885, k := 6372157015, N0 := 1006375508153656081524997932226985, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (2963, 1), (1642009432411, 1), (13523941347031, 1)], hprime := hprime_8930, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854933928663, Q := 1718037484800, lo := 4979661, hi := 9959318, k := 1259130023515, N0 := 39313389319370202582844816353211224485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (3713545083129121949622071570801, 1)], hprime := hprime_8931, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854893936771, Q := 1718000444160, lo := 4982544, hi := 9965085, k := 1258374259415, N0 := 39311694160222771819129885365628607785, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (9377, 1), (90109080407, 1), (3028744149243913, 1)], hprime := hprime_8932, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854813952987, Q := 1717926362880, lo := 4988321, hi := 9976639, k := 1256862731215, N0 := 39308303951570955803139853816364839985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (2286164672699448604186511268403, 1)], hprime := hprime_8933, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788947306863, Q := 1656920428800, lo := 498957156, hi := 997914309, k := 12119258515, N0 := 36566097106172742630311072509006629485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2859733, 1), (530231903263346868778707683, 1)], hprime := hprime_8934, heq := rfl },
  { C := 3380195, D := 1824768, P := 2784345498743, Q := 2578861958400, lo := 500006, hi := 1000009, k := 18823087707515, N0 := 88578970212627336454356877332740516485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (9924277747, 1), (12762814370571410213153, 1)], hprime := hprime_8935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2784325502797, Q := 2578843438080, lo := 500013, hi := 1000022, k := 18822709825465, N0 := 88577697944422213199246235912859889735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3673136966386987899616265225496989, 1)], hprime := hprime_8936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2784225523067, Q := 2578750836480, lo := 500045, hi := 1000087, k := 18820820415215, N0 := 88571336740450403812992816845833587985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3672873180196989583785727424666539, 1)], hprime := hprime_8937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2784025563607, Q := 2578565633280, lo := 500109, hi := 1000216, k := 18817041594715, N0 := 88558615017775819486984918873665144485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (80669, 1), (18987808739, 1), (342502690845231047, 1)], hprime := hprime_8938, heq := rfl },
  { C := 3380195, D := 1824768, P := 2783805608201, Q := 2578361909760, lo := 500180, hi := 1000358, k := 18812884892165, N0 := 88544622178148089775984598953581463035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (149771, 1), (906206737, 1), (239409546146558059, 1)], hprime := hprime_8939, heq := rfl },
  { C := 3380195, D := 1824768, P := 2783565656849, Q := 2578139665920, lo := 500258, hi := 1000512, k := 18808350307565, N0 := 88529358523085589836451390756811574035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4099, 1), (895616596464191640845646961291, 1)], hprime := hprime_8940, heq := rfl },
  { C := 3380195, D := 1824768, P := 2783365697389, Q := 2577954462720, lo := 500322, hi := 1000642, k := 18804571487065, N0 := 88516639815594757075038829496933434535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (229, 1), (859, 1), (953, 1), (2039, 1), (2761590899, 1), (8893296673, 1)], hprime := hprime_8941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2783305709551, Q := 2577898901760, lo := 500342, hi := 1000680, k := 18803437840915, N0 := 88512824381517456202704785561059874285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (487, 1), (1894727, 1), (675321007, 1), (66182483736617, 1)], hprime := hprime_8942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2783065758199, Q := 2577676657920, lo := 500419, hi := 1000836, k := 18798903256315, N0 := 88497563467531094049167338011826625285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29157017, 1), (21003001001, 1), (5992659533060327, 1)], hprime := hprime_8943, heq := rfl },
  { C := 3380195, D := 1824768, P := 187640530997, Q := 173792424960, lo := 5004219, hi := 10008434, k := 126745414145, N0 := 402287838182165384009087245642528255, pe := [(5, 1), (7, 2), (1117, 1), (8676169, 1), (81046409, 1), (2090527409358607, 1)], hprime := hprime_8944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782965778469, Q := 2577584056320, lo := 500452, hi := 1000900, k := 18797013846065, N0 := 88491205141689229338209467624713795535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (80611, 1), (18630533, 1), (58912507, 1), (41474938486049, 1)], hprime := hprime_8945, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782905790631, Q := 2577528495360, lo := 500471, hi := 1000939, k := 18795880199915, N0 := 88487390255827156023074575818347563285, pe := [(5, 1), (7, 2), (13, 2), (23, 1), (53, 1), (151, 1), (919, 1), (3117106913579, 1), (4053038555113, 1)], hprime := hprime_8946, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782725827117, Q := 2577361812480, lo := 500529, hi := 1001055, k := 18792479261465, N0 := 88475946091634640879149137315805461735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (54759963045007993958766691515967, 1)], hprime := hprime_8947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782645843333, Q := 2577287731200, lo := 500555, hi := 1001107, k := 18790967733265, N0 := 88470860033997899423301908348573258735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (347, 1), (17271451, 1), (311841839526534570199, 1)], hprime := hprime_8948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782225928467, Q := 2576898804480, lo := 500691, hi := 1001379, k := 18783032210215, N0 := 88444160629846627342850246837198752985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (398933, 1), (9811656707305517023134559, 1)], hprime := hprime_8949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782125948737, Q := 2576806202880, lo := 500723, hi := 1001444, k := 18781142799965, N0 := 88437804222758059082089408903361571235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (499, 1), (641, 1), (881959733289674847834543767, 1)], hprime := hprime_8950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2782045964953, Q := 2576732121600, lo := 500749, hi := 1001495, k := 18779631271765, N0 := 88432719261551772740640484195144024235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (118294354686952669989419627985719, 1)], hprime := hprime_8951, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781806013601, Q := 2576509877760, lo := 500827, hi := 1001651, k := 18775096687165, N0 := 88417465255077277807812353477703108035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (61, 1), (169195913, 1), (352778102826255070259, 1)], hprime := hprime_8952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781766021709, Q := 2576472837120, lo := 500840, hi := 1001677, k := 18774340923065, N0 := 88414923048581748415687467188347998535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (573872221141, 1), (220305381670069021181, 1)], hprime := hprime_8953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781706033871, Q := 2576417276160, lo := 500859, hi := 1001716, k := 18773207276915, N0 := 88411109807365357772150031770503750285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (10427, 1), (187634233, 1), (45705058526373506989, 1)], hprime := hprime_8954, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854534009743, Q := 1717667078400, lo := 5008650, hi := 10017298, k := 1251572382515, N0 := 39296439372541577617292962865907041485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3209, 1), (7868431, 1), (2225410224158858816029, 1)], hprime := hprime_8955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781626050087, Q := 2576343194880, lo := 500885, hi := 1001768, k := 18771695748715, N0 := 88406025613660390010779920043596462485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (105733, 1), (58469496290521989242919931, 1)], hprime := hprime_8956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781526070357, Q := 2576250593280, lo := 500918, hi := 1001832, k := 18769806338465, N0 := 88399670577109890643016962433527600735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (83, 1), (89, 1), (9522740947, 1), (73087613515892477, 1)], hprime := hprime_8957, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781506074411, Q := 2576232072960, lo := 500924, hi := 1001845, k := 18769428456415, N0 := 88398399597210552147324328517989194785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (659, 1), (2741, 1), (2621020823, 1), (110609944588734901, 1)], hprime := hprime_8958, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781346106843, Q := 2576083910400, lo := 500976, hi := 1001949, k := 18766405400015, N0 := 88388232086944980716102748471386343985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (751, 1), (611189, 1), (614254522176829139577077, 1)], hprime := hprime_8959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2781206135221, Q := 2575954268160, lo := 501021, hi := 1002040, k := 18763760225665, N0 := 88379335995150929826333124043927761535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (439, 1), (64482007, 1), (1778825927, 1), (1193155687039, 1)], hprime := hprime_8960, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780926191977, Q := 2575694983680, lo := 501112, hi := 1002222, k := 18758469876965, N0 := 88361545154690135561931797906303550235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (863, 1), (16843, 1), (2312699961147773784186569, 1)], hprime := hprime_8961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780906196031, Q := 2575676463360, lo := 501119, hi := 1002235, k := 18758091994915, N0 := 88360274448898410844838740055518808285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (30130501, 1), (22961765023, 1), (170842718990243, 1)], hprime := hprime_8962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780866204139, Q := 2575639422720, lo := 501132, hi := 1002261, k := 18757336230815, N0 := 88357733064725722788512581960424690785, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (7753, 1), (24359, 1), (32359, 1), (19938757, 1), (35755173599, 1)], hprime := hprime_8963, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780666244679, Q := 2575454219520, lo := 501197, hi := 1002391, k := 18753557410315, N0 := 88345026692077510064080943614461431285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (947, 1), (283596101801, 1), (102563530780818209, 1)], hprime := hprime_8964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780626252787, Q := 2575417178880, lo := 501210, hi := 1002417, k := 18752801646215, N0 := 88342485527190913030634446371170244985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (88241, 1), (41515658093939782757847775379, 1)], hprime := hprime_8965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780546269003, Q := 2575343097600, lo := 501236, hi := 1002468, k := 18751290118015, N0 := 88337403307060764475181282310489337985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3988193792288527, 1), (918504121745241557, 1)], hprime := hprime_8966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780306317651, Q := 2575120853760, lo := 501314, hi := 1002624, k := 18746755533415, N0 := 88322157523814682900340433535658341785, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (113, 1), (599743637, 1), (244537820412965749459, 1)], hprime := hprime_8967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780146350083, Q := 2574972691200, lo := 501366, hi := 1002728, k := 18743732477015, N0 := 88311994399270931926712070525114114985, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (122800787, 1), (56373578554494408922193, 1)], hprime := hprime_8968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2780066366299, Q := 2574898609920, lo := 501392, hi := 1002780, k := 18742220948815, N0 := 88306913056285147462777549871644932785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (946605929, 1), (94352706006824588184731, 1)], hprime := hprime_8969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779946390623, Q := 2574787488000, lo := 501431, hi := 1002858, k := 18739953656515, N0 := 88299291315914084545475344956194823485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (331, 1), (23789, 1), (236723, 1), (7469122238885097229, 1)], hprime := hprime_8970, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854454025959, Q := 1717592997120, lo := 5014490, hi := 10028978, k := 1250060854315, N0 := 39293049821748034669941913872052067285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1629402853897907305409160848934359, 1)], hprime := hprime_8971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779846410893, Q := 2574694886400, lo := 501463, hi := 1002924, k := 18738064246265, N0 := 88292940116870178078106452252677257735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16993, 1), (148651397, 1), (1449438057306761373209, 1)], hprime := hprime_8972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779726435217, Q := 2574583764480, lo := 501502, hi := 1003002, k := 18735796953965, N0 := 88285318979535865473723314679685209235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (32141, 1), (4408813, 1), (197219051220143344243, 1)], hprime := hprime_8973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779606459541, Q := 2574472642560, lo := 501541, hi := 1003080, k := 18733529661665, N0 := 88277698171130689403659668384397557535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (792551, 1), (1479551756161, 1), (8236963549961, 1)], hprime := hprime_8974, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779426496027, Q := 2574305959680, lo := 501600, hi := 1003197, k := 18730128723215, N0 := 88266267575265056300413245087161823985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (677, 1), (17053, 1), (3819794007246639225545593, 1)], hprime := hprime_8975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779366508189, Q := 2574250398720, lo := 501619, hi := 1003236, k := 18728995077065, N0 := 88262457541107746866490849626935444535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (349, 1), (1613, 1), (106585743734527141608942137, 1)], hprime := hprime_8976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2779046573053, Q := 2573954073600, lo := 501724, hi := 1003444, k := 18722948964265, N0 := 88242138747747339697142592567146651735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (849271, 1), (817160923, 1), (170087806641992543, 1)], hprime := hprime_8977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778626658187, Q := 2573565146880, lo := 501861, hi := 1003718, k := 18715013441215, N0 := 88215473881155403720237515214733809985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1187, 1), (4597, 1), (699089, 1), (1876093, 1), (9644274904021, 1)], hprime := hprime_8978, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854394038121, Q := 1717537436160, lo := 5018880, hi := 10037756, k := 1248927208165, N0 := 39290507754590542281938478749324619035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1629297439543460181710075834514809, 1)], hprime := hprime_8979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778466690619, Q := 2573416984320, lo := 501913, hi := 1003823, k := 18711990384815, N0 := 88205316896622201387239656054671656785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (2963, 1), (4931, 1), (2308032191, 1), (283204538304451, 1)], hprime := hprime_8980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778406702781, Q := 2573361423360, lo := 501932, hi := 1003862, k := 18710856738665, N0 := 88201508178181438090595225705262864535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (4831, 1), (47417, 1), (52009090441507254301481, 1)], hprime := hprime_8981, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778346714943, Q := 2573305862400, lo := 501952, hi := 1003901, k := 18709723092515, N0 := 88197699541972958927530668175280171485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3657379205555586105226235462379439, 1)], hprime := hprime_8982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778326718997, Q := 2573287342080, lo := 501958, hi := 1003914, k := 18709345210465, N0 := 88196430014843973458415787402936184735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (281, 1), (619, 1), (1546679, 1), (438535633784544725999, 1)], hprime := hprime_8983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778266731159, Q := 2573231781120, lo := 501978, hi := 1003953, k := 18708211564315, N0 := 88192621488278539806791060298854957285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (215127566411626982978109939624727, 1)], hprime := hprime_8984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2778026779807, Q := 2573009537280, lo := 502056, hi := 1004110, k := 18703676979715, N0 := 88177388204339646536090880076791039485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (11046939382771206014495106225869, 1)], hprime := hprime_8985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777906804131, Q := 2572898415360, lo := 502096, hi := 1004188, k := 18701409687415, N0 := 88169772055763904702220026882315675785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19991944787, 1), (182884714241738457056257, 1)], hprime := hprime_8986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777726840617, Q := 2572731732480, lo := 502154, hi := 1004306, k := 18698008748965, N0 := 88158348449642422953262793236298374235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1223, 1), (3467, 1), (1934858171, 1), (63657371893285057, 1)], hprime := hprime_8987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777566873049, Q := 2572583569920, lo := 502207, hi := 1004410, k := 18694985692565, N0 := 88148194754400585963459846853280189035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (17448433, 1), (3952700025298895579657141, 1)], hprime := hprime_8988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777366913589, Q := 2572398366720, lo := 502272, hi := 1004541, k := 18691206872065, N0 := 88135503457671131062004892068768449535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (130860259, 1), (416851189584854730318653, 1)], hprime := hprime_8989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777326921697, Q := 2572361326080, lo := 502285, hi := 1004567, k := 18690451107965, N0 := 88132965307968285593153731537767567235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (39161, 1), (457943, 1), (38961271, 1), (6562880261789, 1)], hprime := hprime_8990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777306925751, Q := 2572342805760, lo := 502292, hi := 1004580, k := 18690073225915, N0 := 88131696246822243547658130075504809285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1013, 1), (4129, 1), (63649, 1), (370067, 1), (5202103, 1), (1018688969, 1)], hprime := hprime_8991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2777006986561, Q := 2572065000960, lo := 502390, hi := 1004776, k := 18684404995165, N0 := 88112661426062067979622412400578096035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3653852847856606592561576296934609, 1)], hprime := hprime_8992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776946998723, Q := 2572009440000, lo := 502409, hi := 1004816, k := 18683271349015, N0 := 88108854708606885266754887323871050985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (208016673719, 1), (10835554164693455761, 1)], hprime := hprime_8993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776907006831, Q := 2571972399360, lo := 502422, hi := 1004842, k := 18682515584915, N0 := 88106316942654699087943133283525298285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (214917044413788584327409430994927, 1)], hprime := hprime_8994, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776847018993, Q := 2571916838400, lo := 502442, hi := 1004881, k := 18681381938765, N0 := 88102510362253323264375396239195085235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5641, 1), (11351, 1), (23831, 1), (2394244656923994460009, 1)], hprime := hprime_8995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776467096019, Q := 2571564952320, lo := 502566, hi := 1005130, k := 18674202179815, N0 := 88078403929327652372690108209554261785, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (31, 1), (53, 1), (13337, 1), (1216928599, 1), (45089077641749123, 1)], hprime := hprime_8996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776347120343, Q := 2571453830400, lo := 502606, hi := 1005209, k := 18671934887515, N0 := 88070792056830685484972641625236056485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (23741521, 1), (44008379, 1), (39274504864013789, 1)], hprime := hprime_8997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776307128451, Q := 2571416789760, lo := 502619, hi := 1005235, k := 18671179123415, N0 := 88068254839093726863360039714397631785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (1899875123423483, 1), (7976089625396153, 1)], hprime := hprime_8998, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854294058391, Q := 1717444834560, lo := 5026213, hi := 10052423, k := 1247037797915, N0 := 39286271158733130820999137587947981285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (3617, 1), (2327131, 1), (2888746289573228360951, 1)], hprime := hprime_8999, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776067177099, Q := 2571194545920, lo := 502698, hi := 1005392, k := 18666644538815, N0 := 88053032300173293713763241230677342785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (565978789, 1), (10787579321, 1), (598043662509911, 1)], hprime := hprime_9000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2776007189261, Q := 2571138984960, lo := 502717, hi := 1005431, k := 18665510892665, N0 := 88049226871023895760313723658312518535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (158748797647186751454198133325483, 1)], hprime := hprime_9001, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775867217639, Q := 2571009342720, lo := 502763, hi := 1005523, k := 18662865718315, N0 := 88040347856134183277297688065007203285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28418171, 1), (128469004961570831915007829, 1)], hprime := hprime_9002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775827225747, Q := 2570972302080, lo := 502776, hi := 1005549, k := 18662109954215, N0 := 88037811076969406701444407857774640985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7039, 1), (518645966206225789754846250301, 1)], hprime := hprime_9003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775807229801, Q := 2570953781760, lo := 502783, hi := 1005563, k := 18661732072165, N0 := 88036542701092399102447746557396043035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17839, 1), (2962997207, 1), (69067536377499042433, 1)], hprime := hprime_9004, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775467298719, Q := 2570638936320, lo := 502894, hi := 1005786, k := 18655308077315, N0 := 88014981709132100190362342381203564285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (1082259281, 1), (1523113217, 1), (1538668409153, 1)], hprime := hprime_9005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775447302773, Q := 2570620416000, lo := 502901, hi := 1005799, k := 18654930195265, N0 := 88013713497719660858525426719677164735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (7541, 1), (28753, 1), (317596058675360640428381, 1)], hprime := hprime_9006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775407310881, Q := 2570583375360, lo := 502914, hi := 1005825, k := 18654174431165, N0 := 88011177102305543572711553003099732035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16673, 1), (107638121, 1), (2033624218283391280873, 1)], hprime := hprime_9007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775227347367, Q := 2570416692480, lo := 502973, hi := 1005943, k := 18650773492715, N0 := 87999763775219578521238421785344830485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (24889, 1), (1174267, 1), (2100409429, 1), (1917583495447, 1)], hprime := hprime_9008, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775207351421, Q := 2570398172160, lo := 502980, hi := 1005956, k := 18650395610665, N0 := 87998495673450184700841336549719896535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (2099, 1), (22531, 1), (406499, 1), (1012383469, 1), (1575591349, 1)], hprime := hprime_9009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2775107371691, Q := 2570305570560, lo := 503013, hi := 1006022, k := 18648506200415, N0 := 87992155301657022488155698403972058785, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (61, 1), (353948559897898548728412712351, 1)], hprime := hprime_9010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774927408177, Q := 2570138887680, lo := 503072, hi := 1006140, k := 18645105261965, N0 := 87980743208055319440380659477608645235, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (109, 1), (1949, 1), (50068883027457947618834303, 1)], hprime := hprime_9011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774907412231, Q := 2570120367360, lo := 503078, hi := 1006153, k := 18644727379915, N0 := 87979475243339732509283362274360543285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (43237897163, 1), (84378060154190206316293, 1)], hprime := hprime_9012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774747444663, Q := 2569972204800, lo := 503131, hi := 1006259, k := 18641704323515, N0 := 87969331854544173594824475926080124485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (444079705177, 1), (8214537209271182110207, 1)], hprime := hprime_9013, heq := rfl },
  { C := 3380195, D := 1824768, P := 194694755903, Q := 180326361600, lo := 503149, hi := 1006295, k := 1307978676515, N0 := 433104684481234300227778502841419485, pe := [(5, 1), (7, 1), (101, 1), (169531, 1), (5347444227299, 1), (135147518404259, 1)], hprime := hprime_9014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774567481149, Q := 2569805521920, lo := 503190, hi := 1006377, k := 18638303385065, N0 := 87957921241123584951487147749386496535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (15289, 1), (17939, 1), (149424005297599467908911, 1)], hprime := hprime_9015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774427509527, Q := 2569675879680, lo := 503236, hi := 1006469, k := 18635658210715, N0 := 87949046831241783948943990043942736485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (568349, 1), (1162472411, 1), (28900991934545911, 1)], hprime := hprime_9016, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774367521689, Q := 2569620318720, lo := 503256, hi := 1006508, k := 18634524564565, N0 := 87945243649774818980010996202557957035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (1277, 1), (7184547367241, 1), (235624094156051, 1)], hprime := hprime_9017, heq := rfl },
  { C := 3380195, D := 1824768, P := 2774267541959, Q := 2569527717120, lo := 503289, hi := 1006574, k := 18632635154315, N0 := 87938905196734953217522390510085767285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5295419279, 1), (688641888076494664530521, 1)], hprime := hprime_9018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2773727651417, Q := 2569027668480, lo := 503466, hi := 1006930, k := 18622432338965, N0 := 87904681497469316511917815103188704235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3645228343249816152266963097789289, 1)], hprime := hprime_9019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2773707655471, Q := 2569009148160, lo := 503473, hi := 1006943, k := 18622054456915, N0 := 87903414080968957138019670029447930285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5659, 1), (174236119, 1), (160735852472251062973, 1)], hprime := hprime_9020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2773647667633, Q := 2568953587200, lo := 503493, hi := 1006982, k := 18620920810765, N0 := 87899611886289401772045150021176341235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (569, 1), (1144695353, 1), (192974314635124395013, 1)], hprime := hprime_9021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2773547687903, Q := 2568860985600, lo := 503526, hi := 1007048, k := 18619031400515, N0 := 87893275077895218681154000717226135485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (561973, 1), (55782607, 1), (8943567134298923473, 1)], hprime := hprime_9022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2773167764929, Q := 2568509099520, lo := 503651, hi := 1007299, k := 18611851641565, N0 := 87869197289215187653124411454343200035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (257, 1), (6599611, 1), (6998393, 1), (42379549, 1), (426083143, 1)], hprime := hprime_9023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2773067785199, Q := 2568416497920, lo := 503684, hi := 1007365, k := 18609962231315, N0 := 87862861577251459676631566409407650285, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (29, 1), (53, 1), (157, 1), (311, 1), (7127756192113883343825193, 1)], hprime := hprime_9024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772747850063, Q := 2568120172800, lo := 503789, hi := 1007576, k := 18603916118515, N0 := 87842588833970167312012088228234409485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (109, 1), (65935951, 1), (563779650611702587879, 1)], hprime := hprime_9025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772527894657, Q := 2567916449280, lo := 503862, hi := 1007721, k := 18599759415965, N0 := 87828652679796967015404098499208443235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (42331, 1), (559711489, 1), (5311424549, 1), (28941110279, 1)], hprime := hprime_9026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772447910873, Q := 2567842368000, lo := 503888, hi := 1007774, k := 18598247887765, N0 := 87823585261477962504328041935225392235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (955271, 1), (492926146469, 1), (7734200872488611, 1)], hprime := hprime_9027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772407918981, Q := 2567805327360, lo := 503902, hi := 1007800, k := 18597492123665, N0 := 87821051607139983004509928866184599535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1091, 1), (20357, 1), (3260838389, 1), (7183655953919609, 1)], hprime := hprime_9028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772227955467, Q := 2567638644480, lo := 503961, hi := 1007919, k := 18594091185215, N0 := 87809650614896637990017720562344577985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (110945130286933, 1), (1058729573864758993, 1)], hprime := hprime_9029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772167967629, Q := 2567583083520, lo := 503981, hi := 1007959, k := 18592957539065, N0 := 87805850448613424585680063433250102535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (367, 1), (4119484241, 1), (83048019386863514143, 1)], hprime := hprime_9030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772047991953, Q := 2567471961600, lo := 504021, hi := 1008038, k := 18590690246765, N0 := 87798250362743850177744367633339449235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (59685489517607808334887385671349, 1)], hprime := hprime_9031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2772027996007, Q := 2567453441280, lo := 504027, hi := 1008051, k := 18590312364715, N0 := 87796983713744809383925035540908934485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (601, 1), (6610587593, 1), (2417901381850174837, 1)], hprime := hprime_9032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771908020331, Q := 2567342319360, lo := 504067, hi := 1008131, k := 18588045072415, N0 := 87789384011625894266028746231653410785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (347, 1), (7999241, 1), (45224990202056991519373, 1)], hprime := hprime_9033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771748052763, Q := 2567194156800, lo := 504120, hi := 1008237, k := 18585022016015, N0 := 87779251587134886495552902473519551985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1373, 1), (1889029, 1), (24488393, 1), (57310626842895619, 1)], hprime := hprime_9034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771668068979, Q := 2567120075520, lo := 504146, hi := 1008289, k := 18583510487815, N0 := 87774185594175473633194641446255553785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5009, 1), (1642279, 1), (1557806737, 1), (284032471884037, 1)], hprime := hprime_9035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771608081141, Q := 2567064514560, lo := 504166, hi := 1008329, k := 18582376841665, N0 := 87770386195393578808935797298471337535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (229, 1), (279847069, 1), (1832073125768721947339, 1)], hprime := hprime_9036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771568089249, Q := 2567027473920, lo := 504179, hi := 1008356, k := 18581621077565, N0 := 87767853308556917889196497210740804035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (6264293212675844901898747304189, 1)], hprime := hprime_9037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771268150059, Q := 2566749669120, lo := 504279, hi := 1008554, k := 18575952846815, N0 := 87748857822239319550199944827964874785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (349, 1), (5779, 1), (168499, 1), (94754602322634537167, 1)], hprime := hprime_9038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771208162221, Q := 2566694108160, lo := 504298, hi := 1008594, k := 18574819200665, N0 := 87745058971672652283140252809687986535, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (2029, 1), (11263737016481, 1), (231074292979969, 1)], hprime := hprime_9039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771128178437, Q := 2566620026880, lo := 504325, hi := 1008647, k := 18573307672465, N0 := 87739993965500649023740465615537178735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (227, 1), (11359454151222553345581541837, 1)], hprime := hprime_9040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771068190599, Q := 2566564465920, lo := 504345, hi := 1008687, k := 18572174026315, N0 := 87736195306809311401700476842587855285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (602401778861, 1), (10614340587524859851, 1)], hprime := hprime_9041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2771008202761, Q := 2566508904960, lo := 504365, hi := 1008726, k := 18571040380165, N0 := 87732396730350257913240360889064631035, pe := [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (89, 1), (18413, 1), (1523536009, 1), (1025442626405233, 1)], hprime := hprime_9042, heq := rfl },
  { C := 3380195, D := 1824768, P := 1854034111093, Q := 1717204070400, lo := 5045384, hi := 10090764, k := 1242125331265, N0 := 39275257078523554759095197220908012735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (953, 1), (1663, 1), (653220577, 1), (82800538722396577, 1)], hprime := hprime_9043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2770428320327, Q := 2565971815680, lo := 504557, hi := 1009111, k := 18560081800715, N0 := 87695681397443833967132683139863466485, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (170840611, 1), (56462288201938718216837, 1)], hprime := hprime_9044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2770408324381, Q := 2565953295360, lo := 504563, hi := 1009124, k := 18559703918665, N0 := 87694415488535350375532206422267844535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (419, 2), (1090192084844755259938726151, 1)], hprime := hprime_9045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2770308344651, Q := 2565860693760, lo := 504597, hi := 1009190, k := 18557814508415, N0 := 87688086081046739306829610866666566785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (674789915021249, 1), (769815589148884013, 1)], hprime := hprime_9046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2770168373029, Q := 2565731051520, lo := 504643, hi := 1009283, k := 18555169334065, N0 := 87679225294313343100685383579479907535, pe := [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (56977321, 1), (24180652840846968788611, 1)], hprime := hprime_9047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2770068393299, Q := 2565638449920, lo := 504676, hi := 1009349, k := 18553279923815, N0 := 87672896435039959589181940153385957785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12611, 1), (89819, 1), (101572873, 1), (31599674590435387, 1)], hprime := hprime_9048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2769948417623, Q := 2565527328000, lo := 504716, hi := 1009429, k := 18551012631515, N0 := 87665302105430274531837341713302248485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (94344028321, 1), (38532399256809702032359, 1)], hprime := hprime_9049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2769648478433, Q := 2565249523200, lo := 504816, hi := 1009628, k := 18545344400765, N0 := 87646317720471034226123619953049711235, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (53, 1), (44131, 1), (10755831571892802327808867, 1)], hprime := hprime_9050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2769508506811, Q := 2565119880960, lo := 504862, hi := 1009721, k := 18542699226415, N0 := 87637459044366264115196128364466264785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (5303, 1), (7046972718811, 1), (2261568976489861, 1)], hprime := hprime_9051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2769468514919, Q := 2565082840320, lo := 504875, hi := 1009748, k := 18541943462315, N0 := 87634928076282899645653860730011379285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (38723, 1), (59152488113, 1), (2730686371281161, 1)], hprime := hprime_9052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2769208567621, Q := 2564842076160, lo := 504962, hi := 1009921, k := 18537030995665, N0 := 87618477674590775374077743316504031535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15541, 1), (30587549977, 1), (7643368261256016137, 1)], hprime := hprime_9053, heq := rfl },
  { C := 3380195, D := 1824768, P := 2769048600053, Q := 2564693913600, lo := 505015, hi := 1010027, k := 18534007939265, N0 := 87608355117973863633186637889502076735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2207, 1), (61467673, 1), (546528827846714368451, 1)], hprime := hprime_9054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768968616269, Q := 2564619832320, lo := 505042, hi := 1010080, k := 18532496411065, N0 := 87603294058951498785620746027804030535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12799, 1), (361271, 1), (1151537, 1), (682254067341150533, 1)], hprime := hprime_9055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768928624377, Q := 2564582791680, lo := 505055, hi := 1010107, k := 18531740646965, N0 := 87600763584261839117557715309905740235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (43594021, 1), (9813988313, 1), (8490791177652893, 1)], hprime := hprime_9056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768728664917, Q := 2564397588480, lo := 505121, hi := 1010240, k := 18527961826465, N0 := 87588111759028768334441713849921616735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (402813832361321, 1), (9461513675398853, 1)], hprime := hprime_9057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768628685187, Q := 2564304986880, lo := 505155, hi := 1010306, k := 18526072416215, N0 := 87581786189046750166133183200871634985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1699, 1), (1666081, 1), (183290097112451628818983, 1)], hprime := hprime_9058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768608689241, Q := 2564286466560, lo := 505161, hi := 1010320, k := 18525694534165, N0 := 87580521102461107910331434677537005035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (863, 1), (4712287, 1), (643102751, 1), (998321059129, 1)], hprime := hprime_9059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768508709511, Q := 2564193864960, lo := 505195, hi := 1010386, k := 18523805123915, N0 := 87574195806586703520622480093240687285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (910661, 1), (20301913, 1), (333487758450916367, 1)], hprime := hprime_9060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768448721673, Q := 2564138304000, lo := 505215, hi := 1010426, k := 18522671477765, N0 := 87570400738705106398236937768564362235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3631366400112175260138376021918489, 1)], hprime := hprime_9061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768268758159, Q := 2563971621120, lo := 505275, hi := 1010546, k := 18519270539315, N0 := 87559016028454019832559547711091982285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3630894299334605840039790491855359, 1)], hprime := hprime_9062, heq := rfl },
  { C := 3380195, D := 1824768, P := 59920641173, Q := 55498521600, lo := 505304, hi := 1010605, k := 400836208865, N0 := 41023931009154987191567322954127135, pe := [(5, 1), (23, 1), (457, 1), (1489, 1), (524238044510534995402716013, 1)], hprime := hprime_9063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2768128786537, Q := 2563841978880, lo := 505321, hi := 1010639, k := 18516625364965, N0 := 87550161765481831557085230765042526235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (701, 1), (16411471, 1), (16609270496384525630161, 1)], hprime := hprime_9064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767908831131, Q := 2563638255360, lo := 505394, hi := 1010786, k := 18512468662415, N0 := 87536248828223518307861333720651900785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6121, 1), (1194443, 1), (496492687637438600600153, 1)], hprime := hprime_9065, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767828847347, Q := 2563564174080, lo := 505421, hi := 1010839, k := 18510957134215, N0 := 87531189852419018177652219951081700985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (167, 1), (31778743496273, 1), (52611298502491433, 1)], hprime := hprime_9066, heq := rfl },
  { C := 3380195, D := 1824768, P := 1853914135417, Q := 1717092948480, lo := 5054283, hi := 10108563, k := 1239858038965, N0 := 39270174177692831986786419266844604235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1667, 1), (5227, 1), (265717, 1), (14353970217491938837, 1)], hprime := hprime_9067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767768859509, Q := 2563508613120, lo := 505441, hi := 1010879, k := 18509823488065, N0 := 87527395716503307902505236246567833535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (41178079, 1), (1247363535823, 1), (1723509799597, 1)], hprime := hprime_9068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767708871671, Q := 2563453052160, lo := 505461, hi := 1010919, k := 18508689841915, N0 := 87523601662819881760938125361480065285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75869, 1), (47838059518706059188870005011, 1)], hprime := hprime_9069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767668879779, Q := 2563416011520, lo := 505474, hi := 1010946, k := 18507934077815, N0 := 87521072339382199962993314115547163785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (243437, 1), (2378801, 1), (3962843, 1), (5709446769737, 1)], hprime := hprime_9070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767648883833, Q := 2563397491200, lo := 505481, hi := 1010959, k := 18507556195765, N0 := 87519807691368739752950887295818396235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (8378641, 1), (223392041387450617903811, 1)], hprime := hprime_9071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767608891941, Q := 2563360450560, lo := 505494, hi := 1010986, k := 18506800431665, N0 := 87517278422752580710725991262836227535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5882827, 1), (616908082750115365624347967, 1)], hprime := hprime_9072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767248964913, Q := 2563027084800, lo := 505615, hi := 1011226, k := 18499998554765, N0 := 87494516649852832002299383354518693235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3929, 1), (234529447, 1), (23577496581075319609, 1)], hprime := hprime_9073, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767228968967, Q := 2563008564480, lo := 505621, hi := 1011239, k := 18499620672715, N0 := 87493252193714701437276659780117490485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1204323746310283, 1), (430373977570110419, 1)], hprime := hprime_9074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767108993291, Q := 2562897442560, lo := 505661, hi := 1011320, k := 18497353380415, N0 := 87485665648761247692160021579037838785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24473, 1), (148238982073456160939424586483, 1)], hprime := hprime_9075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2767069001399, Q := 2562860401920, lo := 505675, hi := 1011346, k := 18496597616315, N0 := 87483136873538793451414362462612265285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3433, 1), (766891211, 1), (1377937491836634719693, 1)], hprime := hprime_9076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2766829050047, Q := 2562638158080, lo := 505755, hi := 1011507, k := 18492063031715, N0 := 87467964989705386587019220745369083485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (260761, 1), (1308490228651, 1), (10630376209520149, 1)], hprime := hprime_9077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2766649086533, Q := 2562471475200, lo := 505815, hi := 1011627, k := 18488662093265, N0 := 87456586940269314841311529061410738735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (446489359, 1), (22185910847, 1), (176270804009, 1)], hprime := hprime_9078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2766509114911, Q := 2562341832960, lo := 505862, hi := 1011720, k := 18486016918915, N0 := 87447737857931026981369199739205532285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35677, 1), (101641949153326554178143055067, 1)], hprime := hprime_9079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2766169183829, Q := 2562026987520, lo := 505975, hi := 1011948, k := 18479592924065, N0 := 87426249093326958730272088625603517535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3625388724583328166297826606908709, 1)], hprime := hprime_9080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2766149187883, Q := 2562008467200, lo := 505982, hi := 1011961, k := 18479215042015, N0 := 87424985130582532966728601967758909985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (14057, 1), (3107259780205738742951417969, 1)], hprime := hprime_9081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765809256801, Q := 2561693621760, lo := 506096, hi := 1012189, k := 18472791047165, N0 := 87403499161876125257347166714644268035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (323789, 1), (1368553999, 1), (8179326131163591419, 1)], hprime := hprime_9082, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765729273017, Q := 2561619540480, lo := 506123, hi := 1012242, k := 18471279518965, N0 := 87398444023578218027532117851625364235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (417068189, 1), (76900811881906657274477, 1)], hprime := hprime_9083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765669285179, Q := 2561563979520, lo := 506143, hi := 1012282, k := 18470145872815, N0 := 87394652765792452427680682827024968785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (109, 1), (7583, 1), (1377127, 1), (35773879614775504199, 1)], hprime := hprime_9084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765429333827, Q := 2561341735680, lo := 506223, hi := 1012443, k := 18465611288215, N0 := 87379488556972231364073670922884378985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (11959, 1), (289759, 1), (45463471663716926981053, 1)], hprime := hprime_9085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765369345989, Q := 2561286174720, lo := 506243, hi := 1012483, k := 18464477642065, N0 := 87375697710347886432121599995414479535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (582821, 1), (10833139, 1), (573870477294396564811, 1)], hprime := hprime_9086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765329354097, Q := 2561249134080, lo := 506257, hi := 1012510, k := 18463721877965, N0 := 87373170524949592107253482054560157235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (30109, 1), (49103, 1), (3298356977062533707149, 1)], hprime := hprime_9087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765309358151, Q := 2561230613760, lo := 506263, hi := 1012524, k := 18463343995915, N0 := 87371906945955825633749401887370679285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (67, 1), (839, 1), (50711006945188764513643133, 1)], hprime := hprime_9088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765249370313, Q := 2561175052800, lo := 506283, hi := 1012564, k := 18462210349765, N0 := 87368116263796048968957076598752978235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (41543, 1), (92699, 1), (233239543, 1), (11969078581547, 1)], hprime := hprime_9089, heq := rfl },
  { C := 3380195, D := 1824768, P := 2765009418961, Q := 2560952808960, lo := 506364, hi := 1012725, k := 18457675765165, N0 := 87352954357479783645586503638543166035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (983, 1), (216764367241308842870880324119, 1)], hprime := hprime_9090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764969427069, Q := 2560915768320, lo := 506377, hi := 1012751, k := 18456920001065, N0 := 87350427501010625855037876975393240535, pe := [(5, 1), (7, 1), (13, 3), (23, 1), (53, 1), (347, 1), (2685553157218342964267953081, 1)], hprime := hprime_9091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764709479771, Q := 2560675004160, lo := 506464, hi := 1012926, k := 18452007534415, N0 := 87334003824810844996920425875368132785, pe := [(5, 1), (7, 2), (13, 2), (19, 1), (53, 1), (62362837673, 1), (33587311554920726227, 1)], hprime := hprime_9092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764609500041, Q := 2560582402560, lo := 506498, hi := 1012993, k := 18450118124165, N0 := 87327687437433888411697693395565895035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2111, 1), (2808702587, 1), (610760167780612519237, 1)], hprime := hprime_9093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764469528419, Q := 2560452760320, lo := 506545, hi := 1013087, k := 18447472949815, N0 := 87318844878856808482425274414497891785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23173, 1), (20735383, 1), (7535748442241768485601, 1)], hprime := hprime_9094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764429536527, Q := 2560415719680, lo := 506558, hi := 1013114, k := 18446717185715, N0 := 87316318515781355493355884667904561485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1777, 1), (2029, 1), (299107, 1), (479638524587096384767, 1)], hprime := hprime_9095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764309560851, Q := 2560304597760, lo := 506599, hi := 1013194, k := 18444449893415, N0 := 87308739645841087549027376279927501785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (13523, 1), (13553, 1), (37897, 1), (119183, 1), (153889, 1), (29822383, 1)], hprime := hprime_9096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764109601391, Q := 2560119394560, lo := 506666, hi := 1013329, k := 18440671072915, N0 := 87296108926894277718078731805975506285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49811, 1), (21341602547, 1), (3405299633696165927, 1)], hprime := hprime_9097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2764049613553, Q := 2560063833600, lo := 506686, hi := 1013369, k := 18439537426765, N0 := 87292319889380183724883862905879789235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 2), (53, 1), (187139272755423464509926243823, 1)], hprime := hprime_9098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763929637877, Q := 2559952711680, lo := 506726, hi := 1013450, k := 18437270134465, N0 := 87284742061048848139233743563966652735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (239635969897, 1), (1161865101321527900849, 1)], hprime := hprime_9099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763869650039, Q := 2559897150720, lo := 506746, hi := 1013490, k := 18436136488315, N0 := 87280953270231606546778493122149233285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (521, 1), (7575741647598696299996284787, 1)], hprime := hprime_9100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763829658147, Q := 2559860110080, lo := 506760, hi := 1013517, k := 18435380724215, N0 := 87278427455371381114908255505063230985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (6047, 1), (33749, 1), (36415796014135696457599, 1)], hprime := hprime_9101, heq := rfl },
  { C := 3380195, D := 1824768, P := 135898933631, Q := 125869645440, lo := 506817, hi := 1013630, k := 906375677795, N0 := 211016524001955415757515620981455005, pe := [(5, 1), (7, 1), (23, 1), (16550437, 1), (15838393146521729118315493, 1)], hprime := hprime_9102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763449735173, Q := 2559508224000, lo := 506888, hi := 1013772, k := 18428200965265, N0 := 87254434037014871139828178973358074735, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (6131, 1), (668312096059, 1), (4069395195201373, 1)], hprime := hprime_9103, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763329759497, Q := 2559397102080, lo := 506928, hi := 1013853, k := 18425933672965, N0 := 87246857853329218225775516019966922235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10987, 1), (329293686606268638578880750347, 1)], hprime := hprime_9104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763169791929, Q := 2559248939520, lo := 506982, hi := 1013961, k := 18422910616565, N0 := 87236756786749226727091174069652225035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (9151, 1), (129047492897, 1), (62516986866834503, 1)], hprime := hprime_9105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763149795983, Q := 2559230419200, lo := 506989, hi := 1013974, k := 18422532734515, N0 := 87235494194542869856545567735575937485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (383, 1), (726547199623805592916295030341, 1)], hprime := hprime_9106, heq := rfl },
  { C := 3380195, D := 1824768, P := 2763029820307, Q := 2559119297280, lo := 507029, hi := 1014055, k := 18420265442215, N0 := 87227918833180058278291632976445776985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (29600879516353, 1), (17456838306352271909, 1)], hprime := hprime_9107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762909844631, Q := 2559008175360, lo := 507069, hi := 1014136, k := 18417998149915, N0 := 87220343800746383234357189495020013285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (238079, 1), (302551, 1), (3231803, 1), (254704214285537, 1)], hprime := hprime_9108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762869852739, Q := 2558971134720, lo := 507083, hi := 1014163, k := 18417242385815, N0 := 87217818863030521894005595285145735785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (681348221, 1), (5308218962651112931640879, 1)], hprime := hprime_9109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762809864901, Q := 2558915573760, lo := 507103, hi := 1014203, k := 18416108739665, N0 := 87214031524983633328128097986522735535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (190346762825024025946131143504311, 1)], hprime := hprime_9110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762669893279, Q := 2558785931520, lo := 507150, hi := 1014297, k := 18413463565315, N0 := 87205194722666442749446776365281676285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (188389, 1), (102091531, 1), (8174891483425064287, 1)], hprime := hprime_9111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762629901387, Q := 2558748890880, lo := 507164, hi := 1014324, k := 18412707801215, N0 := 87202670004236672431974843007210329985, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (29, 1), (43, 1), (53, 1), (67, 1), (74929177943, 1), (2613713725375637, 1)], hprime := hprime_9112, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762369954089, Q := 2558508126720, lo := 507251, hi := 1014499, k := 18407795334565, N0 := 87186260225292910148855898390195987035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (24611, 1), (11300253089969805307198571263, 1)], hprime := hprime_9113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762209986521, Q := 2558359964160, lo := 507305, hi := 1014607, k := 18404772278165, N0 := 87176162667290375016246130068728189035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (5070151681868604417777609570593, 1)], hprime := hprime_9114, heq := rfl },
  { C := 3380195, D := 1824768, P := 2762010027061, Q := 2558174760960, lo := 507373, hi := 1014742, k := 18400993457665, N0 := 87163541542110047436282647861154433535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2273, 1), (773595317507, 1), (2055579762922219319, 1)], hprime := hprime_9115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761950039223, Q := 2558119200000, lo := 507393, hi := 1014783, k := 18399859811515, N0 := 87159755382725898118383327640972188485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (379, 1), (2421347, 1), (2603116268749475856031, 1)], hprime := hprime_9116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761910047331, Q := 2558082159360, lo := 507406, hi := 1014810, k := 18399104047415, N0 := 87157231322154400869550376838309635785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (516319014970850394653892816198037, 1)], hprime := hprime_9117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761830063547, Q := 2558008078080, lo := 507433, hi := 1014864, k := 18397592519215, N0 := 87152183310654451883324305658885995985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (347, 1), (69899691971969210853991511213, 1)], hprime := hprime_9118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761730083817, Q := 2557915476480, lo := 507467, hi := 1014931, k := 18395703108965, N0 := 87145873501860225984491398733171694235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (947, 1), (22155451, 1), (366581587, 1), (16201690893919, 1)], hprime := hprime_9119, heq := rfl },
  { C := 3380195, D := 1824768, P := 1853634192173, Q := 1716833664000, lo := 5075175, hi := 10150347, k := 1234567690265, N0 := 39258315354923343151530625676213749735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (67, 1), (1701577, 1), (70343171618315630839157, 1)], hprime := hprime_9120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761530124357, Q := 2557730273280, lo := 507535, hi := 1015066, k := 18391924288465, N0 := 87133254569540808633324525043627250735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (136383967, 1), (331949620423, 1), (79810710067229, 1)], hprime := hprime_9121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761350160843, Q := 2557563590400, lo := 507595, hi := 1015188, k := 18388523350015, N0 := 87121898311660032286283130507585193985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (516109702388318072843121533767277, 1)], hprime := hprime_9122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761310168951, Q := 2557526549760, lo := 507609, hi := 1015215, k := 18387767585915, N0 := 87119374799303762594649331834429969285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (7963, 1), (4475041124153, 1), (930094849616609, 1)], hprime := hprime_9123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761250181113, Q := 2557470988800, lo := 507629, hi := 1015255, k := 18386633939765, N0 := 87115589599296261501848527840885548235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (23603, 1), (8288083, 1), (140966533565784809131, 1)], hprime := hprime_9124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2761170197329, Q := 2557396907520, lo := 507656, hi := 1015309, k := 18385122411565, N0 := 87110542793869813141460591346378030035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (981235242749, 1), (44353941873988327127, 1)], hprime := hprime_9125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2760950241923, Q := 2557193184000, lo := 507731, hi := 1015458, k := 18380965709015, N0 := 87096664832743018041542600164554930985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11710564855921, 1), (308415655445211007459, 1)], hprime := hprime_9126, heq := rfl },
  { C := 3380195, D := 1824768, P := 194620695799, Q := 180257763840, lo := 507772, hi := 1015541, k := 1295577277435, N0 := 432775241199723986731091389465205765, pe := [(5, 1), (7, 1), (23, 1), (149, 1), (193, 1), (18694891514384679624581447389, 1)], hprime := hprime_9127, heq := rfl },
  { C := 3380195, D := 1824768, P := 2760810270301, Q := 2557063541760, lo := 507778, hi := 1015553, k := 18378320534665, N0 := 87087833978561046458472079148468380535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3567517, 1), (303918140857, 1), (256214789724797, 1)], hprime := hprime_9128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2760570318949, Q := 2556841297920, lo := 507859, hi := 1015715, k := 18373785950065, N0 := 87072696413000884674743860738383931535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (167, 1), (281, 1), (79393, 1), (5665549, 1), (5898610581911539, 1)], hprime := hprime_9129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2760350363543, Q := 2556637574400, lo := 507933, hi := 1015864, k := 18369629247515, N0 := 87058821467057841139421206268851136485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1613, 1), (12899928073, 1), (5596830667122407381, 1)], hprime := hprime_9130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2760270379759, Q := 2556563493120, lo := 507961, hi := 1015918, k := 18368117719315, N0 := 87053776306277075450630726162865602285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55411, 1), (82609523, 1), (788631729740193410503, 1)], hprime := hprime_9131, heq := rfl },
  { C := 3380195, D := 1824768, P := 2760230387867, Q := 2556526452480, lo := 507974, hi := 1015945, k := 18367361955215, N0 := 87051253780708215361955401322823567985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1847983, 1), (29287553, 1), (439985723, 1), (3093656143, 1)], hprime := hprime_9132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759930448677, Q := 2556248647680, lo := 508076, hi := 1016148, k := 18361693724465, N0 := 87032336003899123255938663297711382735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17807, 1), (31601, 1), (105977, 1), (176930029, 1), (342049231919, 1)], hprime := hprime_9133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759910452731, Q := 2556230127360, lo := 508082, hi := 1016162, k := 18361315842415, N0 := 87031074891873880789830767713304880785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (241, 1), (38299515597148174337528171789, 1)], hprime := hprime_9134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759870460839, Q := 2556193086720, lo := 508096, hi := 1016189, k := 18360560078315, N0 := 87028552695234157235474934150967243285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2521, 1), (14827, 1), (16097, 1), (5997957962440151079341, 1)], hprime := hprime_9135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759850464893, Q := 2556174566400, lo := 508103, hi := 1016203, k := 18360182196265, N0 := 87027291610619676147226996173036107735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 3), (2551, 1), (18950753, 1), (328883258692502623, 1)], hprime := hprime_9136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759810473001, Q := 2556137525760, lo := 508116, hi := 1016230, k := 18359426432165, N0 := 87024769468801475348591077823649203035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (41981, 1), (174049, 1), (6240154787, 1), (11306752895929, 1)], hprime := hprime_9137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759630509487, Q := 2555970842880, lo := 508177, hi := 1016352, k := 18356025493715, N0 := 87013420282897134489418745758251677485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6829, 1), (16131959, 1), (27580653173, 1), (1187545352713, 1)], hprime := hprime_9138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759550525703, Q := 2555896761600, lo := 508204, hi := 1016406, k := 18354513965515, N0 := 87008376437832914937906230763083730485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (491, 1), (36473, 1), (3801412078009173000146041, 1)], hprime := hprime_9139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759510533811, Q := 2555859720960, lo := 508218, hi := 1016433, k := 18353758201415, N0 := 87005854570122327917869888478450489785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (733, 1), (778907, 1), (5856662321789894671291, 1)], hprime := hprime_9140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759430550027, Q := 2555785639680, lo := 508245, hi := 1016487, k := 18352246673215, N0 := 87000810944344199389237034335085473985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10753, 1), (13483387003, 1), (24883266379160595521, 1)], hprime := hprime_9141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759310574351, Q := 2555674517760, lo := 508286, hi := 1016569, k := 18349979380915, N0 := 86993245779784620374887329184791614285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3607432957901083158817637536172159, 1)], hprime := hprime_9142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759250586513, Q := 2555618956800, lo := 508306, hi := 1016609, k := 18348845734765, N0 := 86989463320853257068082285838783833235, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (61, 1), (1361, 1), (1519159, 1), (44900250276996967423, 1)], hprime := hprime_9143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759130610837, Q := 2555507834880, lo := 508347, hi := 1016691, k := 18346578442465, N0 := 86981898649687382855211817605046568735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1032793, 1), (32040688024902631185037697, 1)], hprime := hprime_9144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2759070622999, Q := 2555452273920, lo := 508367, hi := 1016732, k := 18345444796315, N0 := 86978116437452871949146392717317085285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2237, 1), (7488079, 1), (517157699, 1), (2113474975411, 1)], hprime := hprime_9145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758850667593, Q := 2555248550400, lo := 508442, hi := 1016881, k := 18341288093765, N0 := 86964249029469207325312080028510050235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (24202889407013431815200954049461, 1)], hprime := hprime_9146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758830671647, Q := 2555230030080, lo := 508449, hi := 1016895, k := 18340910211715, N0 := 86962988410837669660683421360660143485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5564693, 1), (643778591767, 1), (4958763675023, 1)], hprime := hprime_9147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758730691917, Q := 2555137428480, lo := 508483, hi := 1016962, k := 18339020801465, N0 := 86956685454733788226839916053787441735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (5442589299797131, 1), (50964385868540563, 1)], hprime := hprime_9148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758670704079, Q := 2555081867520, lo := 508503, hi := 1017003, k := 18337887155315, N0 := 86952903790714504877973643295565286285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3605760057670101798796336027184959, 1)], hprime := hprime_9149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758650708133, Q := 2555063347200, lo := 508510, hi := 1017017, k := 18337509273265, N0 := 86951643254315251346924857447141478735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1367, 1), (45066587, 1), (58528493263594431696041, 1)], hprime := hprime_9150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758610716241, Q := 2555026306560, lo := 508523, hi := 1017044, k := 18336753509165, N0 := 86949122208927505662687243356769230035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (149, 1), (3449, 1), (9373983150817, 1), (11171191627831, 1)], hprime := hprime_9151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758550728403, Q := 2554970745600, lo := 508544, hi := 1017085, k := 18335619863015, N0 := 86945340709372790580980716237399272985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (89, 1), (9871, 1), (34487437581953805758441299, 1)], hprime := hprime_9152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758410756781, Q := 2554841103360, lo := 508591, hi := 1017180, k := 18332974688665, N0 := 86936517530204004798698325034415314535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (515011507539492342043768401613787, 1)], hprime := hprime_9153, heq := rfl },
  { C := 3380195, D := 1824768, P := 2758250789213, Q := 2554692940800, lo := 508646, hi := 1017289, k := 18329951632265, N0 := 86926434445083477176146172931940975735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (17471, 1), (374451209086390699215750709, 1)], hprime := hprime_9154, heq := rfl },
  { C := 3380195, D := 1824768, P := 135882413977, Q := 125854344000, lo := 508722, hi := 1017441, k := 902871398485, N0 := 210965223908135309101456503326361515, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (5575927683576987157432443592609, 1)], hprime := hprime_9155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2757810878401, Q := 2554285493760, lo := 508795, hi := 1017588, k := 18321638227165, N0 := 86898708976185777778723091362426848035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (2705243, 1), (7976333517114220697126789, 1)], hprime := hprime_9156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2757710898671, Q := 2554192892160, lo := 508829, hi := 1017656, k := 18319748816915, N0 := 86892408349996613462975982605960290285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (4555311548408954536114534553849, 1)], hprime := hprime_9157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2757570927049, Q := 2554063249920, lo := 508877, hi := 1017751, k := 18317103642565, N0 := 86883587857082442710969436837562239035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (631, 1), (815686136946173394501973313177, 1)], hprime := hprime_9158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2757270987859, Q := 2553785445120, lo := 508979, hi := 1017956, k := 18311435411815, N0 := 86864688308429666881824507118568709785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (65423, 1), (821770868625181058227569199, 1)], hprime := hprime_9159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2757171008129, Q := 2553692843520, lo := 509013, hi := 1018024, k := 18309546001565, N0 := 86858388915724764569775490653493640035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3034127, 1), (91316108593697011919944859, 1)], hprime := hprime_9160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2757111020291, Q := 2553637282560, lo := 509034, hi := 1018065, k := 18308412355415, N0 := 86854609389744868693985911200350063785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (159311, 1), (126524037193, 1), (229376722368127, 1)], hprime := hprime_9161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756851072993, Q := 2553396518400, lo := 509122, hi := 1018242, k := 18303499888765, N0 := 86838232394071714331376263927873935235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3967, 1), (15269, 1), (3497051205720467670782579, 1)], hprime := hprime_9162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756731097317, Q := 2553285396480, lo := 509163, hi := 1018324, k := 18301232596465, N0 := 86830674301488570804895621248224606735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (53, 1), (33421112731609, 1), (26130737504033927, 1)], hprime := hprime_9163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756631117587, Q := 2553192794880, lo := 509197, hi := 1018392, k := 18299343186215, N0 := 86824376142267930496544697074541024985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (641, 1), (65809, 1), (33171972597064872594847, 1)], hprime := hprime_9164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756551133803, Q := 2553118713600, lo := 509225, hi := 1018446, k := 18297831658015, N0 := 86819337779355986517023703374446357985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (237893891, 1), (308507384609, 1), (49054668920681, 1)], hprime := hprime_9165, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756431158127, Q := 2553007591680, lo := 509266, hi := 1018528, k := 18295564365715, N0 := 86811780509095684326341788889058021485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3704041179117667, 1), (971886593087007317, 1)], hprime := hprime_9166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756211202721, Q := 2552803868160, lo := 509341, hi := 1018678, k := 18291407663165, N0 := 86797926367920526586726957734328324035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (2287, 1), (322279189, 1), (10876203274776303587, 1)], hprime := hprime_9167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756131218937, Q := 2552729786880, lo := 509368, hi := 1018733, k := 18289896134965, N0 := 86792888772509901187284777015543916235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (15147919, 1), (18276816466373018004181187, 1)], hprime := hprime_9168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2756011243261, Q := 2552618664960, lo := 509409, hi := 1018815, k := 18287628842665, N0 := 86785332653501576866721082002120968535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (1787, 1), (74159, 1), (2272321, 1), (2942848990218733, 1)], hprime := hprime_9169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755951255423, Q := 2552563104000, lo := 509429, hi := 1018856, k := 18286495196515, N0 := 86781554717345840906809043724548643485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (125956044559, 1), (71966542693361457893, 1)], hprime := hprime_9170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755851275693, Q := 2552470502400, lo := 509464, hi := 1018924, k := 18284605786265, N0 := 86775258339824690159355363971763877735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (10139, 1), (1263011212527789451146815071, 1)], hprime := hprime_9171, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794606159581, Q := 1662161679360, lo := 50950152, hi := 101900302, k := 119059878665, N0 := 36797797624677089773651036515499404535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2000969, 1), (18654266783, 1), (40880482824797467, 1)], hprime := hprime_9172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755671312179, Q := 2552303819520, lo := 509525, hi := 1019047, k := 18281204847815, N0 := 86763925435912607748997850152733993785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53596007, 1), (3219516343, 1), (719003259354271, 1)], hprime := hprime_9173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755431360827, Q := 2552081575680, lo := 509607, hi := 1019211, k := 18276670263215, N0 := 86748816048615142405306051199326203985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (73859, 1), (48704923626375531031797712121, 1)], hprime := hprime_9174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755371372989, Q := 2552026014720, lo := 509628, hi := 1019252, k := 18275536617065, N0 := 86745038907371486403332783509539504535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23629, 1), (152234132792577566482070454721, 1)], hprime := hprime_9175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755351377043, Q := 2552007494400, lo := 509635, hi := 1019266, k := 18275158735015, N0 := 86743779878564108654581666017260848985, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (2057264005297, 1), (4637882040888485131, 1)], hprime := hprime_9176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755251397313, Q := 2551914892800, lo := 509669, hi := 1019335, k := 18273269324765, N0 := 86737484871581026800125866588244403235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50033, 1), (8086883509, 1), (8889591964895594237, 1)], hprime := hprime_9177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755231401367, Q := 2551896372480, lo := 509676, hi := 1019348, k := 18272891442715, N0 := 86736225897595171807094664308916480485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3596774866166086328305812328796039, 1)], hprime := hprime_9178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2755171413529, Q := 2551840811520, lo := 509696, hi := 1019389, k := 18271757796565, N0 := 86732449030459129583720972683883445035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (252323, 1), (7192106261, 1), (1981898497447978103, 1)], hprime := hprime_9179, heq := rfl },
  { C := 3380195, D := 1824768, P := 1853334252983, Q := 1716555859200, lo := 5097759, hi := 10195515, k := 1228899459515, N0 := 39245611460664805008603487584287612485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (331, 1), (4556741532395692722515185811, 1)], hprime := hprime_9180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754931462177, Q := 2551618567680, lo := 509778, hi := 1019553, k := 18267223211965, N0 := 86717342384237802026024934378012295235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (850184009582459, 1), (4229662949133035971, 1)], hprime := hprime_9181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754871474339, Q := 2551563006720, lo := 509799, hi := 1019595, k := 18266089565815, N0 := 86713565928263180470550606850109755785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (439, 1), (911, 1), (3089, 1), (44207, 1), (2123959527589511467, 1)], hprime := hprime_9182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754751498663, Q := 2551451884800, lo := 509840, hi := 1019677, k := 18263822273515, N0 := 86706013263010789760341570252582974485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16447, 1), (218612635110505472520542887337, 1)], hprime := hprime_9183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754651518933, Q := 2551359283200, lo := 509874, hi := 1019745, k := 18261932863265, N0 := 86699719626565776798883651147334848735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1153, 1), (972533, 1), (78201109726007204730121, 1)], hprime := hprime_9184, heq := rfl },
  { C := 3380195, D := 1824768, P := 1853314257037, Q := 1716537338880, lo := 5099272, hi := 10198541, k := 1228521577465, N0 := 39244764607476266140034898662093513735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (263, 1), (887594639147, 1), (410086168792780897, 1)], hprime := hprime_9185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754471555419, Q := 2551192600320, lo := 509936, hi := 1019869, k := 18258531924815, N0 := 86688391656590742403318506493870916785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (1117, 1), (1133587670355215852014472593, 1)], hprime := hprime_9186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754351579743, Q := 2551081478400, lo := 509977, hi := 1019951, k := 18256264632515, N0 := 86680840087768806807507774155358791485, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (467, 1), (22440102941594389252897804019, 1)], hprime := hprime_9187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754331583797, Q := 2551062958080, lo := 509984, hi := 1019964, k := 18255886750465, N0 := 86679581524944372482375935973161364735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2753, 1), (4271067252679, 1), (305694002577990547, 1)], hprime := hprime_9188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754051640553, Q := 2550803673600, lo := 510080, hi := 1020156, k := 18250596401765, N0 := 86661962604778940155628717649035214235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (218599, 1), (366128387, 1), (3453952242852855881, 1)], hprime := hprime_9189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2754031644607, Q := 2550785153280, lo := 510087, hi := 1020170, k := 18250218519715, N0 := 86660704179008312719796667499214619485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (499, 1), (209987, 1), (797578681505368329673621, 1)], hprime := hprime_9190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753971656769, Q := 2550729592320, lo := 510107, hi := 1020211, k := 18249084873565, N0 := 86656928956517953168020432262703568035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (3540323, 1), (129261188339, 1), (12444448011887, 1)], hprime := hprime_9191, heq := rfl },
  { C := 3380195, D := 1824768, P := 194583665747, Q := 180223464960, lo := 510117, hi := 1020231, k := 1289376577895, N0 := 432610566562980174283534462096164505, pe := [(5, 1), (7, 1), (77081, 1), (86280395141, 1), (1858530158889339983, 1)], hprime := hprime_9192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753931664877, Q := 2550692551680, lo := 510121, hi := 1020239, k := 18248329109465, N0 := 86654412187208982429936204782488477735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (29, 1), (53, 1), (67, 1), (4241, 1), (1681891, 1), (191735057, 1), (8399183929, 1)], hprime := hprime_9193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753911668931, Q := 2550674031360, lo := 510128, hi := 1020252, k := 18247951227415, N0 := 86653153816259877749824069845618615785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1667, 1), (17203, 1), (8912107, 1), (54268667, 1), (259076351411, 1)], hprime := hprime_9194, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753671717579, Q := 2550451787520, lo := 510210, hi := 1020417, k := 18243416642815, N0 := 86638054077550417412837348371539798785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (11311, 1), (570249910117632066799971817, 1)], hprime := hprime_9195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753631725687, Q := 2550414746880, lo := 510224, hi := 1020445, k := 18242660878715, N0 := 86635537582349060453352696956078372485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (107, 1), (22567, 1), (415187, 1), (115596786478520415823, 1)], hprime := hprime_9196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753431766227, Q := 2550229543680, lo := 510292, hi := 1020582, k := 18238882058215, N0 := 86622955654557503213128592008278568985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (60347303, 1), (59523418628657046829827013, 1)], hprime := hprime_9197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753371778389, Q := 2550173982720, lo := 510313, hi := 1020623, k := 18237748412065, N0 := 86619181254389984997151084966028509535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (114405555270463, 1), (640742622993396107, 1)], hprime := hprime_9198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753331786497, Q := 2550136942080, lo := 510327, hi := 1020651, k := 18236992647965, N0 := 86616665033296241816266009615320747235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (1719550727, 1), (8754973859, 1), (251938400159, 1)], hprime := hprime_9199, heq := rfl }]
