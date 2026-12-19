-- fac_part_11.lean (t387): gap-table entries 4400..4799 (400 entries).
-- hprime_4400.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_4400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1567, 1), (1328055409, 1), (12842794691, 1), (29758319182699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1567
  · exact FacP11.primeP1328055409
  · exact FacP13.primeP12842794691
  · exact FacP17.primeP29758319182699

private theorem hprime_4401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6841, 1), (21911, 1), (5305692331300775077910345069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6841
  · exact FacP1.primeP21911
  · exact FacP27.primeP5305692331300775077910345069

private theorem hprime_4402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (77383, 1), (2128799, 1), (71517353, 1), (6149219445240559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP3.primeP77383
  · exact FacP6.primeP2128799
  · exact FacP9.primeP71517353
  · exact FacP19.primeP6149219445240559

private theorem hprime_4403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (71, 1), (167, 1), (37573, 1), (284467, 1), (4952807, 1), (3240071146597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP167
  · exact FacP2.primeP37573
  · exact FacP4.primeP284467
  · exact FacP7.primeP4952807
  · exact FacP16.primeP3240071146597

private theorem hprime_4404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (2621, 1), (106967252233081376623589258858123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP2621
  · exact FacP29.primeP106967252233081376623589258858123

private theorem hprime_4405 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (21588589313, 1), (33942624303693420842476693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP21588589313
  · exact FacP26.primeP33942624303693420842476693

private theorem hprime_4406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8129648367595119889913914301655641839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8129648367595119889913914301655641839

private theorem hprime_4407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97, 1), (829, 1), (12713, 1), (50913359578519553632272373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP97
  · exact FacP0.primeP829
  · exact FacP1.primeP12713
  · exact FacP26.primeP50913359578519553632272373

private theorem hprime_4408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (5689, 1), (6577, 1), (30749148546254791478383079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP5689
  · exact FacP0.primeP6577
  · exact FacP26.primeP30749148546254791478383079

private theorem hprime_4409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (5898380461, 1), (1584994536737, 1), (66880838174057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP12.primeP5898380461
  · exact FacP15.primeP1584994536737
  · exact FacP17.primeP66880838174057

private theorem hprime_4410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (13903, 1), (464251, 1), (3381401, 1), (1288628315571233059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP13903
  · exact FacP5.primeP464251
  · exact FacP7.primeP3381401
  · exact FacP21.primeP1288628315571233059

private theorem hprime_4411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1368551147, 1), (1115675587753, 1), (520548678009917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1368551147
  · exact FacP15.primeP1115675587753
  · exact FacP18.primeP520548678009917

private theorem hprime_4412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (35346907, 1), (731085281, 1), (1825860700527796741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP35346907
  · exact FacP11.primeP731085281
  · exact FacP21.primeP1825860700527796741

private theorem hprime_4413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1289, 1), (43855771, 1), (331688158369, 1), (195357866606069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1289
  · exact FacP9.primeP43855771
  · exact FacP15.primeP331688158369
  · exact FacP18.primeP195357866606069

private theorem hprime_4414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2957, 1), (281251, 1), (1461651547524682698306268381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2957
  · exact FacP4.primeP281251
  · exact FacP27.primeP1461651547524682698306268381

private theorem hprime_4415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2378837188055947, 1), (334047116642567105929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP2378837188055947
  · exact FacP23.primeP334047116642567105929

private theorem hprime_4416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (43, 1), (386993, 1), (326948610199058744595097471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP4.primeP386993
  · exact FacP27.primeP326948610199058744595097471

private theorem hprime_4417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (689167, 1), (189380591, 1), (6088325464974170466277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP689167
  · exact FacP10.primeP189380591
  · exact FacP24.primeP6088325464974170466277

private theorem hprime_4418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (595087, 1), (27643279, 1), (207259617356106815693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP5.primeP595087
  · exact FacP8.primeP27643279
  · exact FacP23.primeP207259617356106815693

private theorem hprime_4419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (1738937881, 1), (286539189774630523278043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP11.primeP1738937881
  · exact FacP25.primeP286539189774630523278043

private theorem hprime_4420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (1399, 1), (280673, 1), (25603106053001065096662523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP1399
  · exact FacP4.primeP280673
  · exact FacP26.primeP25603106053001065096662523

private theorem hprime_4421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (27472831522581989, 1), (489935281933756847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP20.primeP27472831522581989
  · exact FacP21.primeP489935281933756847

private theorem hprime_4422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (421, 1), (9138128294597198694035447683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP421
  · exact FacP27.primeP9138128294597198694035447683

private theorem hprime_4423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3661915551049744728226464464017650551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3661915551049744728226464464017650551

private theorem hprime_4424 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (104623, 1), (304677702807068612961908669279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP3.primeP104623
  · exact FacP28.primeP304677702807068612961908669279

private theorem hprime_4425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2027, 1), (285605242893583, 1), (1371470038133048593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2027
  · exact FacP18.primeP285605242893583
  · exact FacP21.primeP1371470038133048593

private theorem hprime_4426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (53, 1), (1355933, 1), (481087152757, 1), (425400029312267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP6.primeP1355933
  · exact FacP15.primeP481087152757
  · exact FacP18.primeP425400029312267

private theorem hprime_4427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2099646312523856510897143549563232871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2099646312523856510897143549563232871

private theorem hprime_4428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (12023651, 1), (13736125824697, 1), (129880133419661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP8.primeP12023651
  · exact FacP17.primeP13736125824697
  · exact FacP18.primeP129880133419661

private theorem hprime_4429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37, 1), (103, 1), (109, 1), (220589, 1), (29670866345631585001153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP103
  · exact FacP0.primeP109
  · exact FacP4.primeP220589
  · exact FacP24.primeP29670866345631585001153

private theorem hprime_4430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (89, 1), (15002209, 1), (20495470572429652189978573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP89
  · exact FacP8.primeP15002209
  · exact FacP26.primeP20495470572429652189978573

private theorem hprime_4431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (37, 1), (6027334307, 1), (72417297983, 1), (26460462750023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP12.primeP6027334307
  · exact FacP14.primeP72417297983
  · exact FacP17.primeP26460462750023

private theorem hprime_4432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3660522061816720743358820231534192641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3660522061816720743358820231534192641

private theorem hprime_4433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12917, 1), (29391107027, 1), (2089877926275933407921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12917
  · exact FacP13.primeP29391107027
  · exact FacP23.primeP2089877926275933407921

private theorem hprime_4434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37, 1), (571, 1), (2583698651, 1), (9579266041292157731401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP571
  · exact FacP12.primeP2583698651
  · exact FacP24.primeP9579266041292157731401

private theorem hprime_4435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (271, 1), (9908207, 1), (12510902490640536077417617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP8.primeP9908207
  · exact FacP26.primeP12510902490640536077417617

private theorem hprime_4436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (127, 1), (248041, 1), (417458747815901976100827971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP127
  · exact FacP4.primeP248041
  · exact FacP27.primeP417458747815901976100827971

private theorem hprime_4437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (263, 1), (11082361579, 1), (67915970758567443004081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP263
  · exact FacP13.primeP11082361579
  · exact FacP24.primeP67915970758567443004081

private theorem hprime_4438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (38821, 1), (1341138349633, 1), (15229806004996782119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP38821
  · exact FacP15.primeP1341138349633
  · exact FacP22.primeP15229806004996782119

private theorem hprime_4439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9857, 1), (21529, 1), (37780422341, 1), (74165363706947441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9857
  · exact FacP1.primeP21529
  · exact FacP13.primeP37780422341
  · exact FacP20.primeP74165363706947441

private theorem hprime_4440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8114384040419926584934952185969870781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8114384040419926584934952185969870781

private theorem hprime_4441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23117447177641, 1), (95352986856725000693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP17.primeP23117447177641
  · exact FacP23.primeP95352986856725000693

private theorem hprime_4442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (479, 1), (827, 1), (1483, 1), (25169, 1), (53607462938007694522943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP0.primeP827
  · exact FacP0.primeP1483
  · exact FacP1.primeP25169
  · exact FacP24.primeP53607462938007694522943

private theorem hprime_4443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (67, 1), (571, 1), (61355576669, 1), (1345755955347876493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP67
  · exact FacP0.primeP571
  · exact FacP14.primeP61355576669
  · exact FacP21.primeP1345755955347876493

private theorem hprime_4444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (51253075747, 1), (222013755497299757902189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP14.primeP51253075747
  · exact FacP25.primeP222013755497299757902189

private theorem hprime_4445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (17157827777, 1), (51366806981633047497881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP13.primeP17157827777
  · exact FacP24.primeP51366806981633047497881

private theorem hprime_4446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (947, 1), (108045383, 1), (146076294919, 1), (140407583009359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP947
  · exact FacP10.primeP108045383
  · exact FacP14.primeP146076294919
  · exact FacP18.primeP140407583009359

private theorem hprime_4447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (15437353, 1), (1372322778719, 1), (37409820643590151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP15437353
  · exact FacP15.primeP1372322778719
  · exact FacP20.primeP37409820643590151

private theorem hprime_4448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (3091057, 1), (40813754696811034114671954379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP7.primeP3091057
  · exact FacP28.primeP40813754696811034114671954379

private theorem hprime_4449 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (24023, 1), (80990087, 1), (510711443526307390111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP24023
  · exact FacP9.primeP80990087
  · exact FacP23.primeP510711443526307390111

private theorem hprime_4450 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (17, 1), (23, 1), (1289717431, 1), (111210011882686224852013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP1289717431
  · exact FacP25.primeP111210011882686224852013

private theorem hprime_4451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (1147181587, 1), (7120942949569884473017033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP11.primeP1147181587
  · exact FacP26.primeP7120942949569884473017033

private theorem hprime_4452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (1544970387916519472119109446085071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP30.primeP1544970387916519472119109446085071

private theorem hprime_4453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (275645340549373, 1), (29425803153941545162033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP275645340549373
  · exact FacP24.primeP29425803153941545162033

private theorem hprime_4454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (199, 1), (3407, 1), (5171, 1), (35279, 1), (4360457, 1), (2086807959189839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP199
  · exact FacP0.primeP3407
  · exact FacP0.primeP5171
  · exact FacP2.primeP35279
  · exact FacP7.primeP4360457
  · exact FacP19.primeP2086807959189839

private theorem hprime_4455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (2053, 1), (91866114968096942222262191837833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP2053
  · exact FacP29.primeP91866114968096942222262191837833

private theorem hprime_4456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (151, 1), (163, 1), (12923, 1), (19391, 1), (24989, 1), (10568027, 1), (4559707639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP0.primeP163
  · exact FacP1.primeP12923
  · exact FacP1.primeP19391
  · exact FacP1.primeP24989
  · exact FacP8.primeP10568027
  · exact FacP12.primeP4559707639

private theorem hprime_4457 : ∀ q e, (q, e) ∈ [(5, 6), (7, 1), (23, 3), (359664024576217929425857125629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP28.primeP359664024576217929425857125629

private theorem hprime_4458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (106374187, 1), (126149572061, 1), (59026001934654077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP106374187
  · exact FacP14.primeP126149572061
  · exact FacP20.primeP59026001934654077

private theorem hprime_4459 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (5865516224701937093539905579809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP29.primeP5865516224701937093539905579809

private theorem hprime_4460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (43, 1), (1699, 1), (4759, 1), (21422587, 1), (6254938161617316701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP1699
  · exact FacP0.primeP4759
  · exact FacP8.primeP21422587
  · exact FacP22.primeP6254938161617316701

private theorem hprime_4461 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (19, 1), (190812673, 1), (150084647087153970501337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP10.primeP190812673
  · exact FacP25.primeP150084647087153970501337

private theorem hprime_4462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1721, 1), (6131311, 1), (133837051, 1), (560689988299979753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1721
  · exact FacP7.primeP6131311
  · exact FacP10.primeP133837051
  · exact FacP21.primeP560689988299979753

private theorem hprime_4463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (41, 1), (6733, 1), (538801, 1), (280184586208005658577257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP6733
  · exact FacP5.primeP538801
  · exact FacP25.primeP280184586208005658577257

private theorem hprime_4464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (146407, 1), (647710577, 1), (8950514909677595999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP3.primeP146407
  · exact FacP11.primeP647710577
  · exact FacP22.primeP8950514909677595999

private theorem hprime_4465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (271, 1), (293, 1), (485689, 1), (31491011068306652943730127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP0.primeP293
  · exact FacP5.primeP485689
  · exact FacP26.primeP31491011068306652943730127

private theorem hprime_4466 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (167, 1), (1543, 1), (3469, 1), (24432493, 1), (39479513, 1), (44644014421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP167
  · exact FacP0.primeP1543
  · exact FacP0.primeP3469
  · exact FacP8.primeP24432493
  · exact FacP9.primeP39479513
  · exact FacP14.primeP44644014421

private theorem hprime_4467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11287, 1), (21141843301, 1), (3317599615082806066267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11287
  · exact FacP13.primeP21141843301
  · exact FacP24.primeP3317599615082806066267

private theorem hprime_4468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (487, 1), (5238029, 1), (8461012684144258920682471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP487
  · exact FacP7.primeP5238029
  · exact FacP26.primeP8461012684144258920682471

private theorem hprime_4469 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47287, 1), (326288959, 1), (10259900841583694863649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP47287
  · exact FacP10.primeP326288959
  · exact FacP24.primeP10259900841583694863649

private theorem hprime_4470 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (281, 1), (113363161642779290669736420364241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP281
  · exact FacP29.primeP113363161642779290669736420364241

private theorem hprime_4471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1277, 1), (619674590638491818077401057213751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1277
  · exact FacP30.primeP619674590638491818077401057213751

private theorem hprime_4472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (877, 1), (40637, 1), (56859403, 1), (348438889, 1), (38643556417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP877
  · exact FacP2.primeP40637
  · exact FacP9.primeP56859403
  · exact FacP10.primeP348438889
  · exact FacP13.primeP38643556417

private theorem hprime_4473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3656064678324927796183768948636799009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3656064678324927796183768948636799009

private theorem hprime_4474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (469411, 1), (269162821, 1), (6261785612635455858953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP469411
  · exact FacP10.primeP269162821
  · exact FacP24.primeP6261785612635455858953

private theorem hprime_4475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (7477, 1), (594710900318678129074466257169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP7477
  · exact FacP28.primeP594710900318678129074466257169

private theorem hprime_4476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (102103, 1), (123668729, 1), (4115528292573520608481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP102103
  · exact FacP10.primeP123668729
  · exact FacP24.primeP4115528292573520608481

private theorem hprime_4477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (197, 1), (523, 1), (1901, 1), (15401, 1), (940241, 1), (14956215130360501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP0.primeP197
  · exact FacP0.primeP523
  · exact FacP0.primeP1901
  · exact FacP1.primeP15401
  · exact FacP5.primeP940241
  · exact FacP19.primeP14956215130360501

private theorem hprime_4478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (243893570494897, 1), (3242903858815119945161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP243893570494897
  · exact FacP24.primeP3242903858815119945161

private theorem hprime_4479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (16523606654713, 1), (1111069991050943585633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP17.primeP16523606654713
  · exact FacP23.primeP1111069991050943585633

private theorem hprime_4480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1657, 1), (9043, 1), (6773423, 1), (20568871, 1), (3880568392542671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1657
  · exact FacP0.primeP9043
  · exact FacP7.primeP6773423
  · exact FacP8.primeP20568871
  · exact FacP19.primeP3880568392542671

private theorem hprime_4481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (53, 1), (203457558338401, 1), (2297838761560028293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP18.primeP203457558338401
  · exact FacP21.primeP2297838761560028293

private theorem hprime_4482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (2087, 1), (41742511, 1), (7877329704316176840361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP2087
  · exact FacP9.primeP41742511
  · exact FacP24.primeP7877329704316176840361

private theorem hprime_4483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1035006919, 1), (75713085431, 1), (11236375388989559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1035006919
  · exact FacP14.primeP75713085431
  · exact FacP19.primeP11236375388989559

private theorem hprime_4484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (896043616024484102661206663999101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP896043616024484102661206663999101

private theorem hprime_4485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (733, 1), (17789, 1), (10899149, 1), (3352630925995376731571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP733
  · exact FacP1.primeP17789
  · exact FacP8.primeP10899149
  · exact FacP24.primeP3352630925995376731571

private theorem hprime_4486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (149855702651, 1), (142308587452398235654103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP14.primeP149855702651
  · exact FacP25.primeP142308587452398235654103

private theorem hprime_4487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41719, 1), (32602013, 1), (226548540893, 1), (11860660268869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP41719
  · exact FacP9.primeP32602013
  · exact FacP14.primeP226548540893
  · exact FacP16.primeP11860660268869

private theorem hprime_4488 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (5639, 1), (16756591, 1), (1672780544231923631441059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5639
  · exact FacP8.primeP16756591
  · exact FacP25.primeP1672780544231923631441059

private theorem hprime_4489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (7759, 1), (124183, 1), (504857, 1), (897437617190344379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP7759
  · exact FacP3.primeP124183
  · exact FacP5.primeP504857
  · exact FacP21.primeP897437617190344379

private theorem hprime_4490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (193, 1), (2371, 1), (5153, 1), (21562117463, 1), (8786098763441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP193
  · exact FacP0.primeP2371
  · exact FacP0.primeP5153
  · exact FacP13.primeP21562117463
  · exact FacP16.primeP8786098763441

private theorem hprime_4491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7882423, 1), (4919247227, 1), (2286566666108843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7882423
  · exact FacP12.primeP4919247227
  · exact FacP19.primeP2286566666108843

private theorem hprime_4492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (3753231736132778026913390453763457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP3753231736132778026913390453763457

private theorem hprime_4493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (221138631269, 1), (1926831004446139557052741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP14.primeP221138631269
  · exact FacP25.primeP1926831004446139557052741

private theorem hprime_4494 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (158008289151404822741773368831414463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP158008289151404822741773368831414463

private theorem hprime_4495 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (41, 1), (191, 1), (883, 1), (508033, 1), (20484062351, 1), (1067587967549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP191
  · exact FacP0.primeP883
  · exact FacP5.primeP508033
  · exact FacP13.primeP20484062351
  · exact FacP15.primeP1067587967549

private theorem hprime_4496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (89, 1), (101, 1), (31769, 1), (211339, 1), (165690968011862990087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP89
  · exact FacP0.primeP101
  · exact FacP2.primeP31769
  · exact FacP4.primeP211339
  · exact FacP23.primeP165690968011862990087

private theorem hprime_4497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (163, 1), (3894343760569, 1), (60677063626143494389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP16.primeP3894343760569
  · exact FacP22.primeP60677063626143494389

private theorem hprime_4498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (8142278329136942216032834039959917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP30.primeP8142278329136942216032834039959917

private theorem hprime_4499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (659, 1), (50855505316404670197587142701537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP659
  · exact FacP29.primeP50855505316404670197587142701537

private theorem hprime_4500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (29, 1), (37, 1), (10276627, 1), (4212834234882553368912641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP8.primeP10276627
  · exact FacP25.primeP4212834234882553368912641

private theorem hprime_4501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (9787, 1), (8174793668567, 1), (759231968169481727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP9787
  · exact FacP16.primeP8174793668567
  · exact FacP21.primeP759231968169481727

private theorem hprime_4502 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (2437, 1), (2817579417684972842462942301671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2437
  · exact FacP29.primeP2817579417684972842462942301671

private theorem hprime_4503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (39541, 1), (56131, 1), (573757, 1), (22054223, 1), (729820380983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP2.primeP39541
  · exact FacP2.primeP56131
  · exact FacP5.primeP573757
  · exact FacP8.primeP22054223
  · exact FacP15.primeP729820380983

private theorem hprime_4504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (172181785361256826594773557160836357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP172181785361256826594773557160836357

private theorem hprime_4505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (709, 1), (73249518855529892576113483826879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP709
  · exact FacP29.primeP73249518855529892576113483826879

private theorem hprime_4506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (167570512271, 1), (14582222329127959933993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP14.primeP167570512271
  · exact FacP24.primeP14582222329127959933993

private theorem hprime_4507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (789186686397751777317558232023770107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP789186686397751777317558232023770107

private theorem hprime_4508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (126381062861, 1), (64010077015162032427609081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP126381062861
  · exact FacP26.primeP64010077015162032427609081

private theorem hprime_4509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (461, 1), (205019, 1), (3228457, 1), (216246523, 1), (11959854018257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP461
  · exact FacP4.primeP205019
  · exact FacP7.primeP3228457
  · exact FacP10.primeP216246523
  · exact FacP16.primeP11959854018257

private theorem hprime_4510 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (4770263, 1), (10445179319, 1), (12860422620871886191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4770263
  · exact FacP13.primeP10445179319
  · exact FacP22.primeP12860422620871886191

private theorem hprime_4511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (137, 1), (2906846599, 1), (1044627464707, 1), (5036897553131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP12.primeP2906846599
  · exact FacP15.primeP1044627464707
  · exact FacP16.primeP5036897553131

private theorem hprime_4512 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (14285057, 1), (90434501, 1), (10481044268939330609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP14285057
  · exact FacP9.primeP90434501
  · exact FacP22.primeP10481044268939330609

private theorem hprime_4513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (260890421402164613887455973171991341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP30.primeP260890421402164613887455973171991341

private theorem hprime_4514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (17396077951908853, 1), (45347363531775772903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP17396077951908853
  · exact FacP22.primeP45347363531775772903

private theorem hprime_4515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (269, 1), (264928743602603, 1), (1729390179594460819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP269
  · exact FacP18.primeP264928743602603
  · exact FacP21.primeP1729390179594460819

private theorem hprime_4516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (20219, 1), (1785793, 1), (136763611, 1), (10046263254184799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP1.primeP20219
  · exact FacP6.primeP1785793
  · exact FacP10.primeP136763611
  · exact FacP19.primeP10046263254184799

private theorem hprime_4517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (59, 1), (67, 1), (6709, 1), (238943, 1), (9573016811588465380891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP67
  · exact FacP0.primeP6709
  · exact FacP4.primeP238943
  · exact FacP24.primeP9573016811588465380891

private theorem hprime_4518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (826811, 1), (48092820424549, 1), (19832154558153121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP826811
  · exact FacP17.primeP48092820424549
  · exact FacP20.primeP19832154558153121

private theorem hprime_4519 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (349039, 1), (340556686726532605274510967823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP349039
  · exact FacP28.primeP340556686726532605274510967823

private theorem hprime_4520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (111857741, 1), (7238873623, 1), (23751519127440239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP10.primeP111857741
  · exact FacP12.primeP7238873623
  · exact FacP20.primeP23751519127440239

private theorem hprime_4521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (26729, 1), (129593, 1), (15665225697672794848524539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP1.primeP26729
  · exact FacP3.primeP129593
  · exact FacP26.primeP15665225697672794848524539

private theorem hprime_4522 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (2459, 1), (8389, 1), (14126221, 1), (3405890930848871869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP2459
  · exact FacP0.primeP8389
  · exact FacP8.primeP14126221
  · exact FacP21.primeP3405890930848871869

private theorem hprime_4523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (55619, 1), (6319956035190988768013099038409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP55619
  · exact FacP29.primeP6319956035190988768013099038409

private theorem hprime_4524 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (79633, 1), (27885166170240040772295168367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP3.primeP79633
  · exact FacP28.primeP27885166170240040772295168367

private theorem hprime_4525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (193, 1), (193451, 1), (477497, 1), (36855086576518366609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP193
  · exact FacP4.primeP193451
  · exact FacP5.primeP477497
  · exact FacP22.primeP36855086576518366609

private theorem hprime_4526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (953, 1), (2370847, 1), (677460923, 1), (112070393427637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP0.primeP953
  · exact FacP6.primeP2370847
  · exact FacP11.primeP677460923
  · exact FacP18.primeP112070393427637

private theorem hprime_4527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (3403791405613, 1), (87908399501678711991221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP3403791405613
  · exact FacP24.primeP87908399501678711991221

private theorem hprime_4528 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2789, 1), (20051, 1), (1494313939, 1), (1886041373492454193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2789
  · exact FacP1.primeP20051
  · exact FacP11.primeP1494313939
  · exact FacP21.primeP1886041373492454193

private theorem hprime_4529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (409391, 1), (815184439, 1), (1498728303793481797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP5.primeP409391
  · exact FacP11.primeP815184439
  · exact FacP21.primeP1498728303793481797

private theorem hprime_4530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (30011, 1), (1775629, 1), (13897755997, 1), (267987413131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP30011
  · exact FacP6.primeP1775629
  · exact FacP13.primeP13897755997
  · exact FacP15.primeP267987413131

private theorem hprime_4531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (136973374991917899452764081712956679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP30.primeP136973374991917899452764081712956679

private theorem hprime_4532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (313, 1), (479, 1), (266030947210682981787858638623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP0.primeP479
  · exact FacP28.primeP266030947210682981787858638623

private theorem hprime_4533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (223, 1), (8585989, 1), (5323723163402428407999191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP223
  · exact FacP8.primeP8585989
  · exact FacP26.primeP5323723163402428407999191

private theorem hprime_4534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (149827, 1), (785357108941, 1), (3078647804431013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP149827
  · exact FacP15.primeP785357108941
  · exact FacP19.primeP3078647804431013

private theorem hprime_4535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (653951, 1), (1345399307246019610564358785591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP653951
  · exact FacP28.primeP1345399307246019610564358785591

private theorem hprime_4536 : ∀ q e, (q, e) ∈ [(5, 2), (7, 4), (4513, 1), (471401245293337040280417173293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4513
  · exact FacP28.primeP471401245293337040280417173293

private theorem hprime_4537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (109, 1), (2028950503, 1), (2148862353472951491475523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP109
  · exact FacP12.primeP2028950503
  · exact FacP25.primeP2148862353472951491475523

private theorem hprime_4538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (1613, 1), (25269989, 1), (20934204290599952288297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP1613
  · exact FacP8.primeP25269989
  · exact FacP24.primeP20934204290599952288297

private theorem hprime_4539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (494381231715964237, 1), (4235858247951113503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP494381231715964237
  · exact FacP21.primeP4235858247951113503

private theorem hprime_4540 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (31823191384112866267768420492610077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP31823191384112866267768420492610077

private theorem hprime_4541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5262606008801, 1), (1535085230829375432812023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP5262606008801
  · exact FacP25.primeP1535085230829375432812023

private theorem hprime_4542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 2), (14580362135021, 1), (32127230464544338283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP17.primeP14580362135021
  · exact FacP22.primeP32127230464544338283

private theorem hprime_4543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2539571, 1), (2626321558127977343053071327061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2539571
  · exact FacP28.primeP2626321558127977343053071327061

private theorem hprime_4544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (101, 1), (311, 1), (2687, 1), (520746579670535222483660221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP101
  · exact FacP0.primeP311
  · exact FacP0.primeP2687
  · exact FacP27.primeP520746579670535222483660221

private theorem hprime_4545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (283, 1), (41621, 1), (661670637270515763525191201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP283
  · exact FacP2.primeP41621
  · exact FacP27.primeP661670637270515763525191201

private theorem hprime_4546 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (593, 1), (53093096031489138117525518337407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP593
  · exact FacP29.primeP53093096031489138117525518337407

private theorem hprime_4547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23417, 1), (33609136286313919185597948924869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP23417
  · exact FacP29.primeP33609136286313919185597948924869

private theorem hprime_4548 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (23, 1), (664117, 1), (650152694927, 1), (25001516066789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP5.primeP664117
  · exact FacP15.primeP650152694927
  · exact FacP17.primeP25001516066789

private theorem hprime_4549 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 2), (29, 1), (199, 1), (3146788679, 1), (2375132947192154131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP199
  · exact FacP12.primeP3146788679
  · exact FacP21.primeP2375132947192154131

private theorem hprime_4550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2063, 1), (39419, 1), (9676647320853909754608829361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2063
  · exact FacP2.primeP39419
  · exact FacP27.primeP9676647320853909754608829361

private theorem hprime_4551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (11161, 1), (1155403, 1), (21392603, 1), (163507149745087219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP1.primeP11161
  · exact FacP6.primeP1155403
  · exact FacP8.primeP21392603
  · exact FacP20.primeP163507149745087219

private theorem hprime_4552 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (547, 1), (4293915160826553488833206171223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP547
  · exact FacP29.primeP4293915160826553488833206171223

private theorem hprime_4553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3517, 1), (9421, 1), (2243057, 1), (14030186063, 1), (754541350681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3517
  · exact FacP1.primeP9421
  · exact FacP6.primeP2243057
  · exact FacP13.primeP14030186063
  · exact FacP15.primeP754541350681

private theorem hprime_4554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (131, 1), (2539687661590771913053953227633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP28.primeP2539687661590771913053953227633

private theorem hprime_4555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (459841, 1), (17555610679562836359974327349067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP459841
  · exact FacP29.primeP17555610679562836359974327349067

private theorem hprime_4556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1319, 1), (1483, 1), (2383, 1), (91146063195451869151653097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1319
  · exact FacP0.primeP1483
  · exact FacP0.primeP2383
  · exact FacP26.primeP91146063195451869151653097

private theorem hprime_4557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (69383, 1), (434717, 1), (12443833, 1), (5863921151320409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP69383
  · exact FacP5.primeP434717
  · exact FacP8.primeP12443833
  · exact FacP19.primeP5863921151320409

private theorem hprime_4558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (2729927997678540417101609160002081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP2729927997678540417101609160002081

private theorem hprime_4559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (107, 1), (137, 1), (104183, 1), (2380129345475232939777391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP107
  · exact FacP0.primeP137
  · exact FacP3.primeP104183
  · exact FacP25.primeP2380129345475232939777391

private theorem hprime_4560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (337, 1), (308849, 1), (409733, 1), (189230739899934523635521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP4.primeP308849
  · exact FacP5.primeP409733
  · exact FacP25.primeP189230739899934523635521

private theorem hprime_4561 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (37, 1), (409, 1), (13525661, 1), (155423006485861612438033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP409
  · exact FacP8.primeP13525661
  · exact FacP25.primeP155423006485861612438033

private theorem hprime_4562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (8875001, 1), (15445933249, 1), (301863681072256763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP8.primeP8875001
  · exact FacP13.primeP15445933249
  · exact FacP21.primeP301863681072256763

private theorem hprime_4563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (919, 1), (5479, 1), (24247, 1), (386339437586074431939107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP919
  · exact FacP0.primeP5479
  · exact FacP1.primeP24247
  · exact FacP25.primeP386339437586074431939107

private theorem hprime_4564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (9209, 1), (7735522829268276324355102501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP9209
  · exact FacP27.primeP7735522829268276324355102501

private theorem hprime_4565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (461, 1), (993825827, 1), (132001160512110031370369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP461
  · exact FacP11.primeP993825827
  · exact FacP25.primeP132001160512110031370369

private theorem hprime_4566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (49057, 1), (62054876950867484112218907853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP49057
  · exact FacP28.primeP62054876950867484112218907853

private theorem hprime_4567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (28201, 1), (425083, 1), (65572303576968958751208583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP28201
  · exact FacP5.primeP425083
  · exact FacP26.primeP65572303576968958751208583

private theorem hprime_4568 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (157207751932022391280416417996930043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP157207751932022391280416417996930043

private theorem hprime_4569 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (81008437, 1), (310164170426237129425239673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP81008437
  · exact FacP27.primeP310164170426237129425239673

private theorem hprime_4570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27067, 1), (134673631454109695629892442387293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP27067
  · exact FacP29.primeP134673631454109695629892442387293

private theorem hprime_4571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (86391965621197, 1), (9097899943977940227991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP86391965621197
  · exact FacP24.primeP9097899943977940227991

private theorem hprime_4572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (491, 1), (2203787, 1), (7456018246579635706622867467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP491
  · exact FacP6.primeP2203787
  · exact FacP27.primeP7456018246579635706622867467

private theorem hprime_4573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (5226619, 1), (3541143839, 1), (22543441133796389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP7.primeP5226619
  · exact FacP12.primeP3541143839
  · exact FacP20.primeP22543441133796389

private theorem hprime_4574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (9378037, 1), (325276629046711577769983963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP8.primeP9378037
  · exact FacP27.primeP325276629046711577769983963

private theorem hprime_4575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (3402241, 1), (235951379, 1), (63416268049093507507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP7.primeP3402241
  · exact FacP10.primeP235951379
  · exact FacP22.primeP63416268049093507507

private theorem hprime_4576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (49726559339, 1), (65277624229, 1), (33077073297539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP14.primeP49726559339
  · exact FacP14.primeP65277624229
  · exact FacP17.primeP33077073297539

private theorem hprime_4577 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 1), (96493, 1), (373657, 1), (1797416287, 1), (11592926072809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP3.primeP96493
  · exact FacP4.primeP373657
  · exact FacP11.primeP1797416287
  · exact FacP16.primeP11592926072809

private theorem hprime_4578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1219215133, 1), (55281691679, 1), (11658690130049107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1219215133
  · exact FacP14.primeP55281691679
  · exact FacP19.primeP11658690130049107

private theorem hprime_4579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (128005579637189, 1), (63014519971365292431727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP128005579637189
  · exact FacP24.primeP63014519971365292431727

private theorem hprime_4580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (103, 1), (248981, 1), (285642391, 1), (43170302494027697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP103
  · exact FacP4.primeP248981
  · exact FacP10.primeP285642391
  · exact FacP20.primeP43170302494027697

private theorem hprime_4581 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (2393, 1), (27581, 1), (71473, 1), (214949797, 1), (11918025266663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP2393
  · exact FacP1.primeP27581
  · exact FacP3.primeP71473
  · exact FacP10.primeP214949797
  · exact FacP16.primeP11918025266663

private theorem hprime_4582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (2333, 1), (6553, 1), (12972342850275669696761531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP2333
  · exact FacP0.primeP6553
  · exact FacP26.primeP12972342850275669696761531

private theorem hprime_4583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (263, 1), (6619, 1), (51361, 1), (1156483, 1), (77985858022278757609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP0.primeP6619
  · exact FacP2.primeP51361
  · exact FacP6.primeP1156483
  · exact FacP22.primeP77985858022278757609

private theorem hprime_4584 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (89, 1), (58153, 1), (740092689211908516456056047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP89
  · exact FacP2.primeP58153
  · exact FacP27.primeP740092689211908516456056047

private theorem hprime_4585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (33053, 1), (1827273988672145337436557333937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP2.primeP33053
  · exact FacP28.primeP1827273988672145337436557333937

private theorem hprime_4586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (26153, 1), (351708457, 1), (85342464526430014283749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP26153
  · exact FacP10.primeP351708457
  · exact FacP24.primeP85342464526430014283749

private theorem hprime_4587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (189529, 1), (2805635345286992399673464622217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP189529
  · exact FacP29.primeP2805635345286992399673464622217

private theorem hprime_4588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (16061, 1), (342233, 1), (142791173651635469906763043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP16061
  · exact FacP4.primeP342233
  · exact FacP26.primeP142791173651635469906763043

private theorem hprime_4589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (21210450710143709576726690935253281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP30.primeP21210450710143709576726690935253281

private theorem hprime_4590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (275969, 1), (29492999761, 1), (736014451516102877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP4.primeP275969
  · exact FacP13.primeP29492999761
  · exact FacP21.primeP736014451516102877

private theorem hprime_4591 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (25589, 1), (8418227, 1), (38345098566886309353179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP25589
  · exact FacP7.primeP8418227
  · exact FacP24.primeP38345098566886309353179

private theorem hprime_4592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1663, 1), (946249, 1), (770005347077706284223179453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1663
  · exact FacP5.primeP946249
  · exact FacP27.primeP770005347077706284223179453

private theorem hprime_4593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (3769680037, 1), (4056127523615600734988777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP12.primeP3769680037
  · exact FacP25.primeP4056127523615600734988777

private theorem hprime_4594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (6673, 1), (56612510302952546562909552821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6673
  · exact FacP28.primeP56612510302952546562909552821

private theorem hprime_4595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1117, 1), (6361, 1), (9643, 1), (220807, 1), (379273, 1), (1404264958331489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1117
  · exact FacP0.primeP6361
  · exact FacP1.primeP9643
  · exact FacP4.primeP220807
  · exact FacP4.primeP379273
  · exact FacP19.primeP1404264958331489

private theorem hprime_4596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (204151621, 1), (3842049644212816922628922913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP204151621
  · exact FacP27.primeP3842049644212816922628922913

private theorem hprime_4597 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (23, 1), (29, 1), (47, 1), (199, 1), (6895783138063702141351159783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP0.primeP199
  · exact FacP27.primeP6895783138063702141351159783

private theorem hprime_4598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (31266303686623145272813727927151503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP31266303686623145272813727927151503

private theorem hprime_4599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (53, 1), (83, 1), (18211, 1), (184337, 1), (8823800622893752739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP18211
  · exact FacP4.primeP184337
  · exact FacP22.primeP8823800622893752739

private theorem hprime_4600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (599, 1), (1802296697, 1), (726422002389886557140401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP599
  · exact FacP11.primeP1802296697
  · exact FacP25.primeP726422002389886557140401

private theorem hprime_4601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (1069, 1), (569021, 1), (67852797287163949028403139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1069
  · exact FacP5.primeP569021
  · exact FacP26.primeP67852797287163949028403139

private theorem hprime_4602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (593, 1), (54017713, 1), (251479696131034783645429991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP593
  · exact FacP9.primeP54017713
  · exact FacP26.primeP251479696131034783645429991

private theorem hprime_4603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (227, 1), (1721, 1), (4898213, 1), (1370463734297562815843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP1721
  · exact FacP7.primeP4898213
  · exact FacP23.primeP1370463734297562815843

private theorem hprime_4604 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (61, 1), (3779, 1), (1048003481467, 1), (57018266550893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP0.primeP3779
  · exact FacP15.primeP1048003481467
  · exact FacP17.primeP57018266550893

private theorem hprime_4605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (10752407791, 1), (4288113738322657921571219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP10752407791
  · exact FacP25.primeP4288113738322657921571219

private theorem hprime_4606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (71, 1), (859, 1), (4703, 1), (73854673638431806242292481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP71
  · exact FacP0.primeP859
  · exact FacP0.primeP4703
  · exact FacP26.primeP73854673638431806242292481

private theorem hprime_4607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (780733, 1), (45773174716457, 1), (1446611936777971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP5.primeP780733
  · exact FacP17.primeP45773174716457
  · exact FacP19.primeP1446611936777971

private theorem hprime_4608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (261095993, 1), (234293278396013811232587353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP10.primeP261095993
  · exact FacP26.primeP234293278396013811232587353

private theorem hprime_4609 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1569490700203868003649047035849693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP1569490700203868003649047035849693

private theorem hprime_4610 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (156728405480992044966240058664290591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP156728405480992044966240058664290591

private theorem hprime_4611 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (1038619007, 1), (829504188370590335015471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP11.primeP1038619007
  · exact FacP25.primeP829504188370590335015471

private theorem hprime_4612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (15331, 1), (26778804907, 1), (1446886923704081988097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15331
  · exact FacP13.primeP26778804907
  · exact FacP23.primeP1446886923704081988097

private theorem hprime_4613 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (6813121590562553007570504420801799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP6813121590562553007570504420801799

private theorem hprime_4614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (311, 1), (2518979277989770477942624315783099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP30.primeP2518979277989770477942624315783099

private theorem hprime_4615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (65449, 1), (566803301263, 1), (217005341571929757971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP65449
  · exact FacP15.primeP566803301263
  · exact FacP23.primeP217005341571929757971

private theorem hprime_4616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1021, 1), (81633628213427, 1), (9398226185053994581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1021
  · exact FacP17.primeP81633628213427
  · exact FacP22.primeP9398226185053994581

private theorem hprime_4617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (79, 1), (3361, 1), (12781, 1), (27763, 1), (309367, 1), (1414205627412337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP3361
  · exact FacP1.primeP12781
  · exact FacP1.primeP27763
  · exact FacP4.primeP309367
  · exact FacP19.primeP1414205627412337

private theorem hprime_4618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (5910973, 1), (13488647, 1), (3511202945834803444663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP5910973
  · exact FacP8.primeP13488647
  · exact FacP24.primeP3511202945834803444663

private theorem hprime_4619 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (53, 1), (59, 1), (757, 1), (9029, 1), (1465612975980196419011957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP59
  · exact FacP0.primeP757
  · exact FacP0.primeP9029
  · exact FacP25.primeP1465612975980196419011957

private theorem hprime_4620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (337, 1), (383, 1), (167317, 1), (4014152167, 1), (3444345742386487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP0.primeP383
  · exact FacP4.primeP167317
  · exact FacP12.primeP4014152167
  · exact FacP19.primeP3444345742386487

private theorem hprime_4621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3511, 1), (61289902055537, 1), (3638804382295536239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3511
  · exact FacP17.primeP61289902055537
  · exact FacP21.primeP3638804382295536239

private theorem hprime_4622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2903, 1), (6479003, 1), (28260021095283284314282073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2903
  · exact FacP7.primeP6479003
  · exact FacP26.primeP28260021095283284314282073

private theorem hprime_4623 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (1039, 1), (11813, 1), (319234703, 1), (26534226890368678259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1039
  · exact FacP1.primeP11813
  · exact FacP10.primeP319234703
  · exact FacP22.primeP26534226890368678259

private theorem hprime_4624 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (89, 1), (14843, 1), (35002062392813, 1), (2736800413385183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP1.primeP14843
  · exact FacP17.primeP35002062392813
  · exact FacP19.primeP2736800413385183

private theorem hprime_4625 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 2), (286393, 1), (140618470135485808572456743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP4.primeP286393
  · exact FacP26.primeP140618470135485808572456743

private theorem hprime_4626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (336227, 1), (3139031251, 1), (544135226125255783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP4.primeP336227
  · exact FacP12.primeP3139031251
  · exact FacP21.primeP544135226125255783

private theorem hprime_4627 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3469, 1), (187123, 1), (376133, 1), (5883919, 1), (108966201585457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3469
  · exact FacP4.primeP187123
  · exact FacP4.primeP376133
  · exact FacP7.primeP5883919
  · exact FacP18.primeP108966201585457

private theorem hprime_4628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (14437, 1), (1296729741319, 1), (588806187397693451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP1.primeP14437
  · exact FacP15.primeP1296729741319
  · exact FacP21.primeP588806187397693451

private theorem hprime_4629 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (127, 1), (193, 1), (2046431, 1), (19751628061177349384791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP127
  · exact FacP0.primeP193
  · exact FacP6.primeP2046431
  · exact FacP24.primeP19751628061177349384791

private theorem hprime_4630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (173, 1), (2939, 1), (128939, 1), (258617, 1), (2714767360018286927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP2939
  · exact FacP3.primeP128939
  · exact FacP4.primeP258617
  · exact FacP21.primeP2714767360018286927

private theorem hprime_4631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (23, 1), (43867, 1), (8118136121700761393461147663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP2.primeP43867
  · exact FacP27.primeP8118136121700761393461147663

private theorem hprime_4632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (114465756359, 1), (1899117084958751682150953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP14.primeP114465756359
  · exact FacP25.primeP1899117084958751682150953

private theorem hprime_4633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (94309, 1), (97423, 1), (1494945933769, 1), (56959928634281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP94309
  · exact FacP3.primeP97423
  · exact FacP15.primeP1494945933769
  · exact FacP17.primeP56959928634281

private theorem hprime_4634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (787, 1), (2251, 1), (74507, 1), (394422365041, 1), (550193073649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP787
  · exact FacP0.primeP2251
  · exact FacP3.primeP74507
  · exact FacP15.primeP394422365041
  · exact FacP15.primeP550193073649

private theorem hprime_4635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (53, 1), (1499, 1), (41669, 1), (233841998827, 1), (3830650851031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1499
  · exact FacP2.primeP41669
  · exact FacP14.primeP233841998827
  · exact FacP16.primeP3830650851031

private theorem hprime_4636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9437, 1), (1205066721719227, 1), (52225602853031527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9437
  · exact FacP19.primeP1205066721719227
  · exact FacP20.primeP52225602853031527

private theorem hprime_4637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (1237, 1), (1399, 1), (3576133238216326005914280929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP1237
  · exact FacP0.primeP1399
  · exact FacP27.primeP3576133238216326005914280929

private theorem hprime_4638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (13669, 1), (20707, 1), (94559, 1), (32788502853218482519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP1.primeP13669
  · exact FacP1.primeP20707
  · exact FacP3.primeP94559
  · exact FacP22.primeP32788502853218482519

private theorem hprime_4639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1129, 1), (102761, 1), (10505546964955846932103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1129
  · exact FacP3.primeP102761
  · exact FacP24.primeP10505546964955846932103

private theorem hprime_4640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277, 1), (439, 1), (5449753, 1), (208194769174740741860419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP277
  · exact FacP0.primeP439
  · exact FacP7.primeP5449753
  · exact FacP25.primeP208194769174740741860419

private theorem hprime_4641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (378516337, 1), (2066153414487248006447755297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP378516337
  · exact FacP27.primeP2066153414487248006447755297

private theorem hprime_4642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (401840548409, 1), (67104423688170009926107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP15.primeP401840548409
  · exact FacP24.primeP67104423688170009926107

private theorem hprime_4643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (233, 1), (81855594290792503154712514584521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP233
  · exact FacP29.primeP81855594290792503154712514584521

private theorem hprime_4644 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (29, 1), (47, 1), (101, 1), (1423, 1), (4213326191101, 1), (109380419052313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP0.primeP101
  · exact FacP0.primeP1423
  · exact FacP16.primeP4213326191101
  · exact FacP18.primeP109380419052313

private theorem hprime_4645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (376097, 1), (473223733230163, 1), (11737641052378961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP376097
  · exact FacP18.primeP473223733230163
  · exact FacP19.primeP11737641052378961

private theorem hprime_4646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (20963, 1), (28979, 1), (11928907, 1), (386990129, 1), (1669343537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP1.primeP20963
  · exact FacP2.primeP28979
  · exact FacP8.primeP11928907
  · exact FacP10.primeP386990129
  · exact FacP11.primeP1669343537

private theorem hprime_4647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (228147386873519, 1), (819451757345164476427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP18.primeP228147386873519
  · exact FacP23.primeP819451757345164476427

private theorem hprime_4648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3636317800231406890081119304898132527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3636317800231406890081119304898132527

private theorem hprime_4649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (331, 1), (1307, 1), (374089, 1), (7480054820930517413456381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP331
  · exact FacP0.primeP1307
  · exact FacP4.primeP374089
  · exact FacP26.primeP7480054820930517413456381

private theorem hprime_4650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (199, 1), (40490824982383895420062389079939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP199
  · exact FacP29.primeP40490824982383895420062389079939

private theorem hprime_4651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (63949, 1), (125691834872556132993764056188893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP63949
  · exact FacP29.primeP125691834872556132993764056188893

private theorem hprime_4652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (109, 1), (827, 1), (87881, 1), (1929043, 1), (18967790737004311157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP109
  · exact FacP0.primeP827
  · exact FacP3.primeP87881
  · exact FacP6.primeP1929043
  · exact FacP22.primeP18967790737004311157

private theorem hprime_4653 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (118774886991796955997788682637519241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP118774886991796955997788682637519241

private theorem hprime_4654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (7394275474750470547367578746863917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP7394275474750470547367578746863917

private theorem hprime_4655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (257, 1), (1291, 1), (10957284651083838972933913744703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP257
  · exact FacP0.primeP1291
  · exact FacP29.primeP10957284651083838972933913744703

private theorem hprime_4656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (1348441, 1), (10072351129, 1), (439106754057381791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP6.primeP1348441
  · exact FacP13.primeP10072351129
  · exact FacP21.primeP439106754057381791

private theorem hprime_4657 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (156249790940411033074042057707689539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP156249790940411033074042057707689539

private theorem hprime_4658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (653, 1), (4697097157, 1), (69716806759547892316487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP653
  · exact FacP12.primeP4697097157
  · exact FacP24.primeP69716806759547892316487

private theorem hprime_4659 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (85037, 1), (26141537, 1), (445482630699758962781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP85037
  · exact FacP8.primeP26141537
  · exact FacP23.primeP445482630699758962781

private theorem hprime_4660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (41, 1), (105886872821093733363472786909891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP0.primeP41
  · exact FacP29.primeP105886872821093733363472786909891

private theorem hprime_4661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (66962880199, 1), (2033239553572016200127989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP14.primeP66962880199
  · exact FacP25.primeP2033239553572016200127989

private theorem hprime_4662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (576920717323, 1), (796356414673, 1), (1911377911283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP576920717323
  · exact FacP15.primeP796356414673
  · exact FacP16.primeP1911377911283

private theorem hprime_4663 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (411993073, 1), (378995526337068920968754171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP411993073
  · exact FacP27.primeP378995526337068920968754171

private theorem hprime_4664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (701, 1), (30697, 1), (104729, 1), (78547098023, 1), (1106657494433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP701
  · exact FacP2.primeP30697
  · exact FacP3.primeP104729
  · exact FacP14.primeP78547098023
  · exact FacP15.primeP1106657494433

private theorem hprime_4665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (780637978787626903311266470470236413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP780637978787626903311266470470236413

private theorem hprime_4666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (14951, 1), (4032963690993397, 1), (133189263792849557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP14951
  · exact FacP19.primeP4032963690993397
  · exact FacP20.primeP133189263792849557

private theorem hprime_4667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (1021, 1), (3329, 1), (541391, 1), (3118657, 1), (3163034543258453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP1021
  · exact FacP0.primeP3329
  · exact FacP5.primeP541391
  · exact FacP7.primeP3118657
  · exact FacP19.primeP3163034543258453

private theorem hprime_4668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3435281, 1), (38983783, 1), (684746479, 1), (22767057707183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3435281
  · exact FacP9.primeP38983783
  · exact FacP11.primeP684746479
  · exact FacP17.primeP22767057707183

private theorem hprime_4669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15671, 1), (70753, 1), (7241952077069516048403841079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP15671
  · exact FacP3.primeP70753
  · exact FacP27.primeP7241952077069516048403841079

private theorem hprime_4670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (252003212743646705763032039923687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP29.primeP252003212743646705763032039923687

private theorem hprime_4671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5209, 1), (50527, 1), (38751761833, 1), (76499516579944837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5209
  · exact FacP2.primeP50527
  · exact FacP13.primeP38751761833
  · exact FacP20.primeP76499516579944837

private theorem hprime_4672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (59, 1), (569, 1), (1583, 1), (1621785281004337477808809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP59
  · exact FacP0.primeP569
  · exact FacP0.primeP1583
  · exact FacP25.primeP1621785281004337477808809

private theorem hprime_4673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (468274519, 1), (1122873937, 1), (87283627001214859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP468274519
  · exact FacP11.primeP1122873937
  · exact FacP20.primeP87283627001214859

private theorem hprime_4674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (43, 1), (51990558117161006107022052595343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP29.primeP51990558117161006107022052595343

private theorem hprime_4675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (46899091297001, 1), (12660837594877769193709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP46899091297001
  · exact FacP24.primeP12660837594877769193709

private theorem hprime_4676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (199, 1), (180263, 1), (1845211, 1), (1569587930220658530977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP199
  · exact FacP4.primeP180263
  · exact FacP6.primeP1845211
  · exact FacP23.primeP1569587930220658530977

private theorem hprime_4677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (324329, 1), (2405213039671447018082097598991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP324329
  · exact FacP28.primeP2405213039671447018082097598991

private theorem hprime_4678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (2543673962738551, 1), (646539208575512911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP19.primeP2543673962738551
  · exact FacP21.primeP646539208575512911

private theorem hprime_4679 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2308224433, 1), (67577575213641777735757703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP2308224433
  · exact FacP26.primeP67577575213641777735757703

private theorem hprime_4680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (787, 1), (10099, 1), (508033, 1), (1987707567041850121210399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP787
  · exact FacP1.primeP10099
  · exact FacP5.primeP508033
  · exact FacP25.primeP1987707567041850121210399

private theorem hprime_4681 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (2437, 1), (2493037, 1), (5227448306676180130753381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP2437
  · exact FacP6.primeP2493037
  · exact FacP26.primeP5227448306676180130753381

private theorem hprime_4682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (463, 1), (3719, 1), (19691159451014149979934346903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP463
  · exact FacP0.primeP3719
  · exact FacP27.primeP19691159451014149979934346903

private theorem hprime_4683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (34781, 1), (51631, 1), (1034163037, 1), (569891366214229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP2.primeP34781
  · exact FacP2.primeP51631
  · exact FacP11.primeP1034163037
  · exact FacP18.primeP569891366214229

private theorem hprime_4684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4513, 1), (172775367780181842777058765068449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4513
  · exact FacP29.primeP172775367780181842777058765068449

private theorem hprime_4685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (32089, 1), (429397, 1), (19384361, 1), (2141682345154091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP2.primeP32089
  · exact FacP5.primeP429397
  · exact FacP8.primeP19384361
  · exact FacP19.primeP2141682345154091

private theorem hprime_4686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (36705454157, 1), (1309133299748133585937051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP13.primeP36705454157
  · exact FacP25.primeP1309133299748133585937051

private theorem hprime_4687 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (31884177329, 1), (257397298695986701730921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP13.primeP31884177329
  · exact FacP25.primeP257397298695986701730921

private theorem hprime_4688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (347, 1), (2659, 1), (184337, 1), (2366701, 1), (2401220073671143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP347
  · exact FacP0.primeP2659
  · exact FacP4.primeP184337
  · exact FacP6.primeP2366701
  · exact FacP19.primeP2401220073671143

private theorem hprime_4689 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (2957, 1), (6858146573, 1), (15484663020071116493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP2957
  · exact FacP12.primeP6858146573
  · exact FacP22.primeP15484663020071116493

private theorem hprime_4690 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (17, 1), (9971153, 1), (379017308743762368341527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP8.primeP9971153
  · exact FacP25.primeP379017308743762368341527

private theorem hprime_4691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (162576057120354954864337871543724377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP162576057120354954864337871543724377

private theorem hprime_4692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (7681, 1), (9539, 1), (348730517, 1), (1593508523483469293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP7681
  · exact FacP1.primeP9539
  · exact FacP10.primeP348730517
  · exact FacP21.primeP1593508523483469293

private theorem hprime_4693 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2865803, 1), (3488063, 1), (10625968801585037205509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2865803
  · exact FacP7.primeP3488063
  · exact FacP24.primeP10625968801585037205509

private theorem hprime_4694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7741, 1), (76697105086850121384571948465367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7741
  · exact FacP29.primeP76697105086850121384571948465367

private theorem hprime_4695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (193, 1), (533999, 1), (1980652043, 1), (320401436810854799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP193
  · exact FacP5.primeP533999
  · exact FacP12.primeP1980652043
  · exact FacP21.primeP320401436810854799

private theorem hprime_4696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (59918394592074297016422254998025009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP59918394592074297016422254998025009

private theorem hprime_4697 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (71, 1), (140128821509, 1), (920988909874781382749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP14.primeP140128821509
  · exact FacP23.primeP920988909874781382749

private theorem hprime_4698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (443, 1), (1531991, 1), (645758326463, 1), (1776989293639507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP443
  · exact FacP6.primeP1531991
  · exact FacP15.primeP645758326463
  · exact FacP19.primeP1776989293639507

private theorem hprime_4699 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1069, 1), (10516687037, 1), (51644674693, 1), (268245826237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1069
  · exact FacP13.primeP10516687037
  · exact FacP14.primeP51644674693
  · exact FacP15.primeP268245826237

private theorem hprime_4700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27073, 1), (11786713, 1), (20887525850128166889821327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP27073
  · exact FacP8.primeP11786713
  · exact FacP26.primeP20887525850128166889821327

private theorem hprime_4701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1117, 1), (132530389, 1), (54158014500585342802522789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1117
  · exact FacP10.primeP132530389
  · exact FacP26.primeP54158014500585342802522789

private theorem hprime_4702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8402651, 1), (12894061, 1), (31904659889, 1), (225227518133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP8402651
  · exact FacP8.primeP12894061
  · exact FacP13.primeP31904659889
  · exact FacP14.primeP225227518133

private theorem hprime_4703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3629654891694206926536875774197773919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3629654891694206926536875774197773919

private theorem hprime_4704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8015720460944163087169016955105110621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8015720460944163087169016955105110621

private theorem hprime_4705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (20655915752959, 1), (106331144578404417821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP17.primeP20655915752959
  · exact FacP23.primeP106331144578404417821

private theorem hprime_4706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (113, 1), (34549, 1), (75979, 1), (659032445787289136240071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP113
  · exact FacP2.primeP34549
  · exact FacP3.primeP75979
  · exact FacP25.primeP659032445787289136240071

private theorem hprime_4707 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (43, 1), (13217732686399706224839021602797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP29.primeP13217732686399706224839021602797

private theorem hprime_4708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (349, 1), (797, 1), (4979882123, 1), (2238347545033604611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP349
  · exact FacP0.primeP797
  · exact FacP12.primeP4979882123
  · exact FacP21.primeP2238347545033604611

private theorem hprime_4709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (439, 1), (3821, 1), (177624462626669284754327352367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP439
  · exact FacP0.primeP3821
  · exact FacP28.primeP177624462626669284754327352367

private theorem hprime_4710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (3139681, 1), (4622398667, 1), (13635289056843851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP3139681
  · exact FacP12.primeP4622398667
  · exact FacP19.primeP13635289056843851

private theorem hprime_4711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (617, 1), (297487, 1), (42267774103, 1), (4360088315844277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP617
  · exact FacP4.primeP297487
  · exact FacP13.primeP42267774103
  · exact FacP19.primeP4360088315844277

private theorem hprime_4712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3641348467, 1), (213652812239159317689022439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3641348467
  · exact FacP26.primeP213652812239159317689022439

private theorem hprime_4713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (892657, 1), (89223063888677912467626663121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP892657
  · exact FacP28.primeP89223063888677912467626663121

private theorem hprime_4714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (21470680479029397637554074592293519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP21470680479029397637554074592293519

private theorem hprime_4715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (777851776990385941208062810169585743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP777851776990385941208062810169585743

private theorem hprime_4716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (777745734461191725043984767279987287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP777745734461191725043984767279987287

private theorem hprime_4717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (4019, 1), (45763, 1), (4762392528842875242575323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP4019
  · exact FacP2.primeP45763
  · exact FacP26.primeP4762392528842875242575323

private theorem hprime_4718 : ∀ q e, (q, e) ∈ [(7, 1), (17, 2), (23, 1), (277, 1), (3823181795789, 1), (54950274115421491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP277
  · exact FacP16.primeP3823181795789
  · exact FacP20.primeP54950274115421491

private theorem hprime_4719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (353, 1), (34213, 1), (1110007, 1), (28589687939917956651211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP353
  · exact FacP2.primeP34213
  · exact FacP6.primeP1110007
  · exact FacP24.primeP28589687939917956651211

private theorem hprime_4720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8009574025467048866115059327505023111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8009574025467048866115059327505023111

private theorem hprime_4721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (121514859518312357, 1), (6398017146717452969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP121514859518312357
  · exact FacP22.primeP6398017146717452969

private theorem hprime_4722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (349, 1), (6128587, 1), (221767409, 1), (1638990656565419617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP349
  · exact FacP7.primeP6128587
  · exact FacP10.primeP221767409
  · exact FacP21.primeP1638990656565419617

private theorem hprime_4723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (6669623444317878081842477514345293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP30.primeP6669623444317878081842477514345293

private theorem hprime_4724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (1319, 1), (1418659237, 1), (5687078713, 1), (313485821587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP1319
  · exact FacP11.primeP1418659237
  · exact FacP12.primeP5687078713
  · exact FacP15.primeP313485821587

private theorem hprime_4725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (185359, 1), (43200091376824987427932303612699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP185359
  · exact FacP29.primeP43200091376824987427932303612699

private theorem hprime_4726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3626880483072517934275820400563363699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3626880483072517934275820400563363699

private theorem hprime_4727 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (23, 1), (727, 1), (1361, 1), (1653525720509933123263303337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP0.primeP1361
  · exact FacP27.primeP1653525720509933123263303337

private theorem hprime_4728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (258294068108367973015978535410870997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP30.primeP258294068108367973015978535410870997

private theorem hprime_4729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2084596462538644114614459753673063561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2084596462538644114614459753673063561

private theorem hprime_4730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (250267, 1), (2801337443, 1), (48173445990291271241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP250267
  · exact FacP12.primeP2801337443
  · exact FacP22.primeP48173445990291271241

private theorem hprime_4731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (34031, 1), (5478383, 1), (804745478839, 1), (53352793682249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP34031
  · exact FacP7.primeP5478383
  · exact FacP15.primeP804745478839
  · exact FacP17.primeP53352793682249

private theorem hprime_4732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (20543, 1), (160909159, 1), (12365664351818305703473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP20543
  · exact FacP10.primeP160909159
  · exact FacP24.primeP12365664351818305703473

private theorem hprime_4733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (425932249529, 1), (18790382640150444357238969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP425932249529
  · exact FacP26.primeP18790382640150444357238969

private theorem hprime_4734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (392007263763692420267089123622034313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP392007263763692420267089123622034313

private theorem hprime_4735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (11589556361512734634169622619345447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP30.primeP11589556361512734634169622619345447

private theorem hprime_4736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17443, 1), (62791, 1), (53588527, 1), (3684700739, 1), (16763879501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP17443
  · exact FacP2.primeP62791
  · exact FacP9.primeP53588527
  · exact FacP12.primeP3684700739
  · exact FacP13.primeP16763879501

private theorem hprime_4737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10559, 1), (1160462299037, 1), (154774122997413474767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10559
  · exact FacP15.primeP1160462299037
  · exact FacP23.primeP154774122997413474767

private theorem hprime_4738 : ∀ q e, (q, e) ∈ [(5, 2), (23, 1), (389, 1), (2149681, 1), (283131226374028292602571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP389
  · exact FacP6.primeP2149681
  · exact FacP25.primeP283131226374028292602571

private theorem hprime_4739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (18127, 1), (808128733077895926771249322183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP18127
  · exact FacP28.primeP808128733077895926771249322183

private theorem hprime_4740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (173, 1), (18741419, 1), (7641143972433618096593599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP173
  · exact FacP8.primeP18741419
  · exact FacP26.primeP7641143972433618096593599

private theorem hprime_4741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (43, 1), (1297, 1), (8117, 1), (681949, 1), (88293028618638435913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP1297
  · exact FacP0.primeP8117
  · exact FacP5.primeP681949
  · exact FacP23.primeP88293028618638435913

private theorem hprime_4742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (83, 1), (376837791307, 1), (191362279129832952157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP83
  · exact FacP15.primeP376837791307
  · exact FacP23.primeP191362279129832952157

private theorem hprime_4743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (409, 1), (4831, 1), (70237, 1), (70054109, 1), (823010007900456833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP409
  · exact FacP0.primeP4831
  · exact FacP3.primeP70237
  · exact FacP9.primeP70054109
  · exact FacP21.primeP823010007900456833

private theorem hprime_4744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (10933266170010090886792635648836993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP30.primeP10933266170010090886792635648836993

private theorem hprime_4745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (478139, 1), (3293430628043, 1), (492936257605014017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP478139
  · exact FacP16.primeP3293430628043
  · exact FacP21.primeP492936257605014017

private theorem hprime_4746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (51691, 1), (153253528337244737870122662643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP2.primeP51691
  · exact FacP28.primeP153253528337244737870122662643

private theorem hprime_4747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (89231, 1), (1531721, 1), (84892609715580277966297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP89231
  · exact FacP6.primeP1531721
  · exact FacP24.primeP84892609715580277966297

private theorem hprime_4748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (28207132776127, 1), (21817051445370830138779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP17.primeP28207132776127
  · exact FacP24.primeP21817051445370830138779

private theorem hprime_4749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (853, 1), (2087, 1), (435916616915411797902770213507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP853
  · exact FacP0.primeP2087
  · exact FacP28.primeP435916616915411797902770213507

private theorem hprime_4750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (155368362859, 1), (7776852962584437879377843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP155368362859
  · exact FacP26.primeP7776852962584437879377843

private theorem hprime_4751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (10973, 1), (276937873016370348432159979603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP10973
  · exact FacP28.primeP276937873016370348432159979603

private theorem hprime_4752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (431, 1), (7681, 1), (621634023673429733427412817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP431
  · exact FacP0.primeP7681
  · exact FacP27.primeP621634023673429733427412817

private theorem hprime_4753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (51640486028860365831223265746222487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP51640486028860365831223265746222487

private theorem hprime_4754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (184087, 1), (1410364951, 1), (2987941360806224153501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP184087
  · exact FacP11.primeP1410364951
  · exact FacP24.primeP2987941360806224153501

private theorem hprime_4755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (317, 1), (1189933, 1), (31932375531230686720589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP317
  · exact FacP6.primeP1189933
  · exact FacP24.primeP31932375531230686720589

private theorem hprime_4756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (587, 1), (2969, 1), (410281, 1), (57091214079514209106951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP587
  · exact FacP0.primeP2969
  · exact FacP5.primeP410281
  · exact FacP24.primeP57091214079514209106951

private theorem hprime_4757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1129, 1), (438793, 1), (9651119, 1), (12907231, 1), (12568208433241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1129
  · exact FacP5.primeP438793
  · exact FacP8.primeP9651119
  · exact FacP8.primeP12907231
  · exact FacP16.primeP12568208433241

private theorem hprime_4758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1877, 1), (3659, 1), (8291, 1), (44711, 1), (46187, 1), (179010133, 1), (379885691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1877
  · exact FacP0.primeP3659
  · exact FacP0.primeP8291
  · exact FacP2.primeP44711
  · exact FacP2.primeP46187
  · exact FacP10.primeP179010133
  · exact FacP10.primeP379885691

private theorem hprime_4759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38611, 1), (290243, 1), (611587, 1), (303966987173799777431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP38611
  · exact FacP4.primeP290243
  · exact FacP5.primeP611587
  · exact FacP23.primeP303966987173799777431

private theorem hprime_4760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (89, 1), (197, 1), (1553, 1), (4349, 1), (14891, 1), (261389, 1), (599831, 1), (615348323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP89
  · exact FacP0.primeP197
  · exact FacP0.primeP1553
  · exact FacP0.primeP4349
  · exact FacP1.primeP14891
  · exact FacP4.primeP261389
  · exact FacP5.primeP599831
  · exact FacP11.primeP615348323

private theorem hprime_4761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (39935280557, 1), (1064043359537, 1), (28430993620027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP39935280557
  · exact FacP15.primeP1064043359537
  · exact FacP17.primeP28430993620027

private theorem hprime_4762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (185830769, 1), (2461215768953996744462201659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP185830769
  · exact FacP27.primeP2461215768953996744462201659

private theorem hprime_4763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (71, 1), (313, 1), (23346929, 1), (164195428924572246463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP0.primeP71
  · exact FacP0.primeP313
  · exact FacP8.primeP23346929
  · exact FacP23.primeP164195428924572246463

private theorem hprime_4764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (61, 1), (630535007804477, 1), (25983734724718219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP61
  · exact FacP18.primeP630535007804477
  · exact FacP20.primeP25983734724718219

private theorem hprime_4765 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (59, 1), (79, 1), (747595921, 1), (946773233528712011287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP0.primeP79
  · exact FacP11.primeP747595921
  · exact FacP23.primeP946773233528712011287

private theorem hprime_4766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (26609456063, 1), (29133603750892153005652139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP26609456063
  · exact FacP26.primeP29133603750892153005652139

private theorem hprime_4767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (577, 1), (122921609, 1), (3030599760506237699343491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP577
  · exact FacP10.primeP122921609
  · exact FacP25.primeP3030599760506237699343491

private theorem hprime_4768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (5323, 1), (305143, 1), (1004341664297, 1), (37401198686179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP0.primeP5323
  · exact FacP4.primeP305143
  · exact FacP15.primeP1004341664297
  · exact FacP17.primeP37401198686179

private theorem hprime_4769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (293207, 1), (628258752246208725833246641687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP293207
  · exact FacP28.primeP628258752246208725833246641687

private theorem hprime_4770 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (615824873, 1), (1176362495780043456404281513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP615824873
  · exact FacP27.primeP1176362495780043456404281513

private theorem hprime_4771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6226469, 1), (1652637684109, 1), (3021662631323191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP6226469
  · exact FacP15.primeP1652637684109
  · exact FacP19.primeP3021662631323191

private theorem hprime_4772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (131, 1), (619, 1), (32029, 1), (580213, 1), (11957669245103143193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP131
  · exact FacP0.primeP619
  · exact FacP2.primeP32029
  · exact FacP5.primeP580213
  · exact FacP22.primeP11957669245103143193

private theorem hprime_4773 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (82332039913, 1), (1882020706474379418908381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP82332039913
  · exact FacP25.primeP1882020706474379418908381

private theorem hprime_4774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (62723, 1), (13745521, 1), (20965223821, 1), (481533394847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP2.primeP62723
  · exact FacP8.primeP13745521
  · exact FacP13.primeP20965223821
  · exact FacP15.primeP481533394847

private theorem hprime_4775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (887, 1), (18055607, 1), (812036047705213540301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP887
  · exact FacP8.primeP18055607
  · exact FacP23.primeP812036047705213540301

private theorem hprime_4776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (116089, 1), (10701501953413, 1), (10566762972137573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP3.primeP116089
  · exact FacP16.primeP10701501953413
  · exact FacP19.primeP10566762972137573

private theorem hprime_4777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7988693778496166992381247119074210377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7988693778496166992381247119074210377

private theorem hprime_4778 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (23, 1), (4755556730159, 1), (15397998835525507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP16.primeP4755556730159
  · exact FacP20.primeP15397998835525507

private theorem hprime_4779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (15641, 1), (444953, 1), (50366977, 1), (2209255292631925763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15641
  · exact FacP5.primeP444953
  · exact FacP9.primeP50366977
  · exact FacP21.primeP2209255292631925763

private theorem hprime_4780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (61, 1), (9930337, 1), (639861700889, 1), (904766337073237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP61
  · exact FacP8.primeP9930337
  · exact FacP15.primeP639861700889
  · exact FacP18.primeP904766337073237

private theorem hprime_4781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (3769, 1), (56514564289113525534239640671029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP3769
  · exact FacP29.primeP56514564289113525534239640671029

private theorem hprime_4782 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (239, 1), (3011209, 1), (346790275155586831195421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP239
  · exact FacP7.primeP3011209
  · exact FacP25.primeP346790275155586831195421

private theorem hprime_4783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3001, 1), (1019119, 1), (4761076783, 1), (82934814732697393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3001
  · exact FacP6.primeP1019119
  · exact FacP12.primeP4761076783
  · exact FacP20.primeP82934814732697393

private theorem hprime_4784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (569, 1), (1992050834260097347254918377077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP569
  · exact FacP28.primeP1992050834260097347254918377077

private theorem hprime_4785 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (35968691050268142958358834239481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP35968691050268142958358834239481

private theorem hprime_4786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (113089, 1), (359479, 1), (557987, 1), (14290541, 1), (2387708209169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP113089
  · exact FacP4.primeP359479
  · exact FacP5.primeP557987
  · exact FacP8.primeP14290541
  · exact FacP16.primeP2387708209169

private theorem hprime_4787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3707708772934039, 1), (976405228116338737109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP3707708772934039
  · exact FacP23.primeP976405228116338737109

private theorem hprime_4788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (39748901, 1), (52374950423655234458557430611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP39748901
  · exact FacP28.primeP52374950423655234458557430611

private theorem hprime_4789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (557, 1), (967, 1), (8139493639597, 1), (2879684748569897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP557
  · exact FacP0.primeP967
  · exact FacP16.primeP8139493639597
  · exact FacP19.primeP2879684748569897

private theorem hprime_4790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (157, 1), (96847, 1), (141268843, 1), (511087324208900921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP157
  · exact FacP3.primeP96847
  · exact FacP10.primeP141268843
  · exact FacP21.primeP511087324208900921

private theorem hprime_4791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (864775973442098366456862461155459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP30.primeP864775973442098366456862461155459

private theorem hprime_4792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (498469, 1), (119407835695489501024726911971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP5.primeP498469
  · exact FacP28.primeP119407835695489501024726911971

private theorem hprime_4793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (127, 1), (39932529803, 1), (121103632667424135925451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP127
  · exact FacP13.primeP39932529803
  · exact FacP25.primeP121103632667424135925451

private theorem hprime_4794 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17729, 1), (1555120022053182493590365926289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP17729
  · exact FacP28.primeP1555120022053182493590365926289

private theorem hprime_4795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (41081, 1), (89649261199, 1), (33890930822627757157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP2.primeP41081
  · exact FacP14.primeP89649261199
  · exact FacP22.primeP33890930822627757157

private theorem hprime_4796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23506229, 1), (32912218872631369912921476473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP23506229
  · exact FacP28.primeP32912218872631369912921476473

private theorem hprime_4797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (3559, 1), (12671, 1), (38567, 1), (23410837215158390804699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP3559
  · exact FacP1.primeP12671
  · exact FacP2.primeP38567
  · exact FacP24.primeP23410837215158390804699

private theorem hprime_4798 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (40387, 1), (95200298332057, 1), (40238861936878853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP40387
  · exact FacP17.primeP95200298332057
  · exact FacP20.primeP40238861936878853

private theorem hprime_4799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5289542023, 1), (681151582099, 1), (214649483761901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP5289542023
  · exact FacP15.primeP681151582099
  · exact FacP18.primeP214649483761901

def facTablePart_11 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 202316222533, Q := 192590415360, lo := 683012, hi := 1366020, k := 37046483270965, N0 := 640249148143905725415956125275044332235, pe := [(5, 1), (7, 1), (23, 1), (1567, 1), (1328055409, 1), (12842794691, 1), (29758319182699, 1)], hprime := hprime_4400, heq := rfl },
  { C := 125067215, D := 65691648, P := 202309403249, Q := 192583923840, lo := 683144, hi := 1366285, k := 37038047795105, N0 := 640205988129043329662052954901226547295, pe := [(5, 1), (7, 1), (23, 1), (6841, 1), (21911, 1), (5305692331300775077910345069, 1)], hprime := hprime_4401, heq := rfl },
  { C := 125067215, D := 65691648, P := 68563826327, Q := 65267805120, lo := 683227, hi := 1366451, k := 12550889706215, N0 := 73532221397620376801127041101740207385, pe := [(5, 1), (7, 1), (29, 1), (77383, 1), (2128799, 1), (71517353, 1), (6149219445240559, 1)], hprime := hprime_4402, heq := rfl },
  { C := 125067215, D := 65691648, P := 202295764681, Q := 192570940800, lo := 683409, hi := 1366816, k := 37021176843385, N0 := 640119672463673439740985077697981428615, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (71, 1), (167, 1), (37573, 1), (284467, 1), (4952807, 1), (3240071146597, 1)], hprime := hprime_4403, heq := rfl },
  { C := 125067215, D := 65691648, P := 134880185543, Q := 128396184000, lo := 683426, hi := 1366848, k := 24683196191255, N0 := 284566585624449882452383859179147488745, pe := [(5, 1), (7, 1), (29, 1), (2621, 1), (106967252233081376623589258858123, 1)], hprime := hprime_4404, heq := rfl },
  { C := 125067215, D := 65691648, P := 90544081717, Q := 86191418880, lo := 683646, hi := 1367290, k := 16564293420325, N0 := 128235340852130724034953163416491834075, pe := [(5, 2), (7, 1), (21588589313, 1), (33942624303693420842476693, 1)], hprime := hprime_4405, heq := rfl },
  { C := 125067215, D := 65691648, P := 134873338051, Q := 128389665600, lo := 683727, hi := 1367450, k := 24671073719635, N0 := 284537692865829196146987000557947464365, pe := [(5, 1), (7, 1), (8129648367595119889913914301655641839, 1)], hprime := hprime_4406, heq := rfl },
  { C := 125067215, D := 65691648, P := 10791784373, Q := 10272998400, lo := 684022, hi := 1368042, k := 1973183095205, N0 := 1821688478466163888294223220546952795, pe := [(5, 1), (7, 1), (97, 1), (829, 1), (12713, 1), (50913359578519553632272373, 1)], hprime := hprime_4407, heq := rfl },
  { C := 125067215, D := 65691648, P := 6615511171, Q := 6297480000, lo := 6841517, hi := 13683030, k := 120935721235, N0 := 684563652040060137328646953675478765, pe := [(5, 1), (7, 1), (17, 1), (5689, 1), (6577, 1), (30749148546254791478383079, 1)], hprime := hprime_4408, heq := rfl },
  { C := 125067215, D := 65691648, P := 134863066813, Q := 128379888000, lo := 684179, hi := 1368355, k := 24652890012205, N0 := 284494356478244849963066122298114147795, pe := [(5, 1), (7, 1), (13, 1), (5898380461, 1), (1584994536737, 1), (66880838174057, 1)], hprime := hprime_4409, heq := rfl },
  { C := 125067215, D := 65691648, P := 134859643067, Q := 128376628800, lo := 684330, hi := 1368656, k := 24646828776395, N0 := 284479911749142516774872338790694167605, pe := [(5, 1), (7, 1), (17, 2), (13903, 1), (464251, 1), (3381401, 1), (1288628315571233059, 1)], hprime := hprime_4410, heq := rfl },
  { C := 125067215, D := 65691648, P := 202248029693, Q := 192525500160, lo := 684340, hi := 1368676, k := 36962128512365, N0 := 639817613460605291678001374702723250835, pe := [(5, 1), (7, 1), (23, 1), (1368551147, 1), (1115675587753, 1), (520548678009917, 1)], hprime := hprime_4411, heq := rfl },
  { C := 125067215, D := 65691648, P := 10275052763, Q := 9781094400, lo := 6845955, hi := 13691907, k := 187712677355, N0 := 1651410885371377626991811498064730645, pe := [(5, 1), (7, 1), (35346907, 1), (731085281, 1), (1825860700527796741, 1)], hprime := hprime_4412, heq := rfl },
  { C := 125067215, D := 65691648, P := 90533747011, Q := 86181580800, lo := 684663, hi := 1369323, k := 16537813972435, N0 := 128206068667967801330725583229090859565, pe := [(5, 1), (7, 1), (1289, 1), (43855771, 1), (331688158369, 1), (195357866606069, 1)], hprime := hprime_4413, heq := rfl },
  { C := 125067215, D := 65691648, P := 52153667183, Q := 49646520000, lo := 684735, hi := 1369467, k := 9525915214655, N0 := 42545858842364514903000399170507185345, pe := [(5, 1), (7, 1), (2957, 1), (281251, 1), (1461651547524682698306268381, 1)], hprime := hprime_4414, heq := rfl },
  { C := 125067215, D := 65691648, P := 202227571841, Q := 192506025600, lo := 684739, hi := 1369476, k := 36936822084785, N0 := 639688181423922021870414962569564859215, pe := [(5, 1), (7, 1), (23, 1), (2378837188055947, 1), (334047116642567105929, 1)], hprime := hprime_4415, heq := rfl },
  { C := 125067215, D := 65691648, P := 24423831569, Q := 23249721600, lo := 684752, hi := 1369501, k := 4460926483265, N0 := 9330720599506336308394193022331372735, pe := [(5, 1), (7, 3), (43, 1), (386993, 1), (326948610199058744595097471, 1)], hprime := hprime_4416, heq := rfl },
  { C := 125067215, D := 65691648, P := 202224162199, Q := 192502779840, lo := 684806, hi := 1369609, k := 36932604346855, N0 := 639666610690744989865282612414485675545, pe := [(5, 1), (7, 1), (23, 1), (689167, 1), (189380591, 1), (6088325464974170466277, 1)], hprime := hprime_4417, heq := rfl },
  { C := 125067215, D := 65691648, P := 202196885063, Q := 192476813760, lo := 685340, hi := 1370676, k := 36898862443415, N0 := 639494057918393438584439201807023559785, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (595087, 1), (27643279, 1), (207259617356106815693, 1)], hprime := hprime_4418, heq := rfl },
  { C := 125067215, D := 65691648, P := 8642943541, Q := 8227457280, lo := 685417, hi := 1370831, k := 1577070486565, N0 := 1168452181744408479463011774038940635, pe := [(5, 1), (7, 1), (67, 1), (1738937881, 1), (286539189774630523278043, 1)], hprime := hprime_4419, heq := rfl },
  { C := 125067215, D := 65691648, P := 202173017569, Q := 192454093440, lo := 685808, hi := 1371612, k := 36869338277905, N0 := 639343093336638525655681995532202432495, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (1399, 1), (280673, 1), (25603106053001065096662523, 1)], hprime := hprime_4420, heq := rfl },
  { C := 125067215, D := 65691648, P := 202162788643, Q := 192444356160, lo := 686008, hi := 1372014, k := 36856685064115, N0 := 639278399685615761383923415130624299085, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (27472831522581989, 1), (489935281933756847, 1)], hprime := hprime_4421, heq := rfl },
  { C := 125067215, D := 65691648, P := 6792064141, Q := 6465553920, lo := 686017, hi := 1372030, k := 1238259083005, N0 := 721591067135548024252685431502657795, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (421, 1), (9138128294597198694035447683, 1)], hprime := hprime_4422, heq := rfl },
  { C := 125067215, D := 65691648, P := 90519967403, Q := 86168463360, lo := 686023, hi := 1372044, k := 16502508041915, N0 := 128167044286741065487926256240617769285, pe := [(5, 1), (7, 1), (3661915551049744728226464464017650551, 1)], hprime := hprime_4423, heq := rfl },
  { C := 125067215, D := 65691648, P := 15308725837, Q := 14572800000, lo := 686167, hi := 1372331, k := 2790316666045, N0 := 3665773959590153041800083631187333955, pe := [(5, 1), (23, 1), (104623, 1), (304677702807068612961908669279, 1)], hprime := hprime_4424, heq := rfl },
  { C := 125067215, D := 65691648, P := 202142330791, Q := 192424881600, lo := 686410, hi := 1372817, k := 36831378636535, N0 := 639149022203368761410567797302346547465, pe := [(5, 1), (7, 1), (23, 1), (2027, 1), (285605242893583, 1), (1371470038133048593, 1)], hprime := hprime_4425, heq := rfl },
  { C := 125067215, D := 65691648, P := 25005452321, Q := 23803382400, lo := 686721, hi := 1373440, k := 4554057634385, N0 := 9780409082579669834000314656790621615, pe := [(5, 1), (7, 1), (19, 1), (53, 1), (1355933, 1), (481087152757, 1), (425400029312267, 1)], hprime := hprime_4426, heq := rfl },
  { C := 125067215, D := 65691648, P := 68543029979, Q := 65248008000, lo := 686826, hi := 1373648, k := 12481339329515, N0 := 73487620938334977881400024234713150485, pe := [(5, 1), (7, 1), (2099646312523856510897143549563232871, 1)], hprime := hprime_4427, heq := rfl },
  { C := 125067215, D := 65691648, P := 202104824729, Q := 192389178240, lo := 687148, hi := 1374294, k := 36784983519305, N0 := 638911864158181202989419693067212935095, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (12023651, 1), (13736125824697, 1), (129880133419661, 1)], hprime := hprime_4428, heq := rfl },
  { C := 125067215, D := 65691648, P := 6525728633, Q := 6212021760, lo := 687187, hi := 1374371, k := 1187677453865, N0 := 666109473413791372906008164216357335, pe := [(5, 1), (7, 2), (37, 1), (103, 1), (109, 1), (220589, 1), (29670866345631585001153, 1)], hprime := hprime_4429, heq := rfl },
  { C := 125067215, D := 65691648, P := 202094595803, Q := 192379440960, lo := 687350, hi := 1374697, k := 36772330305515, N0 := 638847192328932946651353430387587057685, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (89, 1), (15002209, 1), (20495470572429652189978573, 1)], hprime := hprime_4430, heq := rfl },
  { C := 125067215, D := 65691648, P := 134787744401, Q := 128308185600, lo := 687515, hi := 1375028, k := 24519542824385, N0 := 284176657148671364667374703031449559615, pe := [(5, 1), (7, 1), (19, 1), (37, 1), (6027334307, 1), (72417297983, 1), (26460462750023, 1)], hprime := hprime_4431, heq := rfl },
  { C := 125067215, D := 65691648, P := 90502742893, Q := 86152066560, lo := 687732, hi := 1375461, k := 16458375628765, N0 := 128118272163585226017558708103696742435, pe := [(5, 1), (7, 1), (3660522061816720743358820231534192641, 1)], hprime := hprime_4432, heq := rfl },
  { C := 125067215, D := 65691648, P := 202070728309, Q := 192356720640, lo := 687821, hi := 1375639, k := 36742806140005, N0 := 638696304123388811490519336139598826395, pe := [(5, 1), (7, 1), (23, 1), (12917, 1), (29391107027, 1), (2089877926275933407921, 1)], hprime := hprime_4433, heq := rfl },
  { C := 125067215, D := 65691648, P := 90499297991, Q := 86148787200, lo := 688075, hi := 1376147, k := 16449549146135, N0 := 128108518852737735501236079889468581865, pe := [(5, 1), (7, 2), (37, 1), (571, 1), (2583698651, 1), (9579266041292157731401, 1)], hprime := hprime_4434, heq := rfl },
  { C := 125067215, D := 65691648, P := 8669952701, Q := 8253168000, lo := 688120, hi := 1376236, k := 1575785930285, N0 := 1175766401349267713526516532865589715, pe := [(5, 1), (7, 1), (271, 1), (9908207, 1), (12510902490640536077417617, 1)], hprime := hprime_4435, heq := rfl },
  { C := 125067215, D := 65691648, P := 44401537571, Q := 42267052800, lo := 688695, hi := 1377387, k := 8063347194035, N0 := 30837815635792838565819595572844037965, pe := [(5, 1), (7, 1), (67, 1), (127, 1), (248041, 1), (417458747815901976100827971, 1)], hprime := hprime_4436, heq := rfl },
  { C := 125067215, D := 65691648, P := 134760354433, Q := 128282112000, lo := 688738, hi := 1377473, k := 24471052937905, N0 := 284061174125282484219368378049584502095, pe := [(5, 1), (7, 1), (41, 1), (263, 1), (11082361579, 1), (67915970758567443004081, 1)], hprime := hprime_4437, heq := rfl },
  { C := 125067215, D := 65691648, P := 202009354753, Q := 192298296960, lo := 689036, hi := 1378069, k := 36666886857265, N0 := 638308387712215440114006428102092905935, pe := [(5, 1), (7, 1), (23, 1), (38821, 1), (1341138349633, 1), (15229806004996782119, 1)], hprime := hprime_4438, heq := rfl },
  { C := 125067215, D := 65691648, P := 174933387631, Q := 166523716800, lo := 6893386, hi := 13786770, k := 3173829955135, N0 := 478665838781012634893076365155578556865, pe := [(5, 1), (7, 1), (23, 1), (9857, 1), (21529, 1), (37780422341, 1), (74165363706947441, 1)], hprime := hprime_4439, heq := rfl },
  { C := 125067215, D := 65691648, P := 134746659449, Q := 128269075200, lo := 689351, hi := 1378699, k := 24446807994665, N0 := 284003441414697430472723326508945477335, pe := [(5, 1), (7, 1), (8114384040419926584934952185969870781, 1)], hprime := hprime_4440, heq := rfl },
  { C := 125067215, D := 65691648, P := 8007537701, Q := 7622596800, lo := 689540, hi := 1379078, k := 1452391480085, N0 := 1002964524785239714566448861692871915, pe := [(5, 1), (7, 1), (13, 1), (23117447177641, 1), (95352986856725000693, 1)], hprime := hprime_4441, heq := rfl },
  { C := 125067215, D := 65691648, P := 201971848691, Q := 192262593600, lo := 689781, hi := 1379559, k := 36620491740035, N0 := 638071385692715613418758395578917923965, pe := [(5, 1), (7, 1), (23, 1), (479, 1), (827, 1), (1483, 1), (25169, 1), (53607462938007694522943, 1)], hprime := hprime_4442, heq := rfl },
  { C := 125067215, D := 65691648, P := 11588645039, Q := 11031552000, lo := 689810, hi := 1379617, k := 2101104095615, N0 := 2100646181306627787606397462753824385, pe := [(5, 1), (7, 1), (19, 1), (67, 1), (571, 1), (61355576669, 1), (1345755955347876493, 1)], hprime := hprime_4443, heq := rfl },
  { C := 125067215, D := 65691648, P := 134736388211, Q := 128259297600, lo := 689811, hi := 1379620, k := 24428624287235, N0 := 283960145732243996746583711394219616765, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (51253075747, 1), (222013755497299757902189, 1)], hprime := hprime_4444, heq := rfl },
  { C := 125067215, D := 65691648, P := 10786701767, Q := 10268160000, lo := 689840, hi := 1379677, k := 1955621091095, N0 := 1819972939087464029387325633959708905, pe := [(5, 1), (7, 1), (59, 1), (17157827777, 1), (51366806981633047497881, 1)], hprime := hprime_4445, heq := rfl },
  { C := 125067215, D := 65691648, P := 68525699689, Q := 65231510400, lo := 689855, hi := 1379708, k := 12423380682265, N0 := 73450464224464296219724851896533301735, pe := [(5, 1), (7, 1), (947, 1), (108045383, 1), (146076294919, 1), (140407583009359, 1)], hprime := hprime_4446, heq := rfl },
  { C := 125067215, D := 65691648, P := 201958210123, Q := 192249610560, lo := 690052, hi := 1380101, k := 36603620788315, N0 := 637985214051057475860059815340557694885, pe := [(5, 1), (7, 1), (23, 1), (15437353, 1), (1372322778719, 1), (37409820643590151, 1)], hprime := hprime_4447, heq := rfl },
  { C := 125067215, D := 65691648, P := 90478628579, Q := 86129111040, lo := 690140, hi := 1380276, k := 16396590250355, N0 := 128050006784138534047556480496191932045, pe := [(5, 1), (7, 1), (29, 1), (3091057, 1), (40813754696811034114671954379, 1)], hprime := hprime_4448, heq := rfl },
  { C := 125067215, D := 65691648, P := 13185935681, Q := 12552057168, lo := 690152, hi := 1380301, k := 2389520467313, N0 := 2719627934781843046886929004968753807, pe := [(7, 1), (17, 1), (23, 1), (24023, 1), (80990087, 1), (510711443526307390111, 1)], hprime := hprime_4449, heq := rfl },
  { C := 125067215, D := 65691648, P := 201947981197, Q := 192239873280, lo := 690256, hi := 1380509, k := 36590967574525, N0 := 637920589138624411579432035763129167875, pe := [(5, 3), (7, 1), (13, 1), (17, 1), (23, 1), (1289717431, 1), (111210011882686224852013, 1)], hprime := hprime_4450, heq := rfl },
  { C := 125067215, D := 65691648, P := 201941161913, Q := 192233381760, lo := 690392, hi := 1380780, k := 36582532098665, N0 := 637877507682150244386821209188339504535, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (1147181587, 1), (7120942949569884473017033, 1)], hprime := hprime_4451, heq := rfl },
  { C := 125067215, D := 65691648, P := 22847505061, Q := 21749172480, lo := 690543, hi := 1381084, k := 4138017218965, N0 := 8165168500138805410149493422559600235, pe := [(5, 1), (7, 1), (151, 1), (1544970387916519472119109446085071, 1)], hprime := hprime_4452, heq := rfl },
  { C := 125067215, D := 65691648, P := 134719269481, Q := 128243001600, lo := 690580, hi := 1381158, k := 24398318108185, N0 := 283887993595746095934149445328254435815, pe := [(5, 1), (7, 1), (275645340549373, 1), (29425803153941545162033, 1)], hprime := hprime_4453, heq := rfl },
  { C := 125067215, D := 65691648, P := 50182901159, Q := 47770430400, lo := 6906723, hi := 13813443, k := 908714196215, N0 := 39391140121864574273210964289003307785, pe := [(5, 1), (7, 1), (199, 1), (3407, 1), (5171, 1), (35279, 1), (4360457, 1), (2086807959189839, 1)], hprime := hprime_4454, heq := rfl },
  { C := 125067215, D := 65691648, P := 134708998243, Q := 128233224000, lo := 691043, hi := 1382083, k := 24380134400755, N0 := 283844706714402048685367941163822079245, pe := [(5, 1), (7, 1), (43, 1), (2053, 1), (91866114968096942222262191837833, 1)], hprime := hprime_4455, heq := rfl },
  { C := 125067215, D := 65691648, P := 10785572299, Q := 10267084800, lo := 691147, hi := 1382291, k := 1951718423515, N0 := 1819591817865677902548856856060904485, pe := [(5, 1), (7, 2), (151, 1), (163, 1), (12923, 1), (19391, 1), (24989, 1), (10568027, 1), (4559707639, 1)], hprime := hprime_4456, heq := rfl },
  { C := 125067215, D := 65691648, P := 174926568347, Q := 166517225280, lo := 6911487, hi := 13822971, k := 3165394479275, N0 := 478628520455186012988606648948379703125, pe := [(5, 6), (7, 1), (23, 3), (359664024576217929425857125629, 1)], hprime := hprime_4457, heq := rfl },
  { C := 125067215, D := 65691648, P := 201900246209, Q := 192194432640, lo := 691208, hi := 1382413, k := 36531919243505, N0 := 637619049493789552338325494550334682895, pe := [(5, 1), (7, 1), (23, 1), (106374187, 1), (126149572061, 1), (59026001934654077, 1)], hprime := hprime_4458, heq := rfl },
  { C := 125067215, D := 65691648, P := 256170049, Q := 243855360, lo := 691242, hi := 1382482, k := 46349223025, N0 := 1026465339322838991369483476466575, pe := [(5, 2), (7, 1), (5865516224701937093539905579809, 1)], hprime := hprime_4459, heq := rfl },
  { C := 125067215, D := 65691648, P := 201890017283, Q := 192184695360, lo := 691412, hi := 1382822, k := 36519266029715, N0 := 637554443129864819801336185036565573485, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (43, 1), (1699, 1), (4759, 1), (21422587, 1), (6254938161617316701, 1)], hprime := hprime_4460, heq := rfl },
  { C := 125067215, D := 65691648, P := 1503700789, Q := 1431414400, lo := 691564, hi := 1383125, k := 271940329765, N0 := 35367995068397468646295229859094235, pe := [(5, 1), (13, 1), (19, 1), (190812673, 1), (150084647087153970501337, 1)], hprime := hprime_4461, heq := rfl },
  { C := 125067215, D := 65691648, P := 201869559431, Q := 192165220800, lo := 691822, hi := 1383641, k := 36493959602135, N0 := 637425240221813883297519108983905869865, pe := [(5, 1), (7, 1), (23, 1), (1721, 1), (6131311, 1), (133837051, 1), (560689988299979753, 1)], hprime := hprime_4462, heq := rfl },
  { C := 125067215, D := 65691648, P := 201866149789, Q := 192161975040, lo := 691890, hi := 1383777, k := 36489741864205, N0 := 637403707676742240176348314842243134195, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (41, 1), (6733, 1), (538801, 1), (280184586208005658577257, 1)], hprime := hprime_4463, heq := rfl },
  { C := 125067215, D := 65691648, P := 18437942351, Q := 17551564800, lo := 6920478, hi := 13840953, k := 333211458335, N0 := 5317554214684667210317252478081213665, pe := [(5, 1), (7, 1), (179, 1), (146407, 1), (647710577, 1), (8950514909677595999, 1)], hprime := hprime_4464, heq := rfl },
  { C := 125067215, D := 65691648, P := 52129207321, Q := 49623235200, lo := 692185, hi := 1384368, k := 9418964138185, N0 := 42505959856099410556197189123179349815, pe := [(5, 1), (7, 1), (271, 1), (293, 1), (485689, 1), (31491011068306652943730127, 1)], hprime := hprime_4465, heq := rfl },
  { C := 125067215, D := 65691648, P := 90457959167, Q := 86109434880, lo := 692218, hi := 1384432, k := 16343631354575, N0 := 127991508080943461126887458060787819825, pe := [(5, 2), (7, 1), (19, 1), (167, 1), (1543, 1), (3469, 1), (24432493, 1), (39479513, 1), (44644014421, 1)], hprime := hprime_4466, heq := rfl },
  { C := 125067215, D := 65691648, P := 201849101579, Q := 192145746240, lo := 692232, hi := 1384461, k := 36468653174555, N0 := 637296050406827651553917423564417519845, pe := [(5, 1), (7, 1), (23, 1), (11287, 1), (21141843301, 1), (3317599615082806066267, 1)], hprime := hprime_4467, heq := rfl },
  { C := 125067215, D := 65691648, P := 18386490959, Q := 17502609600, lo := 692639, hi := 1385276, k := 3319984432415, N0 := 5287925041650749113344338160979663585, pe := [(5, 1), (7, 2), (487, 1), (5238029, 1), (8461012684144258920682471, 1)], hprime := hprime_4468, heq := rfl },
  { C := 125067215, D := 65691648, P := 201828643727, Q := 192126271680, lo := 692642, hi := 1385281, k := 36443346746975, N0 := 637166873684906124570531128778100523425, pe := [(5, 2), (7, 1), (23, 1), (47287, 1), (326288959, 1), (10259900841583694863649, 1)], hprime := hprime_4469, heq := rfl },
  { C := 125067215, D := 65691648, P := 15303623141, Q := 14567942400, lo := 692771, hi := 1385540, k := 2762795728085, N0 := 3663330568486412777992532424070447915, pe := [(5, 1), (23, 1), (281, 1), (113363161642779290669736420364241, 1)], hprime := hprime_4470, heq := rfl },
  { C := 125067215, D := 65691648, P := 201804776233, Q := 192103551360, lo := 693122, hi := 1386241, k := 36413822581465, N0 := 637016184057510011606297125799877821735, pe := [(5, 1), (7, 1), (23, 1), (1277, 1), (619674590638491818077401057213751, 1)], hprime := hprime_4471, heq := rfl },
  { C := 125067215, D := 65691648, P := 201797956949, Q := 192097059840, lo := 693259, hi := 1386515, k := 36405387105605, N0 := 636973133151520155520855544035821316795, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (877, 1), (40637, 1), (56859403, 1), (348438889, 1), (38643556417, 1)], hprime := hprime_4472, heq := rfl },
  { C := 125067215, D := 65691648, P := 90447624461, Q := 86099596800, lo := 693262, hi := 1386520, k := 16317151906685, N0 := 127962263741372472866431913202287965315, pe := [(5, 1), (7, 1), (3656064678324927796183768948636799009, 1)], hprime := hprime_4473, heq := rfl },
  { C := 125067215, D := 65691648, P := 201784318381, Q := 192084076800, lo := 693534, hi := 1387064, k := 36388516153885, N0 := 636887035703895344936710844052098758115, pe := [(5, 1), (7, 1), (23, 1), (469411, 1), (269162821, 1), (6261785612635455858953, 1)], hprime := hprime_4474, heq := rfl },
  { C := 125067215, D := 65691648, P := 13005628081, Q := 12380417280, lo := 693731, hi := 1387459, k := 2344685290465, N0 := 2645758774001240040798421601887304735, pe := [(5, 1), (7, 1), (17, 1), (7477, 1), (594710900318678129074466257169, 1)], hprime := hprime_4475, heq := rfl },
  { C := 125067215, D := 65691648, P := 10783313363, Q := 10264934400, lo := 693777, hi := 1387551, k := 1943913088355, N0 := 1818829695150751052055867927182719645, pe := [(5, 1), (7, 1), (102103, 1), (123668729, 1), (4115528292573520608481, 1)], hprime := hprime_4476, heq := rfl },
  { C := 125067215, D := 65691648, P := 134643947069, Q := 128171299200, lo := 693987, hi := 1387971, k := 24264970920365, N0 := 283570633108883990016745297647889751635, pe := [(5, 1), (7, 1), (191, 1), (197, 1), (523, 1), (1901, 1), (15401, 1), (940241, 1), (14956215130360501, 1)], hprime := hprime_4477, heq := rfl },
  { C := 125067215, D := 65691648, P := 201753631603, Q := 192054864960, lo := 694152, hi := 1388301, k := 36350556512515, N0 := 636693337722969666357735278867626450685, pe := [(5, 1), (7, 1), (23, 1), (243893570494897, 1), (3242903858815119945161, 1)], hprime := hprime_4478, heq := rfl },
  { C := 125067215, D := 65691648, P := 34515356401, Q := 32856122880, lo := 694240, hi := 1388477, k := 6217949919265, N0 := 18634266750451004059985831084216403935, pe := [(5, 1), (7, 1), (29, 1), (16523606654713, 1), (1111069991050943585633, 1)], hprime := hprime_4479, heq := rfl },
  { C := 125067215, D := 65691648, P := 134637099577, Q := 128164780800, lo := 694299, hi := 1388595, k := 24252848448745, N0 := 283541790956642275956157576990877375255, pe := [(5, 1), (7, 1), (1657, 1), (9043, 1), (6773423, 1), (20568871, 1), (3880568392542671, 1)], hprime := hprime_4480, heq := rfl },
  { C := 125067215, D := 65691648, P := 52122218789, Q := 49616582400, lo := 694345, hi := 1388687, k := 9388406687765, N0 := 42494563583585163561664277001554016235, pe := [(5, 1), (7, 3), (53, 1), (203457558338401, 1), (2297838761560028293, 1)], hprime := hprime_4481, heq := rfl },
  { C := 125067215, D := 65691648, P := 14290784561, Q := 13603793280, lo := 694366, hi := 1388730, k := 2574019783265, N0 := 3194476722315202340313290742351467935, pe := [(5, 1), (7, 2), (19, 1), (2087, 1), (41742511, 1), (7877329704316176840361, 1)], hprime := hprime_4482, heq := rfl },
  { C := 125067215, D := 65691648, P := 44387475883, Q := 42253666560, lo := 694695, hi := 1389388, k := 7991171305915, N0 := 30818286057214437877813461294750281285, pe := [(5, 1), (7, 1), (1035006919, 1), (75713085431, 1), (11236375388989559, 1)], hprime := hprime_4483, heq := rfl },
  { C := 125067215, D := 65691648, P := 6790765343, Q := 6464317440, lo := 694733, hi := 1389463, k := 1222489952495, N0 := 721315110899709702642271364519276305, pe := [(5, 1), (7, 1), (23, 1), (896043616024484102661206663999101, 1)], hprime := hprime_4484, heq := rfl },
  { C := 125067215, D := 65691648, P := 134626828339, Q := 128155003200, lo := 694767, hi := 1389530, k := 24234664741315, N0 := 283498530478626388139450405677325530685, pe := [(5, 1), (7, 1), (17, 1), (733, 1), (17789, 1), (10899149, 1), (3352630925995376731571, 1)], hprime := hprime_4485, heq := rfl },
  { C := 125067215, D := 65691648, P := 28481763929, Q := 27112579200, lo := 694989, hi := 1389974, k := 5125469555465, N0 := 12688823252740499673315879965395596535, pe := [(5, 1), (7, 1), (17, 1), (149855702651, 1), (142308587452398235654103, 1)], hprime := hprime_4486, heq := rfl },
  { C := 125067215, D := 65691648, P := 90430399951, Q := 86083200000, lo := 695009, hi := 1390016, k := 16273019493535, N0 := 127913530600645341617345214525828506465, pe := [(5, 1), (7, 1), (41719, 1), (32602013, 1), (226548540893, 1), (11860660268869, 1)], hprime := hprime_4487, heq := rfl },
  { C := 125067215, D := 65691648, P := 201675209837, Q := 191980212480, lo := 695739, hi := 1391475, k := 36253548540125, N0 := 636198465611932136426999494313059946275, pe := [(5, 2), (7, 1), (23, 1), (5639, 1), (16756591, 1), (1672780544231923631441059, 1)], hprime := hprime_4488, heq := rfl },
  { C := 125067215, D := 65691648, P := 10781619161, Q := 10263321600, lo := 695763, hi := 1391523, k := 1938059086985, N0 := 1818258207877120641972081279078577015, pe := [(5, 1), (7, 2), (17, 1), (7759, 1), (124183, 1), (504857, 1), (897437617190344379, 1)], hprime := hprime_4489, heq := rfl },
  { C := 125067215, D := 65691648, P := 68491039109, Q := 65198515200, lo := 696001, hi := 1391998, k := 12307463387765, N0 := 73376178984542435000276348268380964235, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (193, 1), (2371, 1), (5153, 1), (21562117463, 1), (8786098763441, 1)], hprime := hprime_4490, heq := rfl },
  { C := 125067215, D := 65691648, P := 2136118181, Q := 2033430000, lo := 696131, hi := 1392259, k := 383776744085, N0 := 71373687470215857399967041554455915, pe := [(5, 1), (7, 1), (23, 1), (7882423, 1), (4919247227, 1), (2286566666108843, 1)], hprime := hprime_4491, heq := rfl },
  { C := 125067215, D := 65691648, P := 10448756233, Q := 9946460160, lo := 696188, hi := 1392373, k := 1877078286265, N0 := 1707720439940414002245592656462372935, pe := [(5, 1), (7, 1), (13, 1), (3753231736132778026913390453763457, 1)], hprime := hprime_4492, heq := rfl },
  { C := 125067215, D := 65691648, P := 134592590879, Q := 128122411200, lo := 696332, hi := 1392660, k := 24174052383215, N0 := 283354352721578017126604718455864288785, pe := [(5, 1), (7, 1), (19, 1), (221138631269, 1), (1926831004446139557052741, 1)], hprime := hprime_4493, heq := rfl },
  { C := 125067215, D := 65691648, P := 201641113417, Q := 191947754880, lo := 696432, hi := 1392860, k := 36211371160825, N0 := 635983363834404411535637809546443213575, pe := [(5, 2), (7, 1), (23, 1), (158008289151404822741773368831414463, 1)], hprime := hprime_4494, heq := rfl },
  { C := 125067215, D := 65691648, P := 29317034543, Q := 27907696320, lo := 696552, hi := 1393102, k := 5263936862975, N0 := 13443973851348472715400492841113863425, pe := [(5, 2), (7, 1), (41, 1), (191, 1), (883, 1), (508033, 1), (20484062351, 1), (1067587967549, 1)], hprime := hprime_4495, heq := rfl },
  { C := 125067215, D := 65691648, P := 201634294133, Q := 191941263360, lo := 696570, hi := 1393138, k := 36202935684965, N0 := 635940347843253768144103936137510318235, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (89, 1), (101, 1), (31769, 1), (211339, 1), (165690968011862990087, 1)], hprime := hprime_4496, heq := rfl },
  { C := 125067215, D := 65691648, P := 24561944989, Q := 23381164800, lo := 6965973, hi := 13931943, k := 440985745165, N0 := 9436534438315567768603203705182062835, pe := [(5, 1), (7, 2), (163, 1), (3894343760569, 1), (60677063626143494389, 1)], hprime := hprime_4497, heq := rfl },
  { C := 125067215, D := 65691648, P := 201610426639, Q := 191918543040, lo := 697056, hi := 1394110, k := 36173411519455, N0 := 635789803330658132938923846010270118945, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (8142278329136942216032834039959917, 1)], hprime := hprime_4498, heq := rfl },
  { C := 125067215, D := 65691648, P := 90409730539, Q := 86063523840, lo := 697119, hi := 1394236, k := 16220060597755, N0 := 127855063083393235273700871658793648645, pe := [(5, 1), (7, 1), (109, 1), (659, 1), (50855505316404670197587142701537, 1)], hprime := hprime_4499, heq := rfl },
  { C := 125067215, D := 65691648, P := 201600197713, Q := 191908805760, lo := 697265, hi := 1394527, k := 36160758305665, N0 := 635725289709275059120126886814798097535, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (29, 1), (37, 1), (10276627, 1), (4212834234882553368912641, 1)], hprime := hprime_4500, heq := rfl },
  { C := 125067215, D := 65691648, P := 201593378429, Q := 191902314240, lo := 697404, hi := 1394805, k := 36152322829805, N0 := 635682282446834218902069940494646104595, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (9787, 1), (8174793668567, 1), (759231968169481727, 1)], hprime := hprime_4501, heq := rfl },
  { C := 125067215, D := 65691648, P := 201589968787, Q := 191899068480, lo := 697474, hi := 1394944, k := 36148105091875, N0 := 635660779361158161491383775277618914525, pe := [(5, 2), (7, 1), (23, 2), (2437, 1), (2817579417684972842462942301671, 1)], hprime := hprime_4502, heq := rfl },
  { C := 125067215, D := 65691648, P := 174902700853, Q := 166494504960, lo := 6975607, hi := 13951211, k := 3135870313765, N0 := 478497917771224452988151109027208649435, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (39541, 1), (56131, 1), (573757, 1), (22054223, 1), (729820380983, 1)], hprime := hprime_4503, heq := rfl },
  { C := 125067215, D := 65691648, P := 134565200911, Q := 128096337600, lo := 697589, hi := 1395175, k := 24125562496735, N0 := 283239036919267479748402501529575807265, pe := [(5, 1), (7, 1), (47, 1), (172181785361256826594773557160836357, 1)], hprime := hprime_4504, heq := rfl },
  { C := 125067215, D := 65691648, P := 10779924959, Q := 10261708800, lo := 697761, hi := 1395520, k := 1932205085615, N0 := 1817686810399974284276256101164002385, pe := [(5, 1), (7, 1), (709, 1), (73249518855529892576113483826879, 1)], hprime := hprime_4505, heq := rfl },
  { C := 125067215, D := 65691648, P := 201542233799, Q := 191853627840, lo := 698449, hi := 1396896, k := 36089056760855, N0 := 635359774349798746625739018252654701545, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (167570512271, 1), (14582222329127959933993, 1)], hprime := hprime_4506, heq := rfl },
  { C := 125067215, D := 65691648, P := 201532004873, Q := 191843890560, lo := 698659, hi := 1397315, k := 36076403547065, N0 := 635295282550190180740634376779134936135, pe := [(5, 1), (7, 1), (23, 1), (789186686397751777317558232023770107, 1)], hprime := hprime_4507, heq := rfl },
  { C := 125067215, D := 65691648, P := 134541234689, Q := 128073523200, lo := 698694, hi := 1397384, k := 24083133846065, N0 := 283138154844672542461696429422840425935, pe := [(5, 1), (7, 1), (126381062861, 1), (64010077015162032427609081, 1)], hprime := hprime_4508, heq := rfl },
  { C := 125067215, D := 65691648, P := 201528595231, Q := 191840644800, lo := 698729, hi := 1397455, k := 36072185809135, N0 := 635273786011046475710055906878693422865, pe := [(5, 1), (7, 1), (23, 1), (461, 1), (205019, 1), (3228457, 1), (216246523, 1), (11959854018257, 1)], hprime := hprime_4509, heq := rfl },
  { C := 125067215, D := 65691648, P := 84670523807, Q := 80600110080, lo := 6989127, hi := 13978250, k := 1515140536175, N0 := 112137666184739531975658698853265582225, pe := [(5, 2), (7, 1), (4770263, 1), (10445179319, 1), (12860422620871886191, 1)], hprime := hprime_4510, heq := rfl },
  { C := 125067215, D := 65691648, P := 68473708819, Q := 65182017600, lo := 699117, hi := 1398231, k := 12249504740515, N0 := 73339050458491255442503016978408475485, pe := [(5, 1), (7, 1), (137, 1), (2906846599, 1), (1044627464707, 1), (5036897553131, 1)], hprime := hprime_4511, heq := rfl },
  { C := 125067215, D := 65691648, P := 44376929617, Q := 42243626880, lo := 699267, hi := 1398531, k := 7937039389825, N0 := 30803642932841049002519649183386184575, pe := [(5, 2), (7, 1), (13, 1), (14285057, 1), (90434501, 1), (10481044268939330609, 1)], hprime := hprime_4512, heq := rfl },
  { C := 125067215, D := 65691648, P := 134524115959, Q := 128057227200, lo := 699485, hi := 1398967, k := 24052827667015, N0 := 283066107221348606067889730891610604985, pe := [(5, 1), (7, 1), (31, 1), (260890421402164613887455973171991341, 1)], hprime := hprime_4513, heq := rfl },
  { C := 125067215, D := 65691648, P := 201491089169, Q := 191804941440, lo := 699498, hi := 1398994, k := 36025790691905, N0 := 635037348084417679100754287467984258495, pe := [(5, 1), (7, 1), (23, 1), (17396077951908853, 1), (45347363531775772903, 1)], hprime := hprime_4514, heq := rfl },
  { C := 125067215, D := 65691648, P := 68470242761, Q := 65178718080, lo := 699744, hi := 1399484, k := 12237913011065, N0 := 73331625880793799615104424362342272135, pe := [(5, 1), (7, 1), (17, 1), (269, 1), (264928743602603, 1), (1729390179594460819, 1)], hprime := hprime_4515, heq := rfl },
  { C := 125067215, D := 65691648, P := 134513844721, Q := 128047449600, lo := 699961, hi := 1399919, k := 24034643959585, N0 := 283022883047908937470284767248019464415, pe := [(5, 1), (7, 1), (163, 1), (20219, 1), (1785793, 1), (136763611, 1), (10046263254184799, 1)], hprime := hprime_4516, heq := rfl },
  { C := 125067215, D := 65691648, P := 201460402391, Q := 191775729600, lo := 700130, hi := 1400256, k := 35987831050535, N0 := 634843931604383152866409620896696053465, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (59, 1), (67, 1), (6709, 1), (238943, 1), (9573016811588465380891, 1)], hprime := hprime_4517, heq := rfl },
  { C := 125067215, D := 65691648, P := 201456992749, Q := 191772483840, lo := 700200, hi := 1400397, k := 35983613312605, N0 := 634822442702860525612623462198937829795, pe := [(5, 1), (7, 1), (23, 1), (826811, 1), (48092820424549, 1), (19832154558153121, 1)], hprime := hprime_4518, heq := rfl },
  { C := 125067215, D := 65691648, P := 174892471927, Q := 166484767680, lo := 7003458, hi := 14006913, k := 3123217099975, N0 := 478441950647827411399950385634337690425, pe := [(5, 2), (7, 1), (23, 1), (349039, 1), (340556686726532605274510967823, 1)], hprime := hprime_4519, heq := rfl },
  { C := 125067215, D := 65691648, P := 201446763823, Q := 191762746560, lo := 700411, hi := 1400818, k := 35970960098815, N0 := 634757978180470094644634217877858384385, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (111857741, 1), (7238873623, 1), (23751519127440239, 1)], hprime := hprime_4520, heq := rfl },
  { C := 125067215, D := 65691648, P := 134503573483, Q := 128037672000, lo := 700437, hi := 1400871, k := 24016460252155, N0 := 282979662174885288801689095210788387845, pe := [(5, 1), (7, 1), (149, 1), (26729, 1), (129593, 1), (15665225697672794848524539, 1)], hprime := hprime_4521, heq := rfl },
  { C := 125067215, D := 65691648, P := 13178207377, Q := 12544700112, lo := 700538, hi := 1401074, k := 2352712284097, N0 := 2716440851616001078618212916574259263, pe := [(7, 1), (17, 1), (23, 1), (2459, 1), (8389, 1), (14126221, 1), (3405890930848871869, 1)], hprime := hprime_4522, heq := rfl },
  { C := 125067215, D := 65691648, P := 134500149737, Q := 128034412800, lo := 700596, hi := 1401189, k := 24010399016345, N0 := 282965255950636521451937047110902487655, pe := [(5, 1), (7, 1), (23, 1), (55619, 1), (6319956035190988768013099038409, 1)], hprime := hprime_4523, heq := rfl },
  { C := 125067215, D := 65691648, P := 201419486687, Q := 191736780480, lo := 700973, hi := 1401943, k := 35937218195375, N0 := 634586088790063584548037266017744851025, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (79633, 1), (27885166170240040772295168367, 1)], hprime := hprime_4524, heq := rfl },
  { C := 125067215, D := 65691648, P := 10777101289, Q := 10259020800, lo := 701119, hi := 1402235, k := 1922448416665, N0 := 1816734680819139360089795182838751335, pe := [(5, 1), (7, 1), (79, 1), (193, 1), (193451, 1), (477497, 1), (36855086576518366609, 1)], hprime := hprime_4525, heq := rfl },
  { C := 125067215, D := 65691648, P := 8148901577, Q := 7757164800, lo := 701181, hi := 1402359, k := 1453494682745, N0 := 1038689454340301756646817760898661255, pe := [(5, 1), (7, 1), (173, 1), (953, 1), (2370847, 1), (677460923, 1), (112070393427637, 1)], hprime := hprime_4526, heq := rfl },
  { C := 125067215, D := 65691648, P := 68459844587, Q := 65168819520, lo := 701631, hi := 1403259, k := 12203137822715, N0 := 73309354402726992301220793798000250885, pe := [(5, 1), (7, 2), (3403791405613, 1), (87908399501678711991221, 1)], hprime := hprime_4527, heq := rfl },
  { C := 125067215, D := 65691648, P := 201385390267, Q := 191704322880, lo := 701678, hi := 1403353, k := 35895040816075, N0 := 634371259784717208827829552775531318325, pe := [(5, 2), (7, 1), (23, 1), (2789, 1), (20051, 1), (1494313939, 1), (1886041373492454193, 1)], hprime := hprime_4528, heq := rfl },
  { C := 125067215, D := 65691648, P := 7252666423, Q := 6904013760, lo := 701759, hi := 1403516, k := 1292569531015, N0 := 822778592062811181453552320653176185, pe := [(5, 1), (7, 1), (47, 1), (409391, 1), (815184439, 1), (1498728303793481797, 1)], hprime := hprime_4529, heq := rfl },
  { C := 125067215, D := 65691648, P := 13177241339, Q := 12543780480, lo := 701860, hi := 1403716, k := 2348111261195, N0 := 2716042597601834437949651613349679605, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (30011, 1), (1775629, 1), (13897755997, 1), (267987413131, 1)], hprime := hprime_4530, heq := rfl },
  { C := 125067215, D := 65691648, P := 134472759769, Q := 128008339200, lo := 701871, hi := 1403739, k := 23961909129865, N0 := 282850019358310462369957828737255542135, pe := [(5, 1), (7, 1), (59, 1), (136973374991917899452764081712956679, 1)], hprime := hprime_4531, heq := rfl },
  { C := 125067215, D := 65691648, P := 24994546403, Q := 23793000000, lo := 702013, hi := 1404023, k := 4452916522355, N0 := 9771879346501736515574529117643477645, pe := [(5, 1), (7, 2), (313, 1), (479, 1), (266030947210682981787858638623, 1)], hprime := hprime_4532, heq := rfl },
  { C := 125067215, D := 65691648, P := 52097758927, Q := 49593297600, lo := 702017, hi := 1404030, k := 9281455611295, N0 := 42454688662250538946737102197504516705, pe := [(5, 1), (7, 2), (17, 1), (223, 1), (8585989, 1), (5323723163402428407999191, 1)], hprime := hprime_4533, heq := rfl },
  { C := 125067215, D := 65691648, P := 8588544413, Q := 8175672960, lo := 702119, hi := 1404235, k := 1529865156365, N0 := 1153789834628330594512119051800430835, pe := [(5, 1), (7, 2), (13, 1), (149827, 1), (785357108941, 1), (3078647804431013, 1)], hprime := hprime_4534, heq := rfl },
  { C := 125067215, D := 65691648, P := 44369898773, Q := 42236933760, lo := 702350, hi := 1404697, k := 7900951445765, N0 := 30793882783049461962186054726860701435, pe := [(5, 1), (7, 1), (653951, 1), (1345399307246019610564358785591, 1)], hprime := hprime_4535, heq := rfl },
  { C := 125067215, D := 65691648, P := 90354612107, Q := 86011054080, lo := 702814, hi := 1405624, k := 16078836875675, N0 := 127699215046030024518701000251855322725, pe := [(5, 2), (7, 4), (4513, 1), (471401245293337040280417173293, 1)], hprime := hprime_4536, heq := rfl },
  { C := 125067215, D := 65691648, P := 134452217293, Q := 127988784000, lo := 702830, hi := 1405658, k := 23925541715005, N0 := 282763607316007344393850109120033964995, pe := [(5, 1), (7, 1), (17, 1), (109, 1), (2028950503, 1), (2148862353472951491475523, 1)], hprime := hprime_4537, heq := rfl },
  { C := 125067215, D := 65691648, P := 201327426353, Q := 191649144960, lo := 702880, hi := 1405757, k := 35823339271265, N0 := 634006133943915862949849555550235691935, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (1613, 1), (25269989, 1), (20934204290599952288297, 1)], hprime := hprime_4538, heq := rfl },
  { C := 125067215, D := 65691648, P := 68452912471, Q := 65162220480, lo := 702895, hi := 1405788, k := 12179954363815, N0 := 73294508629870420898891829491652727385, pe := [(5, 1), (7, 1), (494381231715964237, 1), (4235858247951113503, 1)], hprime := hprime_4539, heq := rfl },
  { C := 125067215, D := 65691648, P := 15295969097, Q := 14560656000, lo := 702928, hi := 1405853, k := 2721514321145, N0 := 3659667009172979620793368356650158855, pe := [(5, 1), (23, 1), (31823191384112866267768420492610077, 1)], hprime := hprime_4540, heq := rfl },
  { C := 125067215, D := 65691648, P := 134448793547, Q := 127985524800, lo := 702991, hi := 1405978, k := 23919480479195, N0 := 282749206592451943592446880364081504805, pe := [(5, 1), (7, 1), (5262606008801, 1), (1535085230829375432812023, 1)], hprime := hprime_4541, heq := rfl },
  { C := 125067215, D := 65691648, P := 201306968501, Q := 191629670400, lo := 703306, hi := 1406608, k := 35798032843685, N0 := 633877291095144307351955721909788212315, pe := [(5, 1), (7, 1), (23, 1), (41, 2), (14580362135021, 1), (32127230464544338283, 1)], hprime := hprime_4542, heq := rfl },
  { C := 125067215, D := 65691648, P := 122164392899, Q := 116291515200, lo := 7035178, hi := 14070353, k := 2171766392915, N0 := 233440552299381894217612099109747079085, pe := [(5, 1), (7, 1), (2539571, 1), (2626321558127977343053071327061, 1)], hprime := hprime_4543, heq := rfl },
  { C := 125067215, D := 65691648, P := 90347722303, Q := 86004495360, lo := 703532, hi := 1407062, k := 16061183910415, N0 := 127679740724061687440831304804924300785, pe := [(5, 1), (7, 1), (83, 1), (101, 1), (311, 1), (2687, 1), (520746579670535222483660221, 1)], hprime := hprime_4544, heq := rfl },
  { C := 125067215, D := 65691648, P := 201272872081, Q := 191597212800, lo := 704016, hi := 1408029, k := 35755855464385, N0 := 633662582109557725267055756138312087615, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (283, 1), (41621, 1), (661670637270515763525191201, 1)], hprime := hprime_4545, heq := rfl },
  { C := 125067215, D := 65691648, P := 201266052797, Q := 191590721280, lo := 704158, hi := 1408313, k := 35747419988525, N0 := 633619644676795310436814226528407313875, pe := [(5, 3), (7, 1), (23, 1), (593, 1), (53093096031489138117525518337407, 1)], hprime := hprime_4546, heq := rfl },
  { C := 125067215, D := 65691648, P := 201255823871, Q := 191580984000, lo := 704372, hi := 1408740, k := 35734766774735, N0 := 633555241255373501683163471828794185265, pe := [(5, 1), (7, 1), (23, 1), (23417, 1), (33609136286313919185597948924869, 1)], hprime := hprime_4547, heq := rfl },
  { C := 125067215, D := 65691648, P := 1201860277, Q := 1144084032, lo := 704502, hi := 1409001, k := 213361610917, N0 := 22594125538105438193519986587742043, pe := [(7, 1), (13, 1), (23, 1), (664117, 1), (650152694927, 1), (25001516066789, 1)], hprime := hprime_4548, heq := rfl },
  { C := 125067215, D := 65691648, P := 13175309263, Q := 12541941216, lo := 704518, hi := 1409032, k := 2338909215391, N0 := 2715246177161210226855881145450341729, pe := [(7, 1), (17, 1), (23, 2), (29, 1), (199, 1), (3146788679, 1), (2375132947192154131, 1)], hprime := hprime_4549, heq := rfl },
  { C := 125067215, D := 65691648, P := 201242185303, Q := 191568000960, lo := 704657, hi := 1409310, k := 35717895823015, N0 := 633469375118558475196157339697765540185, pe := [(5, 1), (7, 1), (23, 1), (2063, 1), (39419, 1), (9676647320853909754608829361, 1)], hprime := hprime_4550, heq := rfl },
  { C := 125067215, D := 65691648, P := 134411132341, Q := 127949673600, lo := 704758, hi := 1409513, k := 23852806885285, N0 := 282590822836393347589746169161911578715, pe := [(5, 1), (7, 1), (179, 1), (11161, 1), (1155403, 1), (21392603, 1), (163507149745087219, 1)], hprime := hprime_4551, heq := rfl },
  { C := 125067215, D := 65691648, P := 201231956377, Q := 191558263680, lo := 704871, hi := 1409738, k := 35705242609225, N0 := 633404979334757744219298896200835701175, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (547, 1), (4293915160826553488833206171223, 1)], hprime := hprime_4552, heq := rfl },
  { C := 125067215, D := 65691648, P := 201225137093, Q := 191551772160, lo := 705013, hi := 1410023, k := 35696807133365, N0 := 633362050630705132562534293679711829835, pe := [(5, 1), (7, 1), (23, 1), (3517, 1), (9421, 1), (2243057, 1), (14030186063, 1), (754541350681, 1)], hprime := hprime_4553, heq := rfl },
  { C := 125067215, D := 65691648, P := 2282785249, Q := 2173046400, lo := 705192, hi := 1410381, k := 404857422865, N0 := 81511275498755824549466628840881135, pe := [(5, 1), (7, 2), (131, 1), (2539687661590771913053953227633, 1)], hprime := hprime_4554, heq := rfl },
  { C := 125067215, D := 65691648, P := 134400861103, Q := 127939896000, lo := 705242, hi := 1410481, k := 23834623177855, N0 := 282547634967529898211243413188281142145, pe := [(5, 1), (7, 1), (459841, 1), (17555610679562836359974327349067, 1)], hprime := hprime_4555, heq := rfl },
  { C := 125067215, D := 65691648, P := 134397437357, Q := 127936636800, lo := 705403, hi := 1410804, k := 23828561942045, N0 := 282533239744667863958189003776262121955, pe := [(5, 1), (7, 1), (19, 1), (1319, 1), (1483, 1), (2383, 1), (91146063195451869151653097, 1)], hprime := hprime_4556, heq := rfl },
  { C := 125067215, D := 65691648, P := 8001343379, Q := 7616700000, lo := 705731, hi := 1411460, k := 1417972980515, N0 := 1001413382372731157962301504779019485, pe := [(5, 1), (7, 1), (13, 1), (69383, 1), (434717, 1), (12443833, 1), (5863921151320409, 1)], hprime := hprime_4557, heq := rfl },
  { C := 125067215, D := 65691648, P := 10773148151, Q := 10255257600, lo := 705877, hi := 1411751, k := 1908789080135, N0 := 1815402118456229377372570091401383865, pe := [(5, 1), (7, 1), (19, 1), (2729927997678540417101609160002081, 1)], hprime := hprime_4558, heq := rfl },
  { C := 125067215, D := 65691648, P := 10282833251, Q := 9788513280, lo := 706366, hi := 1412729, k := 1820654204915, N0 := 1653914898852222164583430721779894285, pe := [(5, 1), (7, 1), (13, 1), (107, 1), (137, 1), (104183, 1), (2380129345475232939777391, 1)], hprime := hprime_4559, heq := rfl },
  { C := 125067215, D := 65691648, P := 134376894881, Q := 127917081600, lo := 706374, hi := 1412744, k := 23792194527185, N0 := 282446876108466371607550894385654816815, pe := [(5, 1), (7, 1), (337, 1), (308849, 1), (409733, 1), (189230739899934523635521, 1)], hprime := hprime_4560, heq := rfl },
  { C := 125067215, D := 65691648, P := 15293417749, Q := 14558227200, lo := 706382, hi := 1412761, k := 2707753852165, N0 := 3658446230026415831996890399044739835, pe := [(5, 1), (23, 1), (37, 1), (409, 1), (13525661, 1), (155423006485861612438033, 1)], hprime := hprime_4561, heq := rfl },
  { C := 125067215, D := 65691648, P := 201153534611, Q := 191483611200, lo := 706515, hi := 1413028, k := 35608234636835, N0 := 632911387070795104599617546038769011165, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (8875001, 1), (15445933249, 1), (301863681072256763, 1)], hprime := hprime_4562, heq := rfl },
  { C := 125067215, D := 65691648, P := 10273358561, Q := 9779481600, lo := 7065160, hi := 14130317, k := 181858675985, N0 := 1650866337042962933296465906830988015, pe := [(5, 1), (7, 1), (919, 1), (5479, 1), (24247, 1), (386339437586074431939107, 1)], hprime := hprime_4563, heq := rfl },
  { C := 125067215, D := 65691648, P := 10076530517, Q := 9592128000, lo := 706547, hi := 1413090, k := 1783670187845, N0 := 1588216200935840055979635967482452155, pe := [(5, 1), (7, 3), (13, 1), (9209, 1), (7735522829268276324355102501, 1)], hprime := hprime_4564, heq := rfl },
  { C := 125067215, D := 65691648, P := 201150124969, Q := 191480365440, lo := 706587, hi := 1413171, k := 35604016898905, N0 := 632889930901934239246369863923939171495, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (461, 1), (993825827, 1), (132001160512110031370369, 1)], hprime := hprime_4565, heq := rfl },
  { C := 125067215, D := 65691648, P := 28470963791, Q := 27102297600, lo := 706765, hi := 1413527, k := 5038154677535, N0 := 12679201700580311190107857138998346465, pe := [(5, 1), (7, 2), (17, 1), (49057, 1), (62054876950867484112218907853, 1)], hprime := hprime_4566, heq := rfl },
  { C := 125067215, D := 65691648, P := 201133076759, Q := 191464136640, lo := 706946, hi := 1413889, k := 35582928209255, N0 := 632782655513073539463554532780278037145, pe := [(5, 1), (7, 1), (23, 1), (28201, 1), (425083, 1), (65572303576968958751208583, 1)], hprime := hprime_4567, heq := rfl },
  { C := 125067215, D := 65691648, P := 201129667117, Q := 191460890880, lo := 707018, hi := 1414033, k := 35578710471325, N0 := 632761201526390124903676082437643423075, pe := [(5, 2), (7, 1), (23, 1), (157207751932022391280416417996930043, 1)], hprime := hprime_4568, heq := rfl },
  { C := 125067215, D := 65691648, P := 44359352507, Q := 42226894080, lo := 707027, hi := 1414051, k := 7846819529675, N0 := 30779245458048089716479083468648348725, pe := [(5, 2), (7, 2), (81008437, 1), (310164170426237129425239673, 1)], hprime := hprime_4569, heq := rfl },
  { C := 125067215, D := 65691648, P := 90313273283, Q := 85971701760, lo := 707150, hi := 1414297, k := 15972919084115, N0 := 127582391389893549606500455833390087085, pe := [(5, 1), (7, 1), (27067, 1), (134673631454109695629892442387293, 1)], hprime := hprime_4570, heq := rfl },
  { C := 125067215, D := 65691648, P := 201122847833, Q := 191454399360, lo := 707161, hi := 1414320, k := 35570274995465, N0 := 632718294644112021180603797638471807735, pe := [(5, 1), (7, 1), (23, 1), (86391965621197, 1), (9097899943977940227991, 1)], hprime := hprime_4571, heq := rfl },
  { C := 125067215, D := 65691648, P := 134359776151, Q := 127900785600, lo := 707184, hi := 1414366, k := 23761888348135, N0 := 282374916496236299987325305357360035865, pe := [(5, 1), (7, 1), (491, 1), (2203787, 1), (7456018246579635706622867467, 1)], hprime := hprime_4572, heq := rfl },
  { C := 125067215, D := 65691648, P := 13353626651, Q := 12711686400, lo := 707204, hi := 1414405, k := 2361560027435, N0 := 2789240944827154993612279441093668565, pe := [(5, 1), (7, 1), (191, 1), (5226619, 1), (3541143839, 1), (22543441133796389, 1)], hprime := hprime_4573, heq := rfl },
  { C := 125067215, D := 65691648, P := 10772018683, Q := 10254182400, lo := 707249, hi := 1414495, k := 1904886412555, N0 := 1815021476149024863269895821180275445, pe := [(5, 1), (7, 1), (17, 1), (9378037, 1), (325276629046711577769983963, 1)], hprime := hprime_4574, heq := rfl },
  { C := 125067215, D := 65691648, P := 122157545407, Q := 116284996800, lo := 7074271, hi := 14148540, k := 2159643921295, N0 := 233414383484116322654550579604386542705, pe := [(5, 1), (7, 1), (131, 1), (3402241, 1), (235951379, 1), (63416268049093507507, 1)], hprime := hprime_4575, heq := rfl },
  { C := 125067215, D := 65691648, P := 121058522941, Q := 115238793600, lo := 70754002, hi := 141508001, k := 213987226285, N0 := 229233299580336214531531233562382437715, pe := [(5, 1), (7, 1), (61, 1), (49726559339, 1), (65277624229, 1), (33077073297539, 1)], hprime := hprime_4576, heq := rfl },
  { C := 125067215, D := 65691648, P := 15612756007, Q := 14862214080, lo := 707630, hi := 1415258, k := 2759417997175, N0 := 3812823636285886073670289556702681225, pe := [(5, 2), (7, 1), (29, 1), (96493, 1), (373657, 1), (1797416287, 1), (11592926072809, 1)], hprime := hprime_4577, heq := rfl },
  { C := 125067215, D := 65691648, P := 201098980339, Q := 191431679040, lo := 707665, hi := 1415327, k := 35540750829955, N0 := 632568132012570274815039267645396088445, pe := [(5, 1), (7, 1), (23, 1), (1219215133, 1), (55281691679, 1), (11658690130049107, 1)], hprime := hprime_4578, heq := rfl },
  { C := 125067215, D := 65691648, P := 134346081167, Q := 127887748800, lo := 707835, hi := 1415666, k := 23737643404895, N0 := 282317355407284282549163417347444339105, pe := [(5, 1), (7, 1), (128005579637189, 1), (63014519971365292431727, 1)], hprime := hprime_4579, heq := rfl },
  { C := 125067215, D := 65691648, P := 10935513481, Q := 10409817600, lo := 708133, hi := 1416264, k := 1931383184185, N0 := 1870535401694094538604002113842799815, pe := [(5, 1), (7, 1), (13, 2), (103, 1), (248981, 1), (285642391, 1), (43170302494027697, 1)], hprime := hprime_4580, heq := rfl },
  { C := 125067215, D := 65691648, P := 201061474277, Q := 191395975680, lo := 708458, hi := 1416913, k := 35494355712725, N0 := 632332198168932611474030187611784037675, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (2393, 1), (27581, 1), (71473, 1), (214949797, 1), (11918025266663, 1)], hprime := hprime_4581, heq := rfl },
  { C := 125067215, D := 65691648, P := 13172411149, Q := 12539182320, lo := 708544, hi := 1417085, k := 2325106146685, N0 := 2714051765469546585823605789975888515, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (2333, 1), (6553, 1), (12972342850275669696761531, 1)], hprime := hprime_4582, heq := rfl },
  { C := 125067215, D := 65691648, P := 134325538691, Q := 127868193600, lo := 708812, hi := 1417622, k := 23701275990035, N0 := 282231024775242989488618224020437673965, pe := [(5, 1), (7, 1), (263, 1), (6619, 1), (51361, 1), (1156483, 1), (77985858022278757609, 1)], hprime := hprime_4583, heq := rfl },
  { C := 125067215, D := 65691648, P := 201027377857, Q := 191363518080, lo := 709180, hi := 1418358, k := 35452178333425, N0 := 632117751044640124593438034503734984975, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (89, 1), (58153, 1), (740092689211908516456056047, 1)], hprime := hprime_4584, heq := rfl },
  { C := 125067215, D := 65691648, P := 201017148931, Q := 191353780800, lo := 709397, hi := 1418792, k := 35439525119635, N0 := 632053423999429093607710391830954752365, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (33053, 1), (1827273988672145337436557333937, 1)], hprime := hprime_4585, heq := rfl },
  { C := 125067215, D := 65691648, P := 200996691079, Q := 191334306240, lo := 709832, hi := 1419661, k := 35414218692055, N0 := 631924779728805560206416649460272802345, pe := [(5, 1), (7, 1), (23, 1), (26153, 1), (351708457, 1), (85342464526430014283749, 1)], hprime := hprime_4586, heq := rfl },
  { C := 125067215, D := 65691648, P := 34494009997, Q := 32835801600, lo := 709961, hi := 1419919, k := 6076503125245, N0 := 18611224147491443388119922673445802755, pe := [(5, 1), (7, 1), (189529, 1), (2805635345286992399673464622217, 1)], hprime := hprime_4587, heq := rfl },
  { C := 125067215, D := 65691648, P := 200979642869, Q := 191318077440, lo := 710195, hi := 1420387, k := 35393130002405, N0 := 631817586171599265174947509773932627995, pe := [(5, 1), (7, 1), (23, 1), (16061, 1), (342233, 1), (142791173651635469906763043, 1)], hprime := hprime_4588, heq := rfl },
  { C := 125067215, D := 65691648, P := 200969413943, Q := 191308340160, lo := 710413, hi := 1420822, k := 35380476788615, N0 := 631753274401630389742804489506518974585, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (21210450710143709576726690935253281, 1)], hprime := hprime_4589, heq := rfl },
  { C := 125067215, D := 65691648, P := 200966004301, Q := 191305094400, lo := 710485, hi := 1420968, k := 35376259050685, N0 := 631731837872366581529879893341446165315, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (275969, 1), (29492999761, 1), (736014451516102877, 1)], hprime := hprime_4590, heq := rfl },
  { C := 125067215, D := 65691648, P := 200959185017, Q := 191298602880, lo := 710631, hi := 1421258, k := 35367823574825, N0 := 631688965904927690500715316897398159575, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (25589, 1), (8418227, 1), (38345098566886309353179, 1)], hprime := hprime_4591, heq := rfl },
  { C := 125067215, D := 65691648, P := 52069804799, Q := 49566686400, lo := 711003, hi := 1422003, k := 9159225809615, N0 := 42409140242563805798130840748379694385, pe := [(5, 1), (7, 1), (1663, 1), (946249, 1), (770005347077706284223179453, 1)], hprime := hprime_4592, heq := rfl },
  { C := 125067215, D := 65691648, P := 134277606247, Q := 127822564800, lo := 711105, hi := 1422208, k := 23616418688695, N0 := 282029637973618060131935086800800895305, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (3769680037, 1), (4056127523615600734988777, 1)], hprime := hprime_4593, heq := rfl },
  { C := 125067215, D := 65691648, P := 11665945537, Q := 11105136000, lo := 711183, hi := 1422363, k := 2051553986545, N0 := 2128763709852779204012554838066493455, pe := [(5, 1), (7, 2), (23, 1), (6673, 1), (56612510302952546562909552821, 1)], hprime := hprime_4594, heq := rfl },
  { C := 125067215, D := 65691648, P := 134274182501, Q := 127819305600, lo := 711270, hi := 1422537, k := 23610357452885, N0 := 282015255952420105594917843814222131115, pe := [(5, 1), (7, 1), (1117, 1), (6361, 1), (9643, 1), (220807, 1), (379273, 1), (1404264958331489, 1)], hprime := hprime_4595, heq := rfl },
  { C := 125067215, D := 65691648, P := 200914859671, Q := 191256408000, lo := 711577, hi := 1423151, k := 35312992981735, N0 := 631410333576958474203395586309258538265, pe := [(5, 1), (7, 1), (23, 1), (204151621, 1), (3842049644212816922628922913, 1)], hprime := hprime_4596, heq := rfl },
  { C := 125067215, D := 65691648, P := 15289590727, Q := 14554584000, lo := 711630, hi := 1423257, k := 2687113148695, N0 := 3656615443142114458430214148450371305, pe := [(5, 1), (17, 1), (23, 1), (29, 1), (47, 1), (199, 1), (6895783138063702141351159783, 1)], hprime := hprime_4597, heq := rfl },
  { C := 125067215, D := 65691648, P := 174851556223, Q := 166445818560, lo := 7117155, hi := 14234308, k := 3072604244815, N0 := 478218114886901006947685968645782238385, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (31266303686623145272813727927151503, 1)], hprime := hprime_4598, heq := rfl },
  { C := 125067215, D := 65691648, P := 9704417633, Q := 9237903360, lo := 711847, hi := 1423692, k := 1705010072465, N0 := 1473080650065028726243307696607130735, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (53, 1), (83, 1), (18211, 1), (184337, 1), (8823800622893752739, 1)], hprime := hprime_4599, heq := rfl },
  { C := 125067215, D := 65691648, P := 200897811461, Q := 191240179200, lo := 711942, hi := 1423881, k := 35291904292085, N0 := 631303183663301195039311082066822875915, pe := [(5, 1), (7, 1), (23, 1), (599, 1), (1802296697, 1), (726422002389886557140401, 1)], hprime := hprime_4600, heq := rfl },
  { C := 125067215, D := 65691648, P := 200894401819, Q := 191236933440, lo := 712015, hi := 1424027, k := 35287686554155, N0 := 631281754771658464603178797104433356245, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (1069, 1), (569021, 1), (67852797287163949028403139, 1)], hprime := hprime_4601, heq := rfl },
  { C := 125067215, D := 65691648, P := 134257063771, Q := 127803009600, lo := 712093, hi := 1424183, k := 23580051273835, N0 := 281943351347123699458180448225261750165, pe := [(5, 1), (7, 1), (593, 1), (54017713, 1), (251479696131034783645429991, 1)], hprime := hprime_4602, heq := rfl },
  { C := 125067215, D := 65691648, P := 200884172893, Q := 191227196160, lo := 712234, hi := 1424465, k := 35275033340365, N0 := 631217470278907724088151173989460022835, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (227, 1), (1721, 1), (4898213, 1), (1370463734297562815843, 1)], hprime := hprime_4603, heq := rfl },
  { C := 125067215, D := 65691648, P := 6788167747, Q := 6461844480, lo := 712858, hi := 1425712, k := 1190951691475, N0 := 720763356758170762498628263734106925, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (61, 1), (3779, 1), (1048003481467, 1), (57018266550893, 1)], hprime := hprime_4604, heq := rfl },
  { C := 125067215, D := 65691648, P := 200846666831, Q := 191191492800, lo := 713039, hi := 1426075, k := 35228638223135, N0 := 630981788476765627381288363644396528865, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (10752407791, 1), (4288113738322657921571219, 1)], hprime := hprime_4605, heq := rfl },
  { C := 125067215, D := 65691648, P := 200843257189, Q := 191188247040, lo := 713112, hi := 1426221, k := 35224420485205, N0 := 630960365040566523928579158112495073195, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (71, 1), (859, 1), (4703, 1), (73854673638431806242292481, 1)], hprime := hprime_4606, heq := rfl },
  { C := 125067215, D := 65691648, P := 44345290819, Q := 42213507840, lo := 713364, hi := 1426726, k := 7774643641555, N0 := 30759734437460142243150839920640172845, pe := [(5, 1), (7, 1), (17, 1), (780733, 1), (45773174716457, 1), (1446611936777971, 1)], hprime := hprime_4607, heq := rfl },
  { C := 125067215, D := 65691648, P := 122147274169, Q := 116275219200, lo := 7133741, hi := 14267479, k := 2141460213865, N0 := 233375133011564648584132710018312458135, pe := [(5, 1), (7, 1), (109, 1), (261095993, 1), (234293278396013811232587353, 1)], hprime := hprime_4608, heq := rfl },
  { C := 125067215, D := 65691648, P := 3396913673, Q := 3233616000, lo := 713542, hi := 1427081, k := 595400805305, N0 := 180491430523444820419640409122714695, pe := [(5, 1), (23, 1), (1569490700203868003649047035849693, 1)], hprime := hprime_4609, heq := rfl },
  { C := 125067215, D := 65691648, P := 200822799337, Q := 191168772480, lo := 713552, hi := 1427101, k := 35199114057625, N0 := 630831832060992980989116236123769628775, pe := [(5, 2), (7, 1), (23, 1), (156728405480992044966240058664290591, 1)], hprime := hprime_4610, heq := rfl },
  { C := 125067215, D := 65691648, P := 2163730187, Q := 2059714560, lo := 713617, hi := 1427230, k := 379212470555, N0 := 73230799396363295949393094670870245, pe := [(5, 1), (17, 1), (1038619007, 1), (829504188370590335015471, 1)], hprime := hprime_4611, heq := rfl },
  { C := 125067215, D := 65691648, P := 174844736939, Q := 166439327040, lo := 7136470, hi := 14272937, k := 3064168768955, N0 := 478180814018493991390170106616145189445, pe := [(5, 1), (7, 1), (23, 1), (15331, 1), (26778804907, 1), (1446886923704081988097, 1)], hprime := hprime_4612, heq := rfl },
  { C := 125067215, D := 65691648, P := 200805751127, Q := 191152543680, lo := 713919, hi := 1427835, k := 35178025367975, N0 := 630724731246328344675839446755726542425, pe := [(5, 2), (7, 1), (23, 2), (6813121590562553007570504420801799, 1)], hprime := hprime_4613, heq := rfl },
  { C := 125067215, D := 65691648, P := 200792112559, Q := 191139560640, lo := 714213, hi := 1428424, k := 35161154416255, N0 := 630639057141128988005325710577877750145, pe := [(5, 1), (7, 1), (23, 1), (311, 1), (2518979277989770477942624315783099, 1)], hprime := hprime_4614, heq := rfl },
  { C := 125067215, D := 65691648, P := 134212555073, Q := 127760640000, lo := 714244, hi := 1428485, k := 23501255208305, N0 := 281756442278761302579784010576645591695, pe := [(5, 1), (7, 1), (65449, 1), (566803301263, 1), (217005341571929757971, 1)], hprime := hprime_4615, heq := rfl },
  { C := 125067215, D := 65691648, P := 200781883633, Q := 191129823360, lo := 714434, hi := 1428865, k := 35148501202465, N0 := 630574805381040009390836564045832800735, pe := [(5, 1), (7, 1), (23, 1), (1021, 1), (81633628213427, 1), (9398226185053994581, 1)], hprime := hprime_4616, heq := rfl },
  { C := 125067215, D := 65691648, P := 200764835423, Q := 191113594560, lo := 714802, hi := 1429601, k := 35127412512815, N0 := 630467726388149881011252092399741970385, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (79, 1), (3361, 1), (12781, 1), (27763, 1), (309367, 1), (1414205627412337, 1)], hprime := hprime_4617, heq := rfl },
  { C := 125067215, D := 65691648, P := 90240930341, Q := 85902835200, lo := 714880, hi := 1429756, k := 15787562948885, N0 := 127378078633669455640376306320599099115, pe := [(5, 1), (7, 1), (13, 1), (5910973, 1), (13488647, 1), (3511202945834803444663, 1)], hprime := hprime_4618, heq := rfl },
  { C := 125067215, D := 65691648, P := 200754606497, Q := 191103857280, lo := 715023, hi := 1430044, k := 35114759299025, N0 := 630403483356770705570239872956477923375, pe := [(5, 3), (7, 1), (23, 1), (53, 1), (59, 1), (757, 1), (9029, 1), (1465612975980196419011957, 1)], hprime := hprime_4619, heq := rfl },
  { C := 125067215, D := 65691648, P := 68387057369, Q := 65099529600, lo := 715151, hi := 1430299, k := 11959711504265, N0 := 73153548767332868173145565769582831735, pe := [(5, 1), (7, 2), (337, 1), (383, 1), (167317, 1), (4014152167, 1), (3444345742386487, 1)], hprime := hprime_4620, heq := rfl },
  { C := 125067215, D := 65691648, P := 200744377571, Q := 191094120000, lo := 715245, hi := 1430486, k := 35102106085235, N0 := 630339243598657706319281501171506714765, pe := [(5, 1), (7, 1), (23, 1), (3511, 1), (61289902055537, 1), (3638804382295536239, 1)], hprime := hprime_4621, heq := rfl },
  { C := 125067215, D := 65691648, P := 34486894529, Q := 32829027840, lo := 715365, hi := 1430727, k := 6029354193905, N0 := 18603546447777896406508598203892116495, pe := [(5, 1), (7, 1), (2903, 1), (6479003, 1), (28260021095283284314282073, 1)], hprime := hprime_4622, heq := rfl },
  { C := 125067215, D := 65691648, P := 90234040537, Q := 85896276480, lo := 715625, hi := 1431247, k := 15769909983625, N0 := 127358628814942020873026001963101062775, pe := [(5, 2), (7, 2), (1039, 1), (11813, 1), (319234703, 1), (26534226890368678259, 1)], hprime := hprime_4623, heq := rfl },
  { C := 125067215, D := 65691648, P := 84136563997, Q := 80091809280, lo := 71565776, hi := 143131548, k := 147035728525, N0 := 110727758520674697263756558768197653875, pe := [(5, 3), (7, 1), (89, 1), (14843, 1), (35002062392813, 1), (2736800413385183, 1)], hprime := hprime_4624, heq := rfl },
  { C := 125067215, D := 65691648, P := 12730931783, Q := 12118910496, lo := 7158029, hi := 14316055, k := 222438680471, N0 := 2535171832472909694821420963278035049, pe := [(7, 1), (17, 1), (23, 2), (286393, 1), (140618470135485808572456743, 1)], hprime := hprime_4625, heq := rfl },
  { C := 125067215, D := 65691648, P := 200710281151, Q := 191061662400, lo := 715983, hi := 1431964, k := 35059928705935, N0 := 630125134711870092410920272753717630065, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (336227, 1), (3139031251, 1), (544135226125255783, 1)], hprime := hprime_4626, heq := rfl },
  { C := 125067215, D := 65691648, P := 200703461867, Q := 191055170880, lo := 716131, hi := 1432260, k := 35051493230075, N0 := 630082317298867471215986490614550264325, pe := [(5, 2), (7, 1), (23, 1), (3469, 1), (187123, 1), (376133, 1), (5883919, 1), (108966201585457, 1)], hprime := hprime_4627, heq := rfl },
  { C := 125067215, D := 65691648, P := 200693232941, Q := 191045433600, lo := 716354, hi := 1432704, k := 35038840016285, N0 := 630018093907085352915297357121043247715, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (14437, 1), (1296729741319, 1), (588806187397693451, 1)], hprime := hprime_4628, heq := rfl },
  { C := 125067215, D := 65691648, P := 13166614921, Q := 12533664528, lo := 716742, hi := 1433481, k := 2297500009273, N0 := 2711663730375600935949224325975375047, pe := [(7, 1), (17, 1), (23, 1), (127, 1), (193, 1), (2046431, 1), (19751628061177349384791, 1)], hprime := hprime_4629, heq := rfl },
  { C := 125067215, D := 65691648, P := 200672775089, Q := 191025959040, lo := 716798, hi := 1433593, k := 35013533588705, N0 := 629889656943319644884080633108907729695, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (173, 1), (2939, 1), (128939, 1), (258617, 1), (2714767360018286927, 1)], hprime := hprime_4630, heq := rfl },
  { C := 125067215, D := 65691648, P := 200662546163, Q := 191016221760, lo := 717021, hi := 1434039, k := 35000880374915, N0 := 629825443371336055153553042590279228285, pe := [(5, 1), (7, 1), (13, 3), (23, 1), (43867, 1), (8118136121700761393461147663, 1)], hprime := hprime_4631, heq := rfl },
  { C := 125067215, D := 65691648, P := 134154351391, Q := 127705233600, lo := 717078, hi := 1434153, k := 23398214199535, N0 := 281512116239613091829964751729169864465, pe := [(5, 1), (7, 1), (37, 1), (114465756359, 1), (1899117084958751682150953, 1)], hprime := hprime_4632, heq := rfl },
  { C := 125067215, D := 65691648, P := 200659136521, Q := 191012976000, lo := 717095, hi := 1434187, k := 34996662636985, N0 := 629804039574734008841166923008134803015, pe := [(5, 1), (7, 1), (23, 1), (94309, 1), (97423, 1), (1494945933769, 1), (56959928634281, 1)], hprime := hprime_4633, heq := rfl },
  { C := 125067215, D := 65691648, P := 90220260929, Q := 85883159040, lo := 717121, hi := 1434240, k := 15734604053105, N0 := 127319733632621860849328918900729169295, pe := [(5, 1), (7, 1), (127, 1), (787, 1), (2251, 1), (74507, 1), (394422365041, 1), (550193073649, 1)], hprime := hprime_4634, heq := rfl },
  { C := 125067215, D := 65691648, P := 10620807403, Q := 10110240000, lo := 717387, hi := 1434770, k := 1851606447355, N0 := 1764422675237985238613996309494352645, pe := [(5, 1), (7, 1), (17, 1), (53, 1), (1499, 1), (41669, 1), (233841998827, 1), (3830650851031, 1)], hprime := hprime_4635, heq := rfl },
  { C := 125067215, D := 65691648, P := 174831098371, Q := 166426344000, lo := 7175420, hi := 14350838, k := 3047297817235, N0 := 478106216646034861861876846101261542765, pe := [(5, 1), (7, 1), (23, 1), (9437, 1), (1205066721719227, 1), (52225602853031527, 1)], hprime := hprime_4636, heq := rfl },
  { C := 125067215, D := 65691648, P := 24401977421, Q := 23228916480, lo := 717567, hi := 1435131, k := 4253113765565, N0 := 9314029417016676471568418799736205635, pe := [(5, 1), (7, 1), (43, 1), (1237, 1), (1399, 1), (3576133238216326005914280929, 1)], hprime := hprime_4637, heq := rfl },
  { C := 125067215, D := 65691648, P := 10763547673, Q := 10246118400, lo := 717721, hi := 1435439, k := 1875616405705, N0 := 1812167930961848416329292955540842295, pe := [(5, 1), (7, 1), (59, 1), (13669, 1), (20707, 1), (94559, 1), (32788502853218482519, 1)], hprime := hprime_4638, heq := rfl },
  { C := 125067215, D := 65691648, P := 1717012883, Q := 1634472000, lo := 717761, hi := 1435519, k := 299183781155, N0 := 46114199141571674971052272832858845, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1129, 1), (102761, 1), (10505546964955846932103, 1)], hprime := hprime_4639, heq := rfl },
  { C := 125067215, D := 65691648, P := 17570563981, Q := 16725905280, lo := 717861, hi := 1435718, k := 3061187219965, N0 := 4829019583015486261383871861436575235, pe := [(5, 1), (7, 1), (277, 1), (439, 1), (5449753, 1), (208194769174740741860419, 1)], hprime := hprime_4640, heq := rfl },
  { C := 125067215, D := 65691648, P := 200621630459, Q := 190977272640, lo := 717913, hi := 1435822, k := 34950267519755, N0 := 629568621816063458131981157098693606645, pe := [(5, 1), (7, 1), (23, 1), (378516337, 1), (2066153414487248006447755297, 1)], hprime := hprime_4641, heq := rfl },
  { C := 125067215, D := 65691648, P := 200611401533, Q := 190967535360, lo := 718136, hi := 1436269, k := 34937614305965, N0 := 629504424610410749351722804871529297235, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (401840548409, 1), (67104423688170009926107, 1)], hprime := hprime_4642, heq := rfl },
  { C := 125067215, D := 65691648, P := 200607991891, Q := 190964289600, lo := 718211, hi := 1436418, k := 34933396568035, N0 := 629483026269252330022759764719872935965, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (233, 1), (81855594290792503154712514584521, 1)], hprime := hprime_4643, heq := rfl },
  { C := 125067215, D := 65691648, P := 84084890467, Q := 80042618880, lo := 718398124, hi := 1436796246, k := 14638489075, N0 := 110591789201570018158342242577090765325, pe := [(5, 2), (7, 2), (29, 1), (47, 1), (101, 1), (1423, 1), (4213326191101, 1), (109380419052313, 1)], hprime := hprime_4644, heq := rfl },
  { C := 125067215, D := 65691648, P := 68369727079, Q := 65083032000, lo := 718451, hi := 1436899, k := 11901752857015, N0 := 73116476616920692823175916576025062985, pe := [(5, 1), (7, 1), (376097, 1), (473223733230163, 1), (11737641052378961, 1)], hprime := hprime_4645, heq := rfl },
  { C := 125067215, D := 65691648, P := 200587534039, Q := 190944815040, lo := 718658, hi := 1437313, k := 34908090140455, N0 := 629354643859922891825773835012618057945, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (20963, 1), (28979, 1), (11928907, 1), (386990129, 1), (1669343537, 1)], hprime := hprime_4646, heq := rfl },
  { C := 125067215, D := 65691648, P := 134120113931, Q := 127672641600, lo := 718757, hi := 1437511, k := 23337601841435, N0 := 281368444546354443265210444149585102565, pe := [(5, 1), (7, 1), (43, 1), (228147386873519, 1), (819451757345164476427, 1)], hprime := hprime_4647, heq := rfl },
  { C := 125067215, D := 65691648, P := 90203036419, Q := 85866762240, lo := 719001, hi := 1437999, k := 15690471639955, N0 := 127271123008099241152839175671434638445, pe := [(5, 1), (7, 1), (3636317800231406890081119304898132527, 1)], hprime := hprime_4648, heq := rfl },
  { C := 125067215, D := 65691648, P := 52045344937, Q := 49543401600, lo := 719066, hi := 1438128, k := 9052274733145, N0 := 42369305429446647402997058016460754855, pe := [(5, 1), (7, 1), (331, 1), (1307, 1), (374089, 1), (7480054820930517413456381, 1)], hprime := hprime_4649, heq := rfl },
  { C := 125067215, D := 65691648, P := 200560256903, Q := 190918848960, lo := 719255, hi := 1438508, k := 34874348237015, N0 := 629183487681139848301238758610100326185, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (199, 1), (40490824982383895420062389079939, 1)], hprime := hprime_4650, heq := rfl },
  { C := 125067215, D := 65691648, P := 134109842693, Q := 127662864000, lo := 719262, hi := 1438522, k := 23319418134005, N0 := 281325350189278225208637617022823145995, pe := [(5, 1), (7, 1), (63949, 1), (125691834872556132993764056188893, 1)], hprime := hprime_4651, heq := rfl },
  { C := 125067215, D := 65691648, P := 122137002931, Q := 116265441600, lo := 7194229, hi := 14388456, k := 2123276506435, N0 := 233335885839428994442724132038598437565, pe := [(5, 1), (7, 1), (23, 1), (109, 1), (827, 1), (87881, 1), (1929043, 1), (18967790737004311157, 1)], hprime := hprime_4652, heq := rfl },
  { C := 125067215, D := 65691648, P := 174824279087, Q := 166419852480, lo := 7195058, hi := 14390113, k := 3038862341375, N0 := 478068920141982747891099447616014945025, pe := [(5, 2), (7, 1), (23, 1), (118774886991796955997788682637519241, 1)], hprime := hprime_4653, heq := rfl },
  { C := 125067215, D := 65691648, P := 10761853471, Q := 10244505600, lo := 719855, hi := 1439707, k := 1869762404335, N0 := 1811597491313865284105056792981659665, pe := [(5, 1), (7, 2), (7394275474750470547367578746863917, 1)], hprime := hprime_4654, heq := rfl },
  { C := 125067215, D := 65691648, P := 90192701713, Q := 85856924160, lo := 720134, hi := 1440265, k := 15663992192065, N0 := 127241961088520378845948855386482099135, pe := [(5, 1), (7, 1), (257, 1), (1291, 1), (10957284651083838972933913744703, 1)], hprime := hprime_4655, heq := rfl },
  { C := 125067215, D := 65691648, P := 200519341199, Q := 190879899840, lo := 720154, hi := 1440305, k := 34823735381855, N0 := 628926797056514298881820779450228240545, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (1348441, 1), (10072351129, 1), (439106754057381791, 1)], hprime := hprime_4656, heq := rfl },
  { C := 125067215, D := 65691648, P := 200515931557, Q := 190876654080, lo := 720229, hi := 1440455, k := 34819517643925, N0 := 628905408535154408123019282273450394475, pe := [(5, 2), (7, 1), (23, 1), (156249790940411033074042057707689539, 1)], hprime := hprime_4657, heq := rfl },
  { C := 125067215, D := 65691648, P := 90189256811, Q := 85853644800, lo := 720513, hi := 1441022, k := 15655165709435, N0 := 127232241191183209662152669566935282565, pe := [(5, 1), (7, 1), (17, 1), (653, 1), (4697097157, 1), (69716806759547892316487, 1)], hprime := hprime_4658, heq := rfl },
  { C := 125067215, D := 65691648, P := 13163716807, Q := 12530905632, lo := 720916, hi := 1441828, k := 2283696940567, N0 := 2710470106973318927107118217449314793, pe := [(7, 1), (17, 1), (23, 1), (85037, 1), (26141537, 1), (445482630699758962781, 1)], hprime := hprime_4659, heq := rfl },
  { C := 125067215, D := 65691648, P := 68355862847, Q := 65069833920, lo := 721115, hi := 1442227, k := 11855385939215, N0 := 73086825661667633048136639072748614385, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (41, 1), (105886872821093733363472786909891, 1)], hprime := hprime_4660, heq := rfl },
  { C := 125067215, D := 65691648, P := 134068757741, Q := 127623753600, lo := 721292, hi := 1442581, k := 23246683304285, N0 := 281153005765133552272439224579375959715, pe := [(5, 1), (7, 1), (59, 1), (66962880199, 1), (2033239553572016200127989, 1)], hprime := hprime_4661, heq := rfl },
  { C := 125067215, D := 65691648, P := 44327713709, Q := 42196775040, lo := 721454, hi := 1442904, k := 7684423781405, N0 := 30735354360783232845870796765357568995, pe := [(5, 1), (7, 1), (576920717323, 1), (796356414673, 1), (1911377911283, 1)], hprime := hprime_4662, heq := rfl },
  { C := 125067215, D := 65691648, P := 200447738717, Q := 190811738880, lo := 721732, hi := 1443462, k := 34735162885325, N0 := 628477714484167370714912450764726369075, pe := [(5, 2), (7, 1), (23, 1), (411993073, 1), (378995526337068920968754171, 1)], hprime := hprime_4663, heq := rfl },
  { C := 125067215, D := 65691648, P := 134058486503, Q := 127613976000, lo := 721801, hi := 1443599, k := 23228499596855, N0 := 281109927910137433860912855484414323145, pe := [(5, 1), (7, 1), (41, 1), (701, 1), (30697, 1), (104729, 1), (78547098023, 1), (1106657494433, 1)], hprime := hprime_4664, heq := rfl },
  { C := 125067215, D := 65691648, P := 200437509791, Q := 190802001600, lo := 721959, hi := 1443914, k := 34722509671535, N0 := 628413572924039657165569508728540312465, pe := [(5, 1), (7, 1), (23, 1), (780637978787626903311266470470236413, 1)], hprime := hprime_4665, heq := rfl },
  { C := 125067215, D := 65691648, P := 134051639011, Q := 127607457600, lo := 722141, hi := 1444279, k := 23216377125235, N0 := 281081211173704477102678215869084378765, pe := [(5, 1), (7, 1), (14951, 1), (4032963690993397, 1), (133189263792849557, 1)], hprime := hprime_4666, heq := rfl },
  { C := 125067215, D := 65691648, P := 200423871223, Q := 190789018560, lo := 722260, hi := 1444518, k := 34705638719815, N0 := 628328055935616757617640460148747763385, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (1021, 1), (3329, 1), (541391, 1), (3118657, 1), (3163034543258453, 1)], hprime := hprime_4667, heq := rfl },
  { C := 125067215, D := 65691648, P := 68348930731, Q := 65063234880, lo := 722455, hi := 1444906, k := 11832202480315, N0 := 73072002439066663328929147604966978885, pe := [(5, 1), (7, 1), (3435281, 1), (38983783, 1), (684746479, 1), (22767057707183, 1)], hprime := hprime_4668, heq := rfl },
  { C := 125067215, D := 65691648, P := 134041367773, Q := 127597680000, lo := 722652, hi := 1445301, k := 23198193417805, N0 := 281038138819401725239500666118056182195, pe := [(5, 1), (7, 1), (15671, 1), (70753, 1), (7241952077069516048403841079, 1)], hprime := hprime_4669, heq := rfl },
  { C := 125067215, D := 65691648, P := 15074600257, Q := 14349928320, lo := 722723, hi := 1445444, k := 2608664068465, N0 := 3554505315749136784787566923123605135, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (252003212743646705763032039923687, 1)], hprime := hprime_4670, heq := rfl },
  { C := 125067215, D := 65691648, P := 200386365161, Q := 190753315200, lo := 723092, hi := 1446181, k := 34659243602585, N0 := 628092914222393732269662513422002605415, pe := [(5, 1), (7, 1), (23, 1), (5209, 1), (50527, 1), (38751761833, 1), (76499516579944837, 1)], hprime := hprime_4671, heq := rfl },
  { C := 125067215, D := 65691648, P := 28456563607, Q := 27088588800, lo := 723117, hi := 1446231, k := 4921734840295, N0 := 12666378640978091955136093518842183705, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (59, 1), (569, 1), (1583, 1), (1621785281004337477808809, 1)], hprime := hprime_4672, heq := rfl },
  { C := 125067215, D := 65691648, P := 200382955519, Q := 190750069440, lo := 723168, hi := 1446332, k := 34655025864655, N0 := 628071539885187271667761022764493725745, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (468274519, 1), (1122873937, 1), (87283627001214859, 1)], hprime := hprime_4673, heq := rfl },
  { C := 125067215, D := 65691648, P := 24398335063, Q := 23225448960, lo := 723350, hi := 1446698, k := 4218478312615, N0 := 9311249005992950388737114509562954585, pe := [(5, 1), (7, 2), (17, 1), (43, 1), (51990558117161006107022052595343, 1)], hprime := hprime_4674, heq := rfl },
  { C := 125067215, D := 65691648, P := 174810640519, Q := 166406869440, lo := 7234661, hi := 14469320, k := 3021991389655, N0 := 477994331498233421536283114189912200745, pe := [(5, 1), (7, 1), (23, 1), (46899091297001, 1), (12660837594877769193709, 1)], hprime := hprime_4675, heq := rfl },
  { C := 125067215, D := 65691648, P := 15247053391, Q := 14514091200, lo := 723484, hi := 1446965, k := 2635731919135, N0 := 3636297443260667088169853559761968865, pe := [(5, 1), (7, 1), (199, 1), (180263, 1), (1845211, 1), (1569587930220658530977, 1)], hprime := hprime_4676, heq := rfl },
  { C := 125067215, D := 65691648, P := 200365907309, Q := 190733840640, lo := 723546, hi := 1447090, k := 34633937175005, N0 := 627964673654598595641676648907437391395, pe := [(5, 1), (7, 1), (23, 1), (324329, 1), (2405213039671447018082097598991, 1)], hprime := hprime_4677, heq := rfl },
  { C := 125067215, D := 65691648, P := 34476221327, Q := 32818867200, lo := 723632, hi := 1447260, k := 5958630796895, N0 := 18592032868150988348789091187720819105, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (2543673962738551, 1), (646539208575512911, 1)], hprime := hprime_4678, heq := rfl },
  { C := 125067215, D := 65691648, P := 200345449457, Q := 190714366080, lo := 724001, hi := 1448000, k := 34608630747425, N0 := 627836446179868163773906175026043530975, pe := [(5, 2), (7, 1), (23, 1), (2308224433, 1), (67577575213641777735757703, 1)], hprime := hprime_4679, heq := rfl },
  { C := 125067215, D := 65691648, P := 134010554059, Q := 127568347200, lo := 724189, hi := 1448374, k := 23143642295515, N0 := 280908941558989589224023766503131976485, pe := [(5, 1), (7, 1), (787, 1), (10099, 1), (508033, 1), (1987707567041850121210399, 1)], hprime := hprime_4680, heq := rfl },
  { C := 125067215, D := 65691648, P := 15280661009, Q := 14546083200, lo := 724194, hi := 1448386, k := 2638951507265, N0 := 3652345388977951365038826097527724735, pe := [(5, 1), (23, 1), (2437, 1), (2493037, 1), (5227448306676180130753381, 1)], hprime := hprime_4681, heq := rfl },
  { C := 125067215, D := 65691648, P := 200335220531, Q := 190704628800, lo := 724229, hi := 1448456, k := 34595977533635, N0 := 627772337352402212125101709572785858365, pe := [(5, 1), (7, 1), (23, 2), (463, 1), (3719, 1), (19691159451014149979934346903, 1)], hprime := hprime_4682, heq := rfl },
  { C := 125067215, D := 65691648, P := 32169758947, Q := 30623281920, lo := 724379, hi := 1448754, k := 5554264185715, N0 := 16187626342054940394137468764569887885, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (34781, 1), (51631, 1), (1034163037, 1), (569891366214229, 1)], hprime := hprime_4683, heq := rfl },
  { C := 125067215, D := 65691648, P := 200321581963, Q := 190691645760, lo := 724533, hi := 1449064, k := 34579106581915, N0 := 627686864007528328444557296436897821285, pe := [(5, 1), (7, 1), (23, 1), (4513, 1), (172775367780181842777058765068449, 1)], hprime := hprime_4684, heq := rfl },
  { C := 125067215, D := 65691648, P := 200314762679, Q := 190685154240, lo := 724685, hi := 1449368, k := 34570671106055, N0 := 627644129517268837397654321641149028345, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (32089, 1), (429397, 1), (19384361, 1), (2141682345154091, 1)], hprime := hprime_4685, heq := rfl },
  { C := 125067215, D := 65691648, P := 134000282821, Q := 127558569600, lo := 724702, hi := 1449402, k := 23125458588085, N0 := 280865882406350917076883383177544035915, pe := [(5, 1), (7, 1), (167, 1), (36705454157, 1), (1309133299748133585937051, 1)], hprime := hprime_4686, heq := rfl },
  { C := 125067215, D := 65691648, P := 200311353037, Q := 190681908480, lo := 724762, hi := 1449520, k := 34566453368125, N0 := 627622762817683454572545142186323438275, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (31884177329, 1), (257397298695986701730921, 1)], hprime := hprime_4687, heq := rfl },
  { C := 125067215, D := 65691648, P := 9416727767, Q := 8964043200, lo := 724812, hi := 1449622, k := 1624870528295, N0 := 1387035536513388564482805564207487705, pe := [(5, 1), (7, 1), (41, 1), (347, 1), (2659, 1), (184337, 1), (2366701, 1), (2401220073671143, 1)], hprime := hprime_4688, heq := rfl },
  { C := 125067215, D := 65691648, P := 1519445281, Q := 1446401920, lo := 725454, hi := 1450905, k := 261950765905, N0 := 36112510917428973480214189031326895, pe := [(5, 1), (23, 1), (2957, 1), (6858146573, 1), (15484663020071116493, 1)], hprime := hprime_4689, heq := rfl },
  { C := 125067215, D := 65691648, P := 8087654957, Q := 7698862080, lo := 725525, hi := 1451046, k := 1394166880925, N0 := 1023134633977689851969967330499077475, pe := [(5, 2), (7, 2), (13, 1), (17, 1), (9971153, 1), (379017308743762368341527, 1)], hprime := hprime_4690, heq := rfl },
  { C := 125067215, D := 65691648, P := 122126731693, Q := 116255664000, lo := 7255762, hi := 14511522, k := 2105092799005, N0 := 233296641967709360230324845665244480995, pe := [(5, 1), (7, 1), (41, 1), (162576057120354954864337871543724377, 1)], hprime := hprime_4691, heq := rfl },
  { C := 125067215, D := 65691648, P := 133969469107, Q := 127529236800, lo := 726249, hi := 1452495, k := 23070907465795, N0 := 280736724750931020209517982838940598205, pe := [(5, 1), (7, 1), (197, 1), (7681, 1), (9539, 1), (348730517, 1), (1593508523483469293, 1)], hprime := hprime_4692, heq := rfl },
  { C := 125067215, D := 65691648, P := 34472663593, Q := 32815480320, lo := 726431, hi := 1452859, k := 5935056331225, N0 := 18588195800260262306801916765839515175, pe := [(5, 2), (7, 1), (2865803, 1), (3488063, 1), (10625968801585037205509, 1)], hprime := hprime_4693, heq := rfl },
  { C := 125067215, D := 65691648, P := 174800411593, Q := 166397132160, lo := 7264656, hi := 14529308, k := 3009338175865, N0 := 477938393834231965658567019721676787335, pe := [(5, 1), (7, 1), (23, 1), (7741, 1), (76697105086850121384571948465367, 1)], hprime := hprime_4694, heq := rfl },
  { C := 125067215, D := 65691648, P := 65146293139, Q := 62014478400, lo := 7265333, hi := 14530662, k := 1121444468515, N0 := 66384461429909774047793723032345995485, pe := [(5, 1), (7, 1), (29, 1), (193, 1), (533999, 1), (1980652043, 1), (320401436810854799, 1)], hprime := hprime_4695, heq := rfl },
  { C := 125067215, D := 65691648, P := 200219292703, Q := 190594272960, lo := 726823, hi := 1453643, k := 34452574444015, N0 := 627045999406057518276858898554331719185, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (59918394592074297016422254998025009, 1)], hprime := hprime_4696, heq := rfl },
  { C := 125067215, D := 65691648, P := 200209063777, Q := 190584535680, lo := 727053, hi := 1454103, k := 34439921230225, N0 := 626981930948874406305385220886685720175, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (71, 1), (140128821509, 1), (920988909874781382749, 1)], hprime := hprime_4697, heq := rfl },
  { C := 125067215, D := 65691648, P := 200198834851, Q := 190574798400, lo := 727283, hi := 1454563, k := 34427268016435, N0 := 626917865764957470523965390877332559565, pe := [(5, 1), (7, 1), (23, 1), (443, 1), (1531991, 1), (645758326463, 1), (1776989293639507, 1)], hprime := hprime_4698, heq := rfl },
  { C := 125067215, D := 65691648, P := 200192015567, Q := 190568306880, lo := 727436, hi := 1454870, k := 34418832540575, N0 := 626875157460827388997493197347926473825, pe := [(5, 2), (7, 1), (23, 1), (1069, 1), (10516687037, 1), (51644674693, 1), (268245826237, 1)], hprime := hprime_4699, heq := rfl },
  { C := 125067215, D := 65691648, P := 122123307947, Q := 116252404800, lo := 7276510, hi := 14553018, k := 2099031563195, N0 := 233283561410561931032638259453317620805, pe := [(5, 1), (7, 1), (27073, 1), (11786713, 1), (20887525850128166889821327, 1)], hprime := hprime_4700, heq := rfl },
  { C := 125067215, D := 65691648, P := 133938655393, Q := 127499904000, lo := 727803, hi := 1455603, k := 23016356343505, N0 := 280607596799255302703236206957577736495, pe := [(5, 1), (7, 1), (1117, 1), (132530389, 1), (54158014500585342802522789, 1)], hprime := hprime_4701, heq := rfl },
  { C := 125067215, D := 65691648, P := 200168148073, Q := 190545586560, lo := 727974, hi := 1455945, k := 34389308375065, N0 := 626725689852803720320028986799030108135, pe := [(5, 1), (7, 1), (23, 1), (8402651, 1), (12894061, 1), (31904659889, 1), (225227518133, 1)], hprime := hprime_4702, heq := rfl },
  { C := 125067215, D := 65691648, P := 90120358771, Q := 85788057600, lo := 728173, hi := 1456343, k := 15478636056835, N0 := 127037921209297242428790652096922087165, pe := [(5, 1), (7, 1), (3629654891694206926536875774197773919, 1)], hprime := hprime_4703, heq := rfl },
  { C := 125067215, D := 65691648, P := 133924960409, Q := 127486867200, lo := 728496, hi := 1456989, k := 22992111400265, N0 := 280550216133045708050915593428678871735, pe := [(5, 1), (7, 1), (8015720460944163087169016955105110621, 1)], hprime := hprime_4704, heq := rfl },
  { C := 125067215, D := 65691648, P := 7993084283, Q := 7608837600, lo := 728583, hi := 1457162, k := 1372081647755, N0 := 999347059768887275239372330152464245, pe := [(5, 1), (7, 1), (13, 1), (20655915752959, 1), (106331144578404417821, 1)], hprime := hprime_4705, heq := rfl },
  { C := 125067215, D := 65691648, P := 133918112917, Q := 127480348800, lo := 728843, hi := 1457683, k := 22979988928645, N0 := 280521528000218257344094814401802815355, pe := [(5, 1), (7, 1), (41, 1), (113, 1), (34549, 1), (75979, 1), (659032445787289136240071, 1)], hprime := hprime_4706, heq := rfl },
  { C := 125067215, D := 65691648, P := 9092004323, Q := 8654929920, lo := 728876, hi := 1457749, k := 1560093045875, N0 := 1293024700047051261444877288293616525, pe := [(5, 2), (7, 1), (13, 1), (43, 1), (13217732686399706224839021602797, 1)], hprime := hprime_4707, heq := rfl },
  { C := 125067215, D := 65691648, P := 200127232369, Q := 190506637440, lo := 728898, hi := 1457793, k := 34338695519905, N0 := 626469501128991853375534315244059910495, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (349, 1), (797, 1), (4979882123, 1), (2238347545033604611, 1)], hprime := hprime_4708, heq := rfl },
  { C := 125067215, D := 65691648, P := 68314270151, Q := 65030239680, lo := 729232, hi := 1458462, k := 11716285185815, N0 := 72997908876317416416013163104624689385, pe := [(5, 1), (7, 2), (439, 1), (3821, 1), (177624462626669284754327352367, 1)], hprime := hprime_4709, heq := rfl },
  { C := 125067215, D := 65691648, P := 13157920579, Q := 12525387840, lo := 729416, hi := 1458828, k := 2256090803155, N0 := 2708083648458136541613075247345587245, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (3139681, 1), (4622398667, 1), (13635289056843851, 1)], hprime := hprime_4710, heq := rfl },
  { C := 125067215, D := 65691648, P := 200099955233, Q := 190480671360, lo := 729516, hi := 1459028, k := 34304953616465, N0 := 626298737742149952657460957836682786735, pe := [(5, 1), (7, 1), (23, 2), (617, 1), (297487, 1), (42267774103, 1), (4360088315844277, 1)], hprime := hprime_4711, heq := rfl },
  { C := 125067215, D := 65691648, P := 200096545591, Q := 190477425600, lo := 729593, hi := 1459183, k := 34300735878535, N0 := 626277393955427803162728711989907065465, pe := [(5, 1), (7, 1), (23, 1), (3641348467, 1), (213652812239159317689022439, 1)], hprime := hprime_4712, heq := rfl },
  { C := 125067215, D := 65691648, P := 13349688109, Q := 12707936640, lo := 729658, hi := 1459313, k := 2288211119005, N0 := 2787595738958644575836497497756087395, pe := [(5, 1), (7, 1), (892657, 1), (89223063888677912467626663121, 1)], hprime := hprime_4713, heq := rfl },
  { C := 125067215, D := 65691648, P := 90106579163, Q := 85774940160, lo := 729726, hi := 1459449, k := 15443330126315, N0 := 126999075033458887026132351213416164885, pe := [(5, 1), (7, 1), (13, 2), (21470680479029397637554074592293519, 1)], hprime := hprime_4714, heq := rfl },
  { C := 125067215, D := 65691648, P := 200079497381, Q := 190461196800, lo := 729979, hi := 1459956, k := 34279647188885, N0 := 626170680477260682672490562186516523115, pe := [(5, 1), (7, 1), (23, 1), (777851776990385941208062810169585743, 1)], hprime := hprime_4715, heq := rfl },
  { C := 125067215, D := 65691648, P := 200065858813, Q := 190448213760, lo := 730289, hi := 1460575, k := 34262776237165, N0 := 626085316241259338660407737660389766035, pe := [(5, 1), (7, 1), (23, 1), (777745734461191725043984767279987287, 1)], hprime := hprime_4716, heq := rfl },
  { C := 125067215, D := 65691648, P := 10753382461, Q := 10236441600, lo := 730727, hi := 1461452, k := 1840492397485, N0 := 1808746640021210408803298033029266515, pe := [(5, 1), (7, 1), (59, 1), (4019, 1), (45763, 1), (4762392528842875242575323, 1)], hprime := hprime_4717, heq := rfl },
  { C := 125067215, D := 65691648, P := 13156954541, Q := 12524468208, lo := 730853, hi := 1461702, k := 2251489780253, N0 := 2707686007557933392647978913969757667, pe := [(7, 1), (17, 2), (23, 1), (277, 1), (3823181795789, 1), (54950274115421491, 1)], hprime := hprime_4718, heq := rfl },
  { C := 125067215, D := 65691648, P := 29284697597, Q := 27876912000, lo := 731008, hi := 1462014, k := 5010287969645, N0 := 13414331658000622846205946128568990355, pe := [(5, 1), (7, 1), (353, 1), (34213, 1), (1110007, 1), (28589687939917956651211, 1)], hprime := hprime_4719, heq := rfl },
  { C := 125067215, D := 65691648, P := 133873604219, Q := 127437979200, lo := 731107, hi := 1462212, k := 22901192863115, N0 := 280335090891346710314027076462675808885, pe := [(5, 1), (7, 1), (8009574025467048866115059327505023111, 1)], hprime := hprime_4720, heq := rfl },
  { C := 125067215, D := 65691648, P := 200028352751, Q := 190412510400, lo := 731142, hi := 1462281, k := 34216381119935, N0 := 625850594597195591036006907081225536065, pe := [(5, 1), (7, 1), (23, 1), (121514859518312357, 1), (6398017146717452969, 1)], hprime := hprime_4721, heq := rfl },
  { C := 125067215, D := 65691648, P := 200024943109, Q := 190409264640, lo := 731220, hi := 1462437, k := 34212163382005, N0 := 625829258448094519318066972437133104395, pe := [(5, 1), (7, 1), (23, 1), (349, 1), (6128587, 1), (221767409, 1), (1638990656565419617, 1)], hprime := hprime_4722, heq := rfl },
  { C := 125067215, D := 65691648, P := 174783363383, Q := 166380903360, lo := 7315210, hi := 14630417, k := 2988249486215, N0 := 477845171668154375173604301515268516985, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (6669623444317878081842477514345293, 1)], hprime := hprime_4723, heq := rfl },
  { C := 125067215, D := 65691648, P := 200007894899, Q := 190393035840, lo := 731609, hi := 1463214, k := 34191074692355, N0 := 625722583158032787711790378647159010045, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (1319, 1), (1418659237, 1), (5687078713, 1), (313485821587, 1)], hprime := hprime_4724, heq := rfl },
  { C := 125067215, D := 65691648, P := 133856485489, Q := 127421683200, lo := 731983, hi := 1463962, k := 22870886684065, N0 := 280263400813091599562893635287119587935, pe := [(5, 1), (7, 1), (185359, 1), (43200091376824987427932303612699, 1)], hprime := hprime_4725, heq := rfl },
  { C := 125067215, D := 65691648, P := 90085909751, Q := 85755264000, lo := 732069, hi := 1464135, k := 15390371230535, N0 := 126940816907538127699653714019717729465, pe := [(5, 1), (7, 1), (3626880483072517934275820400563363699, 1)], hprime := hprime_4726, heq := rfl },
  { C := 125067215, D := 65691648, P := 199987437047, Q := 190373561280, lo := 732076, hi := 1464148, k := 34165768264775, N0 := 625594584811934689147789240846263837625, pe := [(5, 3), (7, 1), (19, 1), (23, 1), (727, 1), (1361, 1), (1653525720509933123263303337, 1)], hprime := hprime_4727, heq := rfl },
  { C := 125067215, D := 65691648, P := 133853061743, Q := 127418424000, lo := 732158, hi := 1464313, k := 22864825448255, N0 := 280249063897579250722336710920795031745, pe := [(5, 1), (7, 1), (31, 1), (258294068108367973015978535410870997, 1)], hprime := hprime_4728, heq := rfl },
  { C := 125067215, D := 65691648, P := 68296939861, Q := 65013742080, lo := 732672, hi := 1465340, k := 11658326538565, N0 := 72960876188852544011506091378557224635, pe := [(5, 1), (7, 1), (2084596462538644114614459753673063561, 1)], hprime := hprime_4729, heq := rfl },
  { C := 125067215, D := 65691648, P := 199943111701, Q := 190331366400, lo := 733090, hi := 1466177, k := 34110937671685, N0 := 625317299978541337755970129588676024315, pe := [(5, 1), (7, 1), (23, 2), (250267, 1), (2801337443, 1), (48173445990291271241, 1)], hprime := hprime_4730, heq := rfl },
  { C := 125067215, D := 65691648, P := 133832519267, Q := 127398868800, lo := 733212, hi := 1466421, k := 22828458033395, N0 := 280163050105475870846683511804354510605, pe := [(5, 1), (7, 1), (34031, 1), (5478383, 1), (804745478839, 1), (53352793682249, 1)], hprime := hprime_4731, heq := rfl },
  { C := 125067215, D := 65691648, P := 199922653849, Q := 190311891840, lo := 733559, hi := 1467115, k := 34085631244105, N0 := 625189343093814804265984395459490138295, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (20543, 1), (160909159, 1), (12365664351818305703473, 1)], hprime := hprime_4732, heq := rfl },
  { C := 125067215, D := 65691648, P := 133822248029, Q := 127389091200, lo := 733740, hi := 1467477, k := 22810274325965, N0 := 280120048160048210802370849655674346035, pe := [(5, 1), (7, 1), (425932249529, 1), (18790382640150444357238969, 1)], hprime := hprime_4733, heq := rfl },
  { C := 125067215, D := 65691648, P := 122113036709, Q := 116242627200, lo := 7339480, hi := 14678956, k := 2080847855765, N0 := 233244321939396990058918028555110416235, pe := [(5, 1), (7, 1), (17, 1), (392007263763692420267089123622034313, 1)], hprime := hprime_4734, heq := rfl },
  { C := 125067215, D := 65691648, P := 199905605639, Q := 190295663040, lo := 733951, hi := 1467898, k := 34064542554455, N0 := 625082722358189342493938595974396683945, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (11589556361512734634169622619345447, 1)], hprime := hprime_4735, heq := rfl },
  { C := 125067215, D := 65691648, P := 90068685241, Q := 85738867200, lo := 734034, hi := 1468065, k := 15346238817385, N0 := 126892278678954537556971262645566110615, pe := [(5, 1), (7, 1), (17443, 1), (62791, 1), (53588527, 1), (3684700739, 1), (16763879501, 1)], hprime := hprime_4736, heq := rfl },
  { C := 125067215, D := 65691648, P := 65142827081, Q := 62011178880, lo := 7340824, hi := 14681645, k := 1109852739065, N0 := 66377397656301945150338695833334000135, pe := [(5, 1), (7, 1), (10559, 1), (1160462299037, 1), (154774122997413474767, 1)], hprime := hprime_4737, heq := rfl },
  { C := 125067215, D := 65691648, P := 2950161847, Q := 2808340480, lo := 734196, hi := 1468388, k := 502549075975, N0 := 136137958606021285209649173371922425, pe := [(5, 2), (23, 1), (389, 1), (2149681, 1), (283131226374028292602571, 1)], hprime := hprime_4738, heq := rfl },
  { C := 125067215, D := 65691648, P := 199891967071, Q := 190282680000, lo := 734264, hi := 1468525, k := 34047671602735, N0 := 624997432316221325456409651702907597265, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (18127, 1), (808128733077895926771249322183, 1)], hprime := hprime_4739, heq := rfl },
  { C := 125067215, D := 65691648, P := 133811976791, Q := 127379313600, lo := 734269, hi := 1468535, k := 22792090618535, N0 := 280077049515036570687067479113354245465, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (173, 1), (18741419, 1), (7641143972433618096593599, 1)], hprime := hprime_4740, heq := rfl },
  { C := 125067215, D := 65691648, P := 90065240339, Q := 85735587840, lo := 734428, hi := 1468854, k := 15337412334755, N0 := 126882572147021496906185653783891831645, pe := [(5, 1), (7, 2), (19, 1), (43, 1), (1297, 1), (8117, 1), (681949, 1), (88293028618638435913, 1)], hprime := hprime_4741, heq := rfl },
  { C := 125067215, D := 65691648, P := 23997675683, Q := 22844021760, lo := 7345769, hi := 14691534, k := 408578488115, N0 := 9007937760063409358754379728472443085, pe := [(5, 1), (7, 1), (43, 1), (83, 1), (376837791307, 1), (191362279129832952157, 1)], hprime := hprime_4742, heq := rfl },
  { C := 125067215, D := 65691648, P := 133805129299, Q := 127372795200, lo := 734622, hi := 1469241, k := 22779968146915, N0 := 280048385585259932792981505199785325085, pe := [(5, 1), (7, 1), (409, 1), (4831, 1), (70237, 1), (70054109, 1), (823010007900456833, 1)], hprime := hprime_4743, heq := rfl },
  { C := 125067215, D := 65691648, P := 199874918861, Q := 190266451200, lo := 734657, hi := 1469310, k := 34026582913085, N0 := 624890827946926744634633090509278334915, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (10933266170010090886792635648836993, 1)], hprime := hprime_4744, heq := rfl },
  { C := 125067215, D := 65691648, P := 199871509219, Q := 190263205440, lo := 734735, hi := 1469467, k := 34022365175155, N0 := 624869508164156553866962394156650095245, pe := [(5, 1), (7, 1), (23, 1), (478139, 1), (3293430628043, 1), (492936257605014017, 1)], hprime := hprime_4745, heq := rfl },
  { C := 125067215, D := 65691648, P := 34461990391, Q := 32805319680, lo := 734964, hi := 1469925, k := 5864332934215, N0 := 18576686972542814112598377250722988985, pe := [(5, 1), (7, 1), (67, 1), (51691, 1), (153253528337244737870122662643, 1)], hprime := hprime_4746, heq := rfl },
  { C := 125067215, D := 65691648, P := 18371498407, Q := 17488336320, lo := 734989, hi := 1469975, k := 3126137684215, N0 := 5279304451012298407866254345274949385, pe := [(5, 1), (7, 1), (13, 1), (89231, 1), (1531721, 1), (84892609715580277966297, 1)], hprime := hprime_4747, heq := rfl },
  { C := 125067215, D := 65691648, P := 133794858061, Q := 127363017600, lo := 735153, hi := 1470302, k := 22761784439485, N0 := 280005392440941659226026954001398664515, pe := [(5, 1), (7, 1), (13, 1), (28207132776127, 1), (21817051445370830138779, 1)], hprime := hprime_4748, heq := rfl },
  { C := 125067215, D := 65691648, P := 199844232083, Q := 190237239360, lo := 735364, hi := 1470725, k := 33988623271715, N0 := 624698962995059732485812213968795531485, pe := [(5, 1), (7, 1), (23, 1), (853, 1), (2087, 1), (435916616915411797902770213507, 1)], hprime := hprime_4749, heq := rfl },
  { C := 125067215, D := 65691648, P := 51996425213, Q := 49496832000, lo := 735776, hi := 1471549, k := 8838372580205, N0 := 42289691954716783320440241453605659795, pe := [(5, 1), (7, 1), (155368362859, 1), (7776852962584437879377843, 1)], hprime := hprime_4750, heq := rfl },
  { C := 125067215, D := 65691648, P := 28445763469, Q := 27078307200, lo := 735898, hi := 1471793, k := 4834419962365, N0 := 12656765603734951585886470915005189635, pe := [(5, 1), (7, 2), (17, 1), (10973, 1), (276937873016370348432159979603, 1)], hprime := hprime_4751, heq := rfl },
  { C := 125067215, D := 65691648, P := 199820364589, Q := 190214519040, lo := 735916, hi := 1471828, k := 33959099106205, N0 := 624549755066152708219286584311131012195, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (431, 1), (7681, 1), (621634023673429733427412817, 1)], hprime := hprime_4752, heq := rfl },
  { C := 125067215, D := 65691648, P := 10749429323, Q := 10232678400, lo := 735921, hi := 1471838, k := 1826833060955, N0 := 1807417011010112804092814301117787045, pe := [(5, 1), (7, 1), (51640486028860365831223265746222487, 1)], hprime := hprime_4753, heq := rfl },
  { C := 125067215, D := 65691648, P := 199810135663, Q := 190204781760, lo := 736152, hi := 1472301, k := 33946445892415, N0 := 624485814266350467659912965316905710785, pe := [(5, 1), (7, 1), (23, 1), (184087, 1), (1410364951, 1), (2987941360806224153501, 1)], hprime := hprime_4754, heq := rfl },
  { C := 125067215, D := 65691648, P := 591927373, Q := 563472000, lo := 736330, hi := 1472657, k := 100540335805, N0 := 5480553173514621085088901095504195, pe := [(5, 1), (7, 1), (13, 1), (317, 1), (1189933, 1), (31932375531230686720589, 1)], hprime := hprime_4755, heq := rfl },
  { C := 125067215, D := 65691648, P := 199793087453, Q := 190188552960, lo := 736547, hi := 1473091, k := 33925357202765, N0 := 624379253540604902705521039567180960435, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (587, 1), (2969, 1), (410281, 1), (57091214079514209106951, 1)], hprime := hprime_4756, heq := rfl },
  { C := 125067215, D := 65691648, P := 199789677811, Q := 190185307200, lo := 736626, hi := 1473249, k := 33921139464835, N0 := 624357942486544515111327270303333623165, pe := [(5, 1), (7, 1), (23, 1), (1129, 1), (438793, 1), (9651119, 1), (12907231, 1), (12568208433241, 1)], hprime := hprime_4757, heq := rfl },
  { C := 125067215, D := 65691648, P := 133764044347, Q := 127333684800, lo := 736749, hi := 1473495, k := 22707233317195, N0 := 279876432810482958099219050044399066805, pe := [(5, 1), (7, 1), (1877, 1), (3659, 1), (8291, 1), (44711, 1), (46187, 1), (179010133, 1), (379885691, 1)], hprime := hprime_4758, heq := rfl },
  { C := 125067215, D := 65691648, P := 68276143513, Q := 64993944960, lo := 736844, hi := 1473686, k := 11588776161865, N0 := 72916449366535278051814415368487505335, pe := [(5, 1), (7, 1), (38611, 1), (290243, 1), (611587, 1), (303966987173799777431, 1)], hprime := hprime_4759, heq := rfl },
  { C := 125067215, D := 65691648, P := 133760620601, Q := 127330425600, lo := 736927, hi := 1473851, k := 22701172081385, N0 := 279862105796218669045690000497154702615, pe := [(5, 1), (7, 1), (47, 1), (89, 1), (197, 1), (1553, 1), (4349, 1), (14891, 1), (261389, 1), (599831, 1), (615348323, 1)], hprime := hprime_4760, heq := rfl },
  { C := 125067215, D := 65691648, P := 51992930947, Q := 49493505600, lo := 737000, hi := 1473998, k := 8823093854995, N0 := 42284008142823040615957139704268193005, pe := [(5, 1), (7, 1), (39935280557, 1), (1064043359537, 1), (28430993620027, 1)], hprime := hprime_4761, heq := rfl },
  { C := 125067215, D := 65691648, P := 84639519689, Q := 80570595840, lo := 7373139, hi := 14746274, k := 1435702192505, N0 := 112055556659813647458492319302636213895, pe := [(5, 1), (7, 2), (185830769, 1), (2461215768953996744462201659, 1)], hprime := hprime_4762, heq := rfl },
  { C := 125067215, D := 65691648, P := 9575457709, Q := 9115142400, lo := 737422, hi := 1474841, k := 1624006439965, N0 := 1434189808716455379713959539744984035, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (71, 1), (313, 1), (23346929, 1), (164195428924572246463, 1)], hprime := hprime_4763, heq := rfl },
  { C := 125067215, D := 65691648, P := 6518345189, Q := 6204992640, lo := 737432, hi := 1474862, k := 1105502062805, N0 := 664602939820839899184623131150071595, pe := [(5, 1), (7, 1), (19, 1), (61, 1), (630535007804477, 1), (25983734724718219, 1)], hprime := hprime_4764, heq := rfl },
  { C := 125067215, D := 65691648, P := 199748762107, Q := 190146358080, lo := 737576, hi := 1475148, k := 33870526609675, N0 := 624102238206126724294802052175703508725, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (59, 1), (79, 1), (747595921, 1), (946773233528712011287, 1)], hprime := hprime_4765, heq := rfl },
  { C := 125067215, D := 65691648, P := 199741942823, Q := 190139866560, lo := 737734, hi := 1475465, k := 33862091133815, N0 := 624059625917804477676576056622887349385, pe := [(5, 1), (7, 1), (23, 1), (26609456063, 1), (29133603750892153005652139, 1)], hprime := hprime_4766, heq := rfl },
  { C := 125067215, D := 65691648, P := 122106189217, Q := 116236108800, lo := 7382074, hi := 14764145, k := 2068725384145, N0 := 233218164125518151592554147737616759855, pe := [(5, 1), (7, 1), (31, 1), (577, 1), (122921609, 1), (3030599760506237699343491, 1)], hprime := hprime_4767, heq := rfl },
  { C := 125067215, D := 65691648, P := 133733230633, Q := 127304352000, lo := 738353, hi := 1476703, k := 22652682194905, N0 := 279747502883768436333494770544640045095, pe := [(5, 1), (7, 1), (131, 1), (5323, 1), (305143, 1), (1004341664297, 1), (37401198686179, 1)], hprime := hprime_4768, heq := rfl },
  { C := 125067215, D := 65691648, P := 20302367741, Q := 19326384000, lo := 738471, hi := 1476939, k := 3438408952685, N0 := 6447345238944894265638606182419207315, pe := [(5, 1), (7, 1), (293207, 1), (628258752246208725833246641687, 1)], hprime := hprime_4769, heq := rfl },
  { C := 125067215, D := 65691648, P := 90027346417, Q := 85699514880, lo := 738796, hi := 1477590, k := 15240321025825, N0 := 126775824798998952058063347394907748575, pe := [(5, 2), (7, 1), (615824873, 1), (1176362495780043456404281513, 1)], hprime := hprime_4770, heq := rfl },
  { C := 125067215, D := 65691648, P := 8341093259, Q := 7940116800, lo := 738888, hi := 1477773, k := 1411850569115, N0 := 1088262087824789381578944275734198885, pe := [(5, 1), (7, 1), (6226469, 1), (1652637684109, 1), (3021662631323191, 1)], hprime := hprime_4771, heq := rfl },
  { C := 125067215, D := 65691648, P := 199690798193, Q := 190091180160, lo := 738926, hi := 1477849, k := 33798825064865, N0 := 623740080126658457398977265135914698335, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (131, 1), (619, 1), (32029, 1), (580213, 1), (11957669245103143193, 1)], hprime := hprime_4772, heq := rfl },
  { C := 125067215, D := 65691648, P := 199680569267, Q := 190081442880, lo := 739165, hi := 1478326, k := 33786171851075, N0 := 623676180788227781913619049813398683325, pe := [(5, 2), (7, 1), (23, 1), (82332039913, 1), (1882020706474379418908381, 1)], hprime := hprime_4773, heq := rfl },
  { C := 125067215, D := 65691648, P := 199666930699, Q := 190068459840, lo := 739483, hi := 1478964, k := 33769300899355, N0 := 623590986762067599784336303518499523045, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (62723, 1), (13745521, 1), (20965223821, 1), (481533394847, 1)], hprime := hprime_4774, heq := rfl },
  { C := 125067215, D := 65691648, P := 7093217177, Q := 6752229120, lo := 739636, hi := 1479269, k := 1199415227465, N0 := 786998780686647879378395293022686135, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (887, 1), (18055607, 1), (812036047705213540301, 1)], hprime := hprime_4775, heq := rfl },
  { C := 125067215, D := 65691648, P := 199649882489, Q := 190052231040, lo := 739882, hi := 1479762, k := 33748212209705, N0 := 623484502412532812597867489795607668695, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (116089, 1), (10701501953413, 1), (10566762972137573, 1)], hprime := hprime_4776, heq := rfl },
  { C := 125067215, D := 65691648, P := 133698993173, Q := 127271760000, lo := 740144, hi := 1480286, k := 22592069836805, N0 := 279604282247365844733343649167597363195, pe := [(5, 1), (7, 1), (7988693778496166992381247119074210377, 1)], hprime := hprime_4777, heq := rfl },
  { C := 125067215, D := 65691648, P := 1265556263, Q := 1204717920, lo := 740177, hi := 1480351, k := 213840646775, N0 := 25052464748820367213867767722847625, pe := [(5, 3), (7, 1), (17, 1), (23, 1), (4755556730159, 1), (15397998835525507, 1)], hprime := hprime_4778, heq := rfl },
  { C := 125067215, D := 65691648, P := 199636243921, Q := 190039248000, lo := 740202, hi := 1480401, k := 33731341257985, N0 := 623399321479437335228800134133879862015, pe := [(5, 1), (7, 1), (23, 1), (15641, 1), (444953, 1), (50366977, 1), (2209255292631925763, 1)], hprime := hprime_4779, heq := rfl },
  { C := 125067215, D := 65691648, P := 122102765471, Q := 116232849600, lo := 7403559, hi := 14807115, k := 2062664148335, N0 := 233205085768648069014207089263263275665, pe := [(5, 1), (7, 1), (19, 1), (61, 1), (9930337, 1), (639861700889, 1), (904766337073237, 1)], hprime := hprime_4780, heq := rfl },
  { C := 125067215, D := 65691648, P := 90013566809, Q := 85686397440, lo := 740398, hi := 1480794, k := 15205015095305, N0 := 126737018719372982254436777385019439095, pe := [(5, 1), (7, 1), (17, 1), (3769, 1), (56514564289113525534239640671029, 1)], hprime := hprime_4781, heq := rfl },
  { C := 125067215, D := 65691648, P := 1354590431, Q := 1289472000, lo := 740487, hi := 1480971, k := 228788892335, N0 := 28701431065712020633375486047587665, pe := [(5, 1), (23, 1), (239, 1), (3011209, 1), (346790275155586831195421, 1)], hprime := hprime_4782, heq := rfl },
  { C := 125067215, D := 65691648, P := 51982448149, Q := 49483526400, lo := 740700, hi := 1481397, k := 8777257679365, N0 := 42266958999039953429353171146091824635, pe := [(5, 1), (7, 1), (3001, 1), (1019119, 1), (4761076783, 1), (82934814732697393, 1)], hprime := hprime_4783, heq := rfl },
  { C := 125067215, D := 65691648, P := 7637663311, Q := 7270502400, lo := 740785, hi := 1481568, k := 1289473461535, N0 := 912448924378666289423379088028234465, pe := [(5, 1), (7, 1), (23, 1), (569, 1), (1992050834260097347254918377077, 1)], hprime := hprime_4784, heq := rfl },
  { C := 125067215, D := 65691648, P := 6802780987, Q := 6475754880, lo := 741170, hi := 1482337, k := 1147923443275, N0 := 723869907386646377036971539069555125, pe := [(5, 3), (7, 1), (23, 1), (35968691050268142958358834239481, 1)], hprime := hprime_4785, heq := rfl },
  { C := 125067215, D := 65691648, P := 199585099291, Q := 189990561600, lo := 741403, hi := 1482802, k := 33668075189035, N0 := 623079944807043751437316804992037194965, pe := [(5, 1), (7, 1), (23, 1), (113089, 1), (359479, 1), (557987, 1), (14290541, 1), (2387708209169, 1)], hprime := hprime_4786, heq := rfl },
  { C := 125067215, D := 65691648, P := 90003232103, Q := 85676559360, lo := 741605, hi := 1483207, k := 15178535647415, N0 := 126707918057896375723844934823649363785, pe := [(5, 1), (7, 1), (3707708772934039, 1), (976405228116338737109, 1)], hprime := hprime_4787, heq := rfl },
  { C := 125067215, D := 65691648, P := 68251881107, Q := 64970848320, lo := 741776, hi := 1483550, k := 11507634055715, N0 := 72864635174442299041874576925985297885, pe := [(5, 1), (7, 1), (39748901, 1), (52374950423655234458557430611, 1)], hprime := hprime_4788, heq := rfl },
  { C := 125067215, D := 65691648, P := 174749266963, Q := 166348445760, lo := 7418491, hi := 14836978, k := 2946072106915, N0 := 477658754613217329120794262254892296285, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (557, 1), (967, 1), (8139493639597, 1), (2879684748569897, 1)], hprime := hprime_4789, heq := rfl },
  { C := 125067215, D := 65691648, P := 10744911451, Q := 10228377600, lo := 741951, hi := 1483900, k := 1811222390635, N0 := 1805898033640656843200576027816073365, pe := [(5, 1), (7, 1), (47, 1), (157, 1), (96847, 1), (141268843, 1), (511087324208900921, 1)], hprime := hprime_4790, heq := rfl },
  { C := 125067215, D := 65691648, P := 12673048709, Q := 12063824640, lo := 742043, hi := 1484084, k := 2135975238005, N0 := 2512174202849295754557185449656608395, pe := [(5, 1), (7, 1), (83, 1), (864775973442098366456862461155459, 1)], hprime := hprime_4791, heq := rfl },
  { C := 125067215, D := 65691648, P := 199554412513, Q := 189961349760, lo := 742125, hi := 1484248, k := 33630115547665, N0 := 622888358082801715443072979406445655535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (498469, 1), (119407835695489501024726911971, 1)], hprime := hprime_4792, heq := rfl },
  { C := 125067215, D := 65691648, P := 133661331967, Q := 127235908800, lo := 742126, hi := 1484249, k := 22525396242895, N0 := 279446781902661916395463324601137901105, pe := [(5, 1), (7, 1), (13, 1), (127, 1), (39932529803, 1), (121103632667424135925451, 1)], hprime := hprime_4793, heq := rfl },
  { C := 125067215, D := 65691648, P := 17563025393, Q := 16718728320, lo := 742400, hi := 1484797, k := 2958733352225, N0 := 4824876502421652675051129563756094175, pe := [(5, 2), (7, 1), (17729, 1), (1555120022053182493590365926289, 1)], hprime := hprime_4794, heq := rfl },
  { C := 125067215, D := 65691648, P := 89996342299, Q := 85670000640, lo := 742412, hi := 1484820, k := 15160882682155, N0 := 126688519473218100333035175471329388245, pe := [(5, 1), (7, 1), (29, 1), (41081, 1), (89649261199, 1), (33890930822627757157, 1)], hprime := hprime_4795, heq := rfl },
  { C := 125067215, D := 65691648, P := 199537364303, Q := 189945120960, lo := 742528, hi := 1485052, k := 33609026858015, N0 := 622781933743146825074258039418922505185, pe := [(5, 1), (7, 1), (23, 1), (23506229, 1), (32912218872631369912921476473, 1)], hprime := hprime_4796, heq := rfl },
  { C := 125067215, D := 65691648, P := 199533954661, Q := 189941875200, lo := 742608, hi := 1485213, k := 33604809120085, N0 := 622760649966304572397179667307515487915, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (3559, 1), (12671, 1), (38567, 1), (23410837215158390804699, 1)], hprime := hprime_4797, heq := rfl },
  { C := 125067215, D := 65691648, P := 199527135377, Q := 189935383680, lo := 742769, hi := 1485536, k := 33596373644225, N0 := 622718083503708792439707538970799066175, pe := [(5, 2), (7, 1), (23, 1), (40387, 1), (95200298332057, 1), (40238861936878853, 1)], hprime := hprime_4798, heq := rfl },
  { C := 125067215, D := 65691648, P := 199503267883, Q := 189912663360, lo := 743334, hi := 1486664, k := 33566849478715, N0 := 622569112341055179253743556596316524485, pe := [(5, 1), (7, 1), (23, 1), (5289542023, 1), (681151582099, 1), (214649483761901, 1)], hprime := hprime_4799, heq := rfl }]
