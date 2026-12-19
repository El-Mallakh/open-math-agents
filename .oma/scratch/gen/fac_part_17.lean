-- fac_part_17.lean (t387): gap-table entries 6800..7199 (400 entries).
-- hprime_6800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_6800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (13553, 1), (577690991054406726401871331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP1.primeP13553
  · exact FacP27.primeP577690991054406726401871331

private theorem hprime_6801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (5109441183755006868655250721113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP5109441183755006868655250721113

private theorem hprime_6802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3347, 1), (87878581915064959021176557141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3347
  · exact FacP28.primeP87878581915064959021176557141

private theorem hprime_6803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2058867796551683277023871168505439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2058867796551683277023871168505439

private theorem hprime_6804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22447, 1), (91716011111324425307251188047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP22447
  · exact FacP28.primeP91716011111324425307251188047

private theorem hprime_6805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (83, 1), (1459, 1), (3467, 1), (7147223, 1), (761443091759957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1459
  · exact FacP0.primeP3467
  · exact FacP7.primeP7147223
  · exact FacP18.primeP761443091759957

private theorem hprime_6806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1157940761, 1), (93554252073413887422571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP1157940761
  · exact FacP24.primeP93554252073413887422571

private theorem hprime_6807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (112501, 1), (3635878921, 1), (5031676129402811879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP112501
  · exact FacP12.primeP3635878921
  · exact FacP22.primeP5031676129402811879

private theorem hprime_6808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (29, 1), (31, 1), (53, 1), (207629, 1), (17309107350331642504357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP207629
  · exact FacP24.primeP17309107350331642504357

private theorem hprime_6809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (89655197, 1), (115262731819, 1), (357547628159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP9.primeP89655197
  · exact FacP14.primeP115262731819
  · exact FacP15.primeP357547628159

private theorem hprime_6810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9049, 1), (10181, 1), (128519, 1), (173791463393351766199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9049
  · exact FacP1.primeP10181
  · exact FacP3.primeP128519
  · exact FacP23.primeP173791463393351766199

private theorem hprime_6811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (72901, 1), (111959, 1), (217885139442289825643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP3.primeP72901
  · exact FacP3.primeP111959
  · exact FacP23.primeP217885139442289825643

private theorem hprime_6812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1458533, 1), (152709897221784692724799369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1458533
  · exact FacP26.primeP152709897221784692724799369

private theorem hprime_6813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (15737, 1), (2987443, 1), (87686215877914325821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP1.primeP15737
  · exact FacP7.primeP2987443
  · exact FacP23.primeP87686215877914325821

private theorem hprime_6814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (3784199, 1), (468953042535958315125149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP3784199
  · exact FacP25.primeP468953042535958315125149

private theorem hprime_6815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2056735405838424062037359596031939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2056735405838424062037359596031939

private theorem hprime_6816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (791334247073, 1), (4931637828941214529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP15.primeP791334247073
  · exact FacP22.primeP4931637828941214529

private theorem hprime_6817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (202381, 1), (962809554823, 1), (245442531313871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP4.primeP202381
  · exact FacP15.primeP962809554823
  · exact FacP18.primeP245442531313871

private theorem hprime_6818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (12479658683581, 1), (78874612195708751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP16.primeP12479658683581
  · exact FacP20.primeP78874612195708751

private theorem hprime_6819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (15692134540438704332226659132839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP15692134540438704332226659132839

private theorem hprime_6820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (587, 1), (84358523, 1), (509175973, 1), (11646719911219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP9.primeP84358523
  · exact FacP11.primeP509175973
  · exact FacP16.primeP11646719911219

private theorem hprime_6821 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (6619, 1), (185881803040340006347834601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP6619
  · exact FacP26.primeP185881803040340006347834601

private theorem hprime_6822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (229, 1), (257, 1), (105137, 1), (164194347217942960313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP257
  · exact FacP3.primeP105137
  · exact FacP23.primeP164194347217942960313

private theorem hprime_6823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2824291, 1), (727657704653075149287222979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2824291
  · exact FacP27.primeP727657704653075149287222979

private theorem hprime_6824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13544778274429, 1), (21671629923399952813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP13544778274429
  · exact FacP22.primeP21671629923399952813

private theorem hprime_6825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (157, 1), (117041, 1), (109437997, 1), (6766208796971881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP157
  · exact FacP3.primeP117041
  · exact FacP10.primeP109437997
  · exact FacP19.primeP6766208796971881

private theorem hprime_6826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (241, 1), (2003, 1), (100559, 1), (919075589, 1), (29201799259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP241
  · exact FacP0.primeP2003
  · exact FacP3.primeP100559
  · exact FacP11.primeP919075589
  · exact FacP13.primeP29201799259

private theorem hprime_6827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 3), (53, 2), (191, 1), (367, 1), (42372702137, 1), (11032067919619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP367
  · exact FacP13.primeP42372702137
  · exact FacP16.primeP11032067919619

private theorem hprime_6828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27179, 1), (75579311401975737198547546091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27179
  · exact FacP28.primeP75579311401975737198547546091

private theorem hprime_6829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (113, 1), (491, 1), (1121173, 1), (5182427, 1), (219704666263097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP491
  · exact FacP6.primeP1121173
  · exact FacP7.primeP5182427
  · exact FacP18.primeP219704666263097

private theorem hprime_6830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (669856259, 1), (3065700009131667333764321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP669856259
  · exact FacP25.primeP3065700009131667333764321

private theorem hprime_6831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1169149, 1), (16414371699858253026137413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP6.primeP1169149
  · exact FacP26.primeP16414371699858253026137413

private theorem hprime_6832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (28219, 1), (113209757, 1), (37807544827064234819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP28219
  · exact FacP10.primeP113209757
  · exact FacP22.primeP37807544827064234819

private theorem hprime_6833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (209762717224729, 1), (9788313901830785521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP209762717224729
  · exact FacP22.primeP9788313901830785521

private theorem hprime_6834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (81868147, 1), (83316247595814720986797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP9.primeP81868147
  · exact FacP24.primeP83316247595814720986797

private theorem hprime_6835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2441284749425387, 1), (840848250770856947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2441284749425387
  · exact FacP21.primeP840848250770856947

private theorem hprime_6836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1326420762334121, 1), (1175205996569986009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1326420762334121
  · exact FacP21.primeP1175205996569986009

private theorem hprime_6837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1381, 1), (24593, 1), (418133065291200588259069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP1381
  · exact FacP1.primeP24593
  · exact FacP25.primeP418133065291200588259069

private theorem hprime_6838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (157840142317913921377444789664443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP157840142317913921377444789664443

private theorem hprime_6839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (40830367, 1), (11962710551770152410177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP9.primeP40830367
  · exact FacP24.primeP11962710551770152410177

private theorem hprime_6840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14851, 1), (4643329839349, 1), (29754355320461311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14851
  · exact FacP16.primeP4643329839349
  · exact FacP20.primeP29754355320461311

private theorem hprime_6841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (11041194876949, 1), (5994454425013591781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP11041194876949
  · exact FacP22.primeP5994454425013591781

private theorem hprime_6842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (3845294626211, 1), (585649398322010809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP16.primeP3845294626211
  · exact FacP21.primeP585649398322010809

private theorem hprime_6843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (7151, 1), (255197, 1), (6556603, 1), (306703882364531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP7151
  · exact FacP4.primeP255197
  · exact FacP7.primeP6556603
  · exact FacP18.primeP306703882364531

private theorem hprime_6844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (281, 1), (45197, 1), (5569249178260864444243163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP2.primeP45197
  · exact FacP26.primeP5569249178260864444243163

private theorem hprime_6845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4321346507, 1), (46118032049, 1), (10291309329373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4321346507
  · exact FacP14.primeP46118032049
  · exact FacP16.primeP10291309329373

private theorem hprime_6846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (154824361, 1), (13243801573157136475140869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP154824361
  · exact FacP26.primeP13243801573157136475140869

private theorem hprime_6847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2273, 1), (124898520899, 1), (147392064961392533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2273
  · exact FacP14.primeP124898520899
  · exact FacP20.primeP147392064961392533

private theorem hprime_6848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (84961, 1), (8412031, 1), (2868564950794842524899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP84961
  · exact FacP7.primeP8412031
  · exact FacP24.primeP2868564950794842524899

private theorem hprime_6849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (2010714779, 1), (8904671393, 1), (184966360973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP12.primeP2010714779
  · exact FacP13.primeP8904671393
  · exact FacP14.primeP184966360973

private theorem hprime_6850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (1575521636258722479053803614709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP28.primeP1575521636258722479053803614709

private theorem hprime_6851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6905229803, 1), (225714635165579851171663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP6905229803
  · exact FacP25.primeP225714635165579851171663

private theorem hprime_6852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (419, 1), (1770799, 1), (25811764061250309823267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP419
  · exact FacP6.primeP1770799
  · exact FacP24.primeP25811764061250309823267

private theorem hprime_6853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (571, 1), (489491640343, 1), (12884454813080387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP0.primeP571
  · exact FacP15.primeP489491640343
  · exact FacP19.primeP12884454813080387

private theorem hprime_6854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3014567, 1), (4425677159, 1), (153584248845409013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3014567
  · exact FacP12.primeP4425677159
  · exact FacP20.primeP153584248845409013

private theorem hprime_6855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (45863, 1), (369247, 1), (5023872923, 1), (23090442521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP45863
  · exact FacP4.primeP369247
  · exact FacP12.primeP5023872923
  · exact FacP13.primeP23090442521

private theorem hprime_6856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (14285459, 1), (5505001331, 1), (174822175374029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP8.primeP14285459
  · exact FacP12.primeP5505001331
  · exact FacP18.primeP174822175374029

private theorem hprime_6857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1124394043, 1), (1821828647044861805734973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1124394043
  · exact FacP25.primeP1821828647044861805734973

private theorem hprime_6858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5471, 1), (16278515818756391764617361123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP5471
  · exact FacP27.primeP16278515818756391764617361123

private theorem hprime_6859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (109, 1), (1289, 1), (64399, 1), (1950409, 1), (91310579879969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1289
  · exact FacP2.primeP64399
  · exact FacP6.primeP1950409
  · exact FacP17.primeP91310579879969

private theorem hprime_6860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (143629691147, 1), (171792224012835873959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP14.primeP143629691147
  · exact FacP23.primeP171792224012835873959

private theorem hprime_6861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (599, 1), (1443407218249, 1), (338366238559784977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP15.primeP1443407218249
  · exact FacP21.primeP338366238559784977

private theorem hprime_6862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1361, 1), (11069, 1), (135922850611305530021183971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP1.primeP11069
  · exact FacP26.primeP135922850611305530021183971

private theorem hprime_6863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9689599357, 1), (14150466223, 1), (14933066472869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9689599357
  · exact FacP13.primeP14150466223
  · exact FacP17.primeP14933066472869

private theorem hprime_6864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (331, 1), (1069, 1), (8341836023317, 1), (18206422991357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP1069
  · exact FacP16.primeP8341836023317
  · exact FacP17.primeP18206422991357

private theorem hprime_6865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (863, 1), (8867, 1), (246469, 1), (63831441833044850873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP0.primeP8867
  · exact FacP4.primeP246469
  · exact FacP22.primeP63831441833044850873

private theorem hprime_6866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5922883, 1), (345514916625019170259566683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5922883
  · exact FacP27.primeP345514916625019170259566683

private theorem hprime_6867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (222629318743899810570511567866287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP222629318743899810570511567866287

private theorem hprime_6868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (347, 1), (13999, 1), (2685382050389, 1), (5408507725463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP1.primeP13999
  · exact FacP16.primeP2685382050389
  · exact FacP16.primeP5408507725463

private theorem hprime_6869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (53993, 1), (301510502467, 1), (372889118695447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP2.primeP53993
  · exact FacP15.primeP301510502467
  · exact FacP18.primeP372889118695447

private theorem hprime_6870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1873, 1), (3142627, 1), (11983143193289148186871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP7.primeP3142627
  · exact FacP24.primeP11983143193289148186871

private theorem hprime_6871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (4745481617035936934133420146369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP29.primeP4745481617035936934133420146369

private theorem hprime_6872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (35198039, 1), (106183577, 1), (4176959769523823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP9.primeP35198039
  · exact FacP9.primeP106183577
  · exact FacP19.primeP4176959769523823

private theorem hprime_6873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (72271, 1), (4737788357, 1), (24782338496382667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP3.primeP72271
  · exact FacP12.primeP4737788357
  · exact FacP20.primeP24782338496382667

private theorem hprime_6874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23327289283043, 1), (490296993373728449201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP23327289283043
  · exact FacP23.primeP490296993373728449201

private theorem hprime_6875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (52290731274427, 1), (39098246856986980807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP52290731274427
  · exact FacP22.primeP39098246856986980807

private theorem hprime_6876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5630501663, 1), (12520216160356173916117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP12.primeP5630501663
  · exact FacP24.primeP12520216160356173916117

private theorem hprime_6877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 2), (211, 1), (25247318766129583745145840647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP211
  · exact FacP28.primeP25247318766129583745145840647

private theorem hprime_6878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (440177, 1), (4643505369968704177781320267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP440177
  · exact FacP27.primeP4643505369968704177781320267

private theorem hprime_6879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (383, 1), (449, 1), (287503, 1), (1094029, 1), (347086794287537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP383
  · exact FacP0.primeP449
  · exact FacP4.primeP287503
  · exact FacP6.primeP1094029
  · exact FacP18.primeP347086794287537

private theorem hprime_6880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (2747168629, 1), (137017534788251158229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP89
  · exact FacP12.primeP2747168629
  · exact FacP23.primeP137017534788251158229

private theorem hprime_6881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1040405843, 1), (1964129705292721463586673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1040405843
  · exact FacP25.primeP1964129705292721463586673

private theorem hprime_6882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2671, 1), (13948490787533, 1), (2886532295454617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2671
  · exact FacP17.primeP13948490787533
  · exact FacP19.primeP2886532295454617

private theorem hprime_6883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (1567, 1), (4229801969, 1), (156998801304693311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1567
  · exact FacP12.primeP4229801969
  · exact FacP20.primeP156998801304693311

private theorem hprime_6884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (46589, 1), (2027257, 1), (43867355721603986381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP46589
  · exact FacP6.primeP2027257
  · exact FacP22.primeP43867355721603986381

private theorem hprime_6885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (521, 1), (65423, 1), (470621777, 1), (6701598564967591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP2.primeP65423
  · exact FacP11.primeP470621777
  · exact FacP19.primeP6701598564967591

private theorem hprime_6886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (8641, 1), (553526607098839658393914627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP8641
  · exact FacP27.primeP553526607098839658393914627

private theorem hprime_6887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (151, 1), (797, 1), (140847576641, 1), (298955966371289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP797
  · exact FacP14.primeP140847576641
  · exact FacP18.primeP298955966371289

private theorem hprime_6888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167, 1), (523914160807, 1), (752864444308662281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP15.primeP523914160807
  · exact FacP21.primeP752864444308662281

private theorem hprime_6889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (286541, 1), (2841823, 1), (2507337099947164364923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP286541
  · exact FacP6.primeP2841823
  · exact FacP23.primeP2507337099947164364923

private theorem hprime_6890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5693, 1), (15383, 1), (278817478439, 1), (11944127478797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5693
  · exact FacP1.primeP15383
  · exact FacP15.primeP278817478439
  · exact FacP16.primeP11944127478797

private theorem hprime_6891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4241, 1), (2519673505534117208203922339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4241
  · exact FacP27.primeP2519673505534117208203922339

private theorem hprime_6892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (70377068810314516807990487525741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP70377068810314516807990487525741

private theorem hprime_6893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20420209523179933, 1), (99927561791432633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP20420209523179933
  · exact FacP20.primeP99927561791432633

private theorem hprime_6894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (593, 1), (296753, 1), (46516232909, 1), (35609673275317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP4.primeP296753
  · exact FacP14.primeP46516232909
  · exact FacP17.primeP35609673275317

private theorem hprime_6895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (12268231, 1), (1269453854037026925829999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP8.primeP12268231
  · exact FacP25.primeP1269453854037026925829999

private theorem hprime_6896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (217235687, 1), (9391225031308916866989857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP217235687
  · exact FacP26.primeP9391225031308916866989857

private theorem hprime_6897 : ∀ q e, (q, e) ∈ [(5, 4), (7, 2), (13446234224921182449823854073337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP29.primeP13446234224921182449823854073337

private theorem hprime_6898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19227619, 1), (106096925852671671887998531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP19227619
  · exact FacP26.primeP106096925852671671887998531

private theorem hprime_6899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (379, 1), (4929469, 1), (83978917112022907393093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP7.primeP4929469
  · exact FacP24.primeP83978917112022907393093

private theorem hprime_6900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (487, 1), (598298067387018354300933068021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP28.primeP598298067387018354300933068021

private theorem hprime_6901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (397, 1), (1657, 1), (1063649, 1), (937606391, 1), (28521308791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP397
  · exact FacP0.primeP1657
  · exact FacP6.primeP1063649
  · exact FacP11.primeP937606391
  · exact FacP13.primeP28521308791

private theorem hprime_6902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (514585009, 1), (59152187770492788606913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP11.primeP514585009
  · exact FacP24.primeP59152187770492788606913

private theorem hprime_6903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2657, 1), (767543182733382243202219343977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP28.primeP767543182733382243202219343977

private theorem hprime_6904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (13027506365143, 1), (12040360649282405351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP13027506365143
  · exact FacP22.primeP12040360649282405351

private theorem hprime_6905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15881, 1), (7010317, 1), (17227337, 1), (1063127551916411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15881
  · exact FacP7.primeP7010317
  · exact FacP8.primeP17227337
  · exact FacP18.primeP1063127551916411

private theorem hprime_6906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (439, 1), (3709, 1), (878159, 1), (75046259648780105459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP3709
  · exact FacP5.primeP878159
  · exact FacP22.primeP75046259648780105459

private theorem hprime_6907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1769528824919041, 1), (23513380320803171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1769528824919041
  · exact FacP20.primeP23513380320803171

private theorem hprime_6908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (257, 1), (557, 1), (837702256089413452107912533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP557
  · exact FacP27.primeP837702256089413452107912533

private theorem hprime_6909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2038458174616542869885020538225059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2038458174616542869885020538225059

private theorem hprime_6910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (646810211, 1), (51673945511, 1), (1967281464559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP646810211
  · exact FacP14.primeP51673945511
  · exact FacP16.primeP1967281464559

private theorem hprime_6911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (36643, 1), (43691669530709986820237981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP36643
  · exact FacP26.primeP43691669530709986820237981

private theorem hprime_6912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1861, 1), (15107, 1), (1685711059573936835243369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1861
  · exact FacP1.primeP15107
  · exact FacP25.primeP1685711059573936835243369

private theorem hprime_6913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (291056734329047388973756222834627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP291056734329047388973756222834627

private theorem hprime_6914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (40433, 1), (19891660277748575753407801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP40433
  · exact FacP26.primeP19891660277748575753407801

private theorem hprime_6915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1557786729513426705635207420432789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1557786729513426705635207420432789

private theorem hprime_6916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (149, 1), (151, 1), (20719, 1), (27242147, 1), (2393831242960961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP149
  · exact FacP0.primeP151
  · exact FacP1.primeP20719
  · exact FacP8.primeP27242147
  · exact FacP19.primeP2393831242960961

private theorem hprime_6917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2576206358328301, 1), (790561922773789139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2576206358328301
  · exact FacP21.primeP790561922773789139

private theorem hprime_6918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (19, 1), (53, 1), (107, 1), (167, 1), (397, 1), (12809, 1), (762517631467496899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP167
  · exact FacP0.primeP397
  · exact FacP1.primeP12809
  · exact FacP21.primeP762517631467496899

private theorem hprime_6919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (557, 1), (4801, 1), (72949, 1), (216899, 1), (1552293234701527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP0.primeP4801
  · exact FacP3.primeP72949
  · exact FacP4.primeP216899
  · exact FacP19.primeP1552293234701527

private theorem hprime_6920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (1967593, 1), (9221998883, 1), (54977822542891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP6.primeP1967593
  · exact FacP13.primeP9221998883
  · exact FacP17.primeP54977822542891

private theorem hprime_6921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2035865022815044356110397066250639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2035865022815044356110397066250639

private theorem hprime_6922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (25136875104977, 1), (224347953880701037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP25136875104977
  · exact FacP20.primeP224347953880701037

private theorem hprime_6923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5233, 1), (139967, 1), (280699, 1), (9899908380383088731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5233
  · exact FacP3.primeP139967
  · exact FacP4.primeP280699
  · exact FacP22.primeP9899908380383088731

private theorem hprime_6924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8501, 1), (2840093, 1), (84298668026272392140473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8501
  · exact FacP6.primeP2840093
  · exact FacP24.primeP84298668026272392140473

private theorem hprime_6925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (355007, 1), (778343297113, 1), (7365151137225799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP355007
  · exact FacP15.primeP778343297113
  · exact FacP19.primeP7365151137225799

private theorem hprime_6926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (6628667770834704277417117255937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP29.primeP6628667770834704277417117255937

private theorem hprime_6927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (971, 1), (18701, 1), (16006895131196471332141937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP1.primeP18701
  · exact FacP26.primeP16006895131196471332141937

private theorem hprime_6928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3593, 1), (194263, 1), (200866933, 1), (14510525932955047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3593
  · exact FacP4.primeP194263
  · exact FacP10.primeP200866933
  · exact FacP19.primeP14510525932955047

private theorem hprime_6929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (510246251617, 1), (19637942899457374439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP15.primeP510246251617
  · exact FacP22.primeP19637942899457374439

private theorem hprime_6930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1268502133823917, 1), (1603512202598689967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1268502133823917
  · exact FacP21.primeP1603512202598689967

private theorem hprime_6931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (32537083, 1), (317130703213, 1), (28157768179103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP32537083
  · exact FacP15.primeP317130703213
  · exact FacP17.primeP28157768179103

private theorem hprime_6932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2999, 1), (4889, 1), (10500799, 1), (1886596031021498893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2999
  · exact FacP0.primeP4889
  · exact FacP8.primeP10500799
  · exact FacP21.primeP1886596031021498893

private theorem hprime_6933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1709, 1), (273520043843, 1), (255862877267277271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1709
  · exact FacP15.primeP273520043843
  · exact FacP21.primeP255862877267277271

private theorem hprime_6934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (150217, 1), (39388747, 1), (343614132698408478161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP150217
  · exact FacP9.primeP39388747
  · exact FacP23.primeP343614132698408478161

private theorem hprime_6935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4567, 1), (18394847, 1), (111001081, 1), (2449633386199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP4567
  · exact FacP8.primeP18394847
  · exact FacP10.primeP111001081
  · exact FacP16.primeP2449633386199

private theorem hprime_6936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (3617, 1), (1531282999859177344809435851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP3617
  · exact FacP27.primeP1531282999859177344809435851

private theorem hprime_6937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (434873, 1), (10693019615401085047305739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP434873
  · exact FacP26.primeP10693019615401085047305739

private theorem hprime_6938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (174067, 1), (13520921, 1), (863318811902073657737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP174067
  · exact FacP8.primeP13520921
  · exact FacP23.primeP863318811902073657737

private theorem hprime_6939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (5288856799, 1), (1594005853344287542171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP12.primeP5288856799
  · exact FacP23.primeP1594005853344287542171

private theorem hprime_6940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33452289837679, 1), (60730850319701739971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP33452289837679
  · exact FacP22.primeP60730850319701739971

private theorem hprime_6941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (52392206066164885653401335304191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP52392206066164885653401335304191

private theorem hprime_6942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1200991486699, 1), (11349230449039733189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP15.primeP1200991486699
  · exact FacP22.primeP11349230449039733189

private theorem hprime_6943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (883, 1), (7489, 1), (3975042410051, 1), (11036798250251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP0.primeP7489
  · exact FacP16.primeP3975042410051
  · exact FacP16.primeP11036798250251

private theorem hprime_6944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1695041, 1), (725034856223, 1), (97191680862119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP1695041
  · exact FacP15.primeP725034856223
  · exact FacP17.primeP97191680862119

private theorem hprime_6945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (115213310422208830069995214609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP263
  · exact FacP28.primeP115213310422208830069995214609

private theorem hprime_6946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (84691, 1), (23970614330147998059012937099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP84691
  · exact FacP28.primeP23970614330147998059012937099

private theorem hprime_6947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (23600081829403, 1), (6616464716014448951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP23600081829403
  · exact FacP22.primeP6616464716014448951

private theorem hprime_6948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (87603318228973, 1), (11949071194953947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP17.primeP87603318228973
  · exact FacP19.primeP11949071194953947

private theorem hprime_6949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (197, 1), (78646284410052177250366580887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP197
  · exact FacP28.primeP78646284410052177250366580887

private theorem hprime_6950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2557, 1), (15080797, 1), (9300474259, 1), (332830235407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2557
  · exact FacP8.primeP15080797
  · exact FacP13.primeP9300474259
  · exact FacP15.primeP332830235407

private theorem hprime_6951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (171586824673129, 1), (11821702005232094821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP171586824673129
  · exact FacP22.primeP11821702005232094821

private theorem hprime_6952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (83, 1), (21757, 1), (75503, 1), (2117239, 1), (18638158618741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP21757
  · exact FacP3.primeP75503
  · exact FacP6.primeP2117239
  · exact FacP17.primeP18638158618741

private theorem hprime_6953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1061, 1), (31481, 1), (503648813, 1), (1126755505583069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP1061
  · exact FacP2.primeP31481
  · exact FacP11.primeP503648813
  · exact FacP18.primeP1126755505583069

private theorem hprime_6954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (204433999157, 1), (1417192468658180009491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP204433999157
  · exact FacP23.primeP1417192468658180009491

private theorem hprime_6955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2027860260954705788525406852599959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2027860260954705788525406852599959

private theorem hprime_6956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (109, 1), (432631248456094780566301033207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP432631248456094780566301033207

private theorem hprime_6957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (275591, 1), (387230020971720726261175391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP275591
  · exact FacP27.primeP387230020971720726261175391

private theorem hprime_6958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (4943, 1), (13711, 1), (101282393, 1), (414281967829777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP4943
  · exact FacP1.primeP13711
  · exact FacP9.primeP101282393
  · exact FacP18.primeP414281967829777

private theorem hprime_6959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (12689, 1), (1413914140674350612394948437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP12689
  · exact FacP27.primeP1413914140674350612394948437

private theorem hprime_6960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (587459, 1), (84163827497784148845402361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP5.primeP587459
  · exact FacP26.primeP84163827497784148845402361

private theorem hprime_6961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (1804984812325932934951903678793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP28.primeP1804984812325932934951903678793

private theorem hprime_6962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6234047377, 1), (41545324159, 1), (7822448381113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP6234047377
  · exact FacP13.primeP41545324159
  · exact FacP16.primeP7822448381113

private theorem hprime_6963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (11593, 1), (1920315247282264752309750403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11593
  · exact FacP27.primeP1920315247282264752309750403

private theorem hprime_6964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (2081, 1), (1160292053449967629080863321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP2081
  · exact FacP27.primeP1160292053449967629080863321

private theorem hprime_6965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (5428693, 1), (779014182086284433600947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP7.primeP5428693
  · exact FacP25.primeP779014182086284433600947

private theorem hprime_6966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (743, 1), (19181, 1), (332861086290128797463099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP743
  · exact FacP1.primeP19181
  · exact FacP25.primeP332861086290128797463099

private theorem hprime_6967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (27437, 1), (16214362810936227556311619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP27437
  · exact FacP26.primeP16214362810936227556311619

private theorem hprime_6968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28429, 1), (71234203190199325582899057671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP28429
  · exact FacP28.primeP71234203190199325582899057671

private theorem hprime_6969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (38506327439, 1), (7512823959128971543343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP38506327439
  · exact FacP24.primeP7512823959128971543343

private theorem hprime_6970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4253, 1), (20849, 1), (119563, 1), (31950829, 1), (31290637541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4253
  · exact FacP1.primeP20849
  · exact FacP3.primeP119563
  · exact FacP9.primeP31950829
  · exact FacP13.primeP31290637541

private theorem hprime_6971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (167, 1), (227, 1), (1187, 1), (2526383, 1), (110531711, 1), (1477377949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP167
  · exact FacP0.primeP227
  · exact FacP0.primeP1187
  · exact FacP6.primeP2526383
  · exact FacP10.primeP110531711
  · exact FacP11.primeP1477377949

private theorem hprime_6972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (991, 1), (21817, 1), (102437, 1), (29458340702708828371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP1.primeP21817
  · exact FacP3.primeP102437
  · exact FacP22.primeP29458340702708828371

private theorem hprime_6973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (92039723, 1), (3209060080951924667969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP9.primeP92039723
  · exact FacP24.primeP3209060080951924667969

private theorem hprime_6974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (67, 1), (241, 1), (553654533199, 1), (2485838868852293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP241
  · exact FacP15.primeP553654533199
  · exact FacP19.primeP2485838868852293

private theorem hprime_6975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (1224854848761123129702451969829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP28.primeP1224854848761123129702451969829

private theorem hprime_6976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (92219, 1), (2094955276879, 1), (10466451492947059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP92219
  · exact FacP16.primeP2094955276879
  · exact FacP19.primeP10466451492947059

private theorem hprime_6977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (427220571881, 1), (77588226111354667199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP15.primeP427220571881
  · exact FacP22.primeP77588226111354667199

private theorem hprime_6978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (59617, 1), (4072463, 1), (10175600443, 1), (630134537413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP59617
  · exact FacP7.primeP4072463
  · exact FacP13.primeP10175600443
  · exact FacP15.primeP630134537413

private theorem hprime_6979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (439, 1), (158792950249061598986660551189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP28.primeP158792950249061598986660551189

private theorem hprime_6980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (499, 1), (3907, 1), (3165004002581, 1), (6685812764077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP3907
  · exact FacP16.primeP3165004002581
  · exact FacP16.primeP6685812764077

private theorem hprime_6981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (200547256841, 1), (10079406656562577780349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP200547256841
  · exact FacP24.primeP10079406656562577780349

private theorem hprime_6982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1091, 1), (2029, 1), (4602023507, 1), (1796848919088401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1091
  · exact FacP0.primeP2029
  · exact FacP12.primeP4602023507
  · exact FacP19.primeP1796848919088401

private theorem hprime_6983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (22153, 1), (145819, 1), (693809, 1), (3033048509179067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP1.primeP22153
  · exact FacP3.primeP145819
  · exact FacP5.primeP693809
  · exact FacP19.primeP3033048509179067

private theorem hprime_6984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (424909, 1), (25497887, 1), (457008037, 1), (24005027677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP5.primeP424909
  · exact FacP8.primeP25497887
  · exact FacP11.primeP457008037
  · exact FacP13.primeP24005027677

private theorem hprime_6985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1744801, 1), (1157965307981134350533946059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1744801
  · exact FacP27.primeP1157965307981134350533946059

private theorem hprime_6986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (2521, 1), (2953, 1), (43951, 1), (28451775541985919229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2521
  · exact FacP0.primeP2953
  · exact FacP2.primeP43951
  · exact FacP22.primeP28451775541985919229

private theorem hprime_6987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (414918064699, 1), (2191944798870423341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2221
  · exact FacP15.primeP414918064699
  · exact FacP21.primeP2191944798870423341

private theorem hprime_6988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (19230811, 1), (397971883, 1), (4325984723451173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP19230811
  · exact FacP10.primeP397971883
  · exact FacP19.primeP4325984723451173

private theorem hprime_6989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (157, 1), (102763, 1), (8093369, 1), (132036761, 1), (894092401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP157
  · exact FacP3.primeP102763
  · exact FacP7.primeP8093369
  · exact FacP10.primeP132036761
  · exact FacP11.primeP894092401

private theorem hprime_6990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (149, 1), (20897, 1), (88843, 1), (104891471, 1), (314893150931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP1.primeP20897
  · exact FacP3.primeP88843
  · exact FacP9.primeP104891471
  · exact FacP15.primeP314893150931

private theorem hprime_6991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (641, 1), (62969, 1), (1220099272010390311375681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP2.primeP62969
  · exact FacP25.primeP1220099272010390311375681

private theorem hprime_6992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (595726133898523, 1), (3389027788227367933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP595726133898523
  · exact FacP21.primeP3389027788227367933

private theorem hprime_6993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1274771, 1), (118097237, 1), (1774021153, 1), (7559025919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1274771
  · exact FacP10.primeP118097237
  · exact FacP11.primeP1774021153
  · exact FacP12.primeP7559025919

private theorem hprime_6994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (212284243817621, 1), (49783624410835169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP18.primeP212284243817621
  · exact FacP20.primeP49783624410835169

private theorem hprime_6995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7621843, 1), (264764545161973739381171173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7621843
  · exact FacP27.primeP264764545161973739381171173

private theorem hprime_6996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (499, 1), (130446472441040215165834657861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP28.primeP130446472441040215165834657861

private theorem hprime_6997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (231001, 1), (213052867, 1), (41000100376866450917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP231001
  · exact FacP10.primeP213052867
  · exact FacP22.primeP41000100376866450917

private theorem hprime_6998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1873, 1), (694717, 1), (8873017861, 1), (183383125403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP0.primeP1873
  · exact FacP5.primeP694717
  · exact FacP13.primeP8873017861
  · exact FacP14.primeP183383125403

private theorem hprime_6999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (7951, 1), (612677711, 1), (2638044865857222007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP7951
  · exact FacP11.primeP612677711
  · exact FacP21.primeP2638044865857222007

private theorem hprime_7000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1192102435569337, 1), (1692211934265937507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1192102435569337
  · exact FacP21.primeP1692211934265937507

private theorem hprime_7001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1461391, 1), (43123228403, 1), (851645118571127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1461391
  · exact FacP14.primeP43123228403
  · exact FacP18.primeP851645118571127

private theorem hprime_7002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (38056911151847203514849643591313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP38056911151847203514849643591313

private theorem hprime_7003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (241, 1), (34273, 1), (482394270103, 1), (16326783883811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP2.primeP34273
  · exact FacP15.primeP482394270103
  · exact FacP17.primeP16326783883811

private theorem hprime_7004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1194329, 1), (56583581, 1), (1755308583203536523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP1194329
  · exact FacP9.primeP56583581
  · exact FacP21.primeP1755308583203536523

private theorem hprime_7005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (601, 1), (1153, 1), (4940517864849488561594917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP0.primeP1153
  · exact FacP26.primeP4940517864849488561594917

private theorem hprime_7006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (919, 1), (8322017489, 1), (32930088035472446317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP919
  · exact FacP13.primeP8322017489
  · exact FacP22.primeP32930088035472446317

private theorem hprime_7007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (2165119600619017572139978450889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP28.primeP2165119600619017572139978450889

private theorem hprime_7008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (925033585627160978818993604941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2179
  · exact FacP28.primeP925033585627160978818993604941

private theorem hprime_7009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4831, 1), (18314604109, 1), (17590210354218267371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4831
  · exact FacP13.primeP18314604109
  · exact FacP22.primeP17590210354218267371

private theorem hprime_7010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3413, 1), (15913, 1), (2261913049247, 1), (16406532033173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3413
  · exact FacP1.primeP15913
  · exact FacP16.primeP2261913049247
  · exact FacP17.primeP16406532033173

private theorem hprime_7011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1361, 1), (3079, 1), (7741, 1), (17839, 1), (279574271, 1), (429544691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP0.primeP3079
  · exact FacP0.primeP7741
  · exact FacP1.primeP17839
  · exact FacP10.primeP279574271
  · exact FacP11.primeP429544691

private theorem hprime_7012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (797, 1), (4798014804904888240165604081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP27.primeP4798014804904888240165604081

private theorem hprime_7013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49999, 1), (165612574141097, 1), (243360802882003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP49999
  · exact FacP18.primeP165612574141097
  · exact FacP18.primeP243360802882003

private theorem hprime_7014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (109, 1), (257, 1), (1439, 1), (943119796008914163542429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP257
  · exact FacP0.primeP1439
  · exact FacP25.primeP943119796008914163542429

private theorem hprime_7015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2579, 1), (9055931681, 1), (86263709850312078061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2579
  · exact FacP13.primeP9055931681
  · exact FacP22.primeP86263709850312078061

private theorem hprime_7016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (1117, 1), (52187774779109, 1), (204501044796277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP17.primeP52187774779109
  · exact FacP18.primeP204501044796277

private theorem hprime_7017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1556275353289249327930130376447709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1556275353289249327930130376447709

private theorem hprime_7018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (677, 1), (859, 1), (51700770472546567888752589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP677
  · exact FacP0.primeP859
  · exact FacP26.primeP51700770472546567888752589

private theorem hprime_7019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1038077927, 1), (277209945341521254261581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1038077927
  · exact FacP25.primeP277209945341521254261581

private theorem hprime_7020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4297, 1), (7499, 1), (131939, 1), (161141, 1), (2939938950463637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4297
  · exact FacP0.primeP7499
  · exact FacP3.primeP131939
  · exact FacP3.primeP161141
  · exact FacP19.primeP2939938950463637

private theorem hprime_7021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (149, 1), (2203, 1), (17033, 1), (3304587891964810041271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP149
  · exact FacP0.primeP2203
  · exact FacP1.primeP17033
  · exact FacP24.primeP3304587891964810041271

private theorem hprime_7022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (416659, 1), (6640036807, 1), (727878999990500443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP416659
  · exact FacP12.primeP6640036807
  · exact FacP21.primeP727878999990500443

private theorem hprime_7023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (61, 1), (719, 1), (1307, 1), (334123861, 1), (278870140183469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP719
  · exact FacP0.primeP1307
  · exact FacP10.primeP334123861
  · exact FacP18.primeP278870140183469

private theorem hprime_7024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2892053, 1), (99461637924193119473669609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP2892053
  · exact FacP26.primeP99461637924193119473669609

private theorem hprime_7025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (130973, 1), (5498947, 1), (2795534679337552821589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP130973
  · exact FacP7.primeP5498947
  · exact FacP23.primeP2795534679337552821589

private theorem hprime_7026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2013303934974419032698619796833039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2013303934974419032698619796833039

private theorem hprime_7027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (6971, 1), (7589, 1), (319796951714796954942469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP6971
  · exact FacP0.primeP7589
  · exact FacP25.primeP319796951714796954942469

private theorem hprime_7028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4041014441, 1), (498091809302265009513349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4041014441
  · exact FacP25.primeP498091809302265009513349

private theorem hprime_7029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (1933523, 1), (1267596098470964637718073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP6.primeP1933523
  · exact FacP25.primeP1267596098470964637718073

private theorem hprime_7030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1091, 1), (10093, 1), (332489, 1), (5134506831206176691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP1091
  · exact FacP1.primeP10093
  · exact FacP4.primeP332489
  · exact FacP22.primeP5134506831206176691

private theorem hprime_7031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (3015577927303342401147783399167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP3015577927303342401147783399167

private theorem hprime_7032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3361, 1), (10987, 1), (12334206359, 1), (4415914775597093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3361
  · exact FacP1.primeP10987
  · exact FacP13.primeP12334206359
  · exact FacP19.primeP4415914775597093

private theorem hprime_7033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (1051, 1), (1777, 1), (809587, 1), (997212581, 1), (2856192743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP1051
  · exact FacP0.primeP1777
  · exact FacP5.primeP809587
  · exact FacP11.primeP997212581
  · exact FacP12.primeP2856192743

private theorem hprime_7034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (58247881987, 1), (93049895265229332007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP58247881987
  · exact FacP23.primeP93049895265229332007

private theorem hprime_7035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (126127, 1), (2754506003, 1), (5787637014074212439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP126127
  · exact FacP12.primeP2754506003
  · exact FacP22.primeP5787637014074212439

private theorem hprime_7036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4555318996215619, 1), (441367707611026481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4555318996215619
  · exact FacP21.primeP441367707611026481

private theorem hprime_7037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3851, 1), (83857, 1), (317171, 1), (1785613, 1), (10992599490569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3851
  · exact FacP3.primeP83857
  · exact FacP4.primeP317171
  · exact FacP6.primeP1785613
  · exact FacP16.primeP10992599490569

private theorem hprime_7038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30727, 1), (65425733463717537408999189617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30727
  · exact FacP28.primeP65425733463717537408999189617

private theorem hprime_7039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14833199482411337, 1), (135521633367757297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP14833199482411337
  · exact FacP20.primeP135521633367757297

private theorem hprime_7040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (41020107178146707943014105803661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP41020107178146707943014105803661

private theorem hprime_7041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2400841, 1), (155805150751, 1), (47544660904523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP6.primeP2400841
  · exact FacP14.primeP155805150751
  · exact FacP17.primeP47544660904523

private theorem hprime_7042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (12979, 1), (2122537997, 1), (23077872658604573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP12979
  · exact FacP12.primeP2122537997
  · exact FacP20.primeP23077872658604573

private theorem hprime_7043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1555931960993012245853577488284409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1555931960993012245853577488284409

private theorem hprime_7044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1277, 1), (567991, 1), (571049, 1), (212854487, 1), (3256028747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP5.primeP567991
  · exact FacP5.primeP571049
  · exact FacP10.primeP212854487
  · exact FacP12.primeP3256028747

private theorem hprime_7045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (6563, 1), (43733609704947138897130690399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6563
  · exact FacP28.primeP43733609704947138897130690399

private theorem hprime_7046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (11825888176726307, 1), (13068380772520049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP11825888176726307
  · exact FacP19.primeP13068380772520049

private theorem hprime_7047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (43607, 1), (517639465632393740671142983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP43607
  · exact FacP27.primeP517639465632393740671142983

private theorem hprime_7048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107999, 1), (79011155807, 1), (235418258761660123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP107999
  · exact FacP14.primeP79011155807
  · exact FacP20.primeP235418258761660123

private theorem hprime_7049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3361, 1), (41011, 1), (1407751993, 1), (10352490362123363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3361
  · exact FacP2.primeP41011
  · exact FacP11.primeP1407751993
  · exact FacP19.primeP10352490362123363

private theorem hprime_7050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (691, 1), (223597964709768335787465731123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP28.primeP223597964709768335787465731123

private theorem hprime_7051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2008112381194247042664507782369309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2008112381194247042664507782369309

private theorem hprime_7052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (85021, 1), (8441884397, 1), (1519294828085327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP3.primeP85021
  · exact FacP13.primeP8441884397
  · exact FacP19.primeP1519294828085327

private theorem hprime_7053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1307678447, 1), (1535124545962820410471037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1307678447
  · exact FacP25.primeP1535124545962820410471037

private theorem hprime_7054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2351, 1), (28277, 1), (3343171671297841685572531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2351
  · exact FacP1.primeP28277
  · exact FacP25.primeP3343171671297841685572531

private theorem hprime_7055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (171049, 1), (617497814288149703579966489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP171049
  · exact FacP27.primeP617497814288149703579966489

private theorem hprime_7056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (178897, 1), (7082069, 1), (14548837, 1), (6403640712697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP178897
  · exact FacP7.primeP7082069
  · exact FacP8.primeP14548837
  · exact FacP16.primeP6403640712697

private theorem hprime_7057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (74831, 1), (26811847468215478496810073589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP74831
  · exact FacP28.primeP26811847468215478496810073589

private theorem hprime_7058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (1307057, 1), (1825124289713809679689957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1307057
  · exact FacP25.primeP1825124289713809679689957

private theorem hprime_7059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (26125024027, 1), (2476401604322913150007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP13.primeP26125024027
  · exact FacP23.primeP2476401604322913150007

private theorem hprime_7060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (724313, 1), (31105612694121783178277087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP724313
  · exact FacP26.primeP31105612694121783178277087

private theorem hprime_7061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (3006161631359615471330546020417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP3006161631359615471330546020417

private theorem hprime_7062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2229246413, 1), (29004004444817876770063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP2229246413
  · exact FacP24.primeP29004004444817876770063

private theorem hprime_7063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (1176757792324736638906069902853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP28.primeP1176757792324736638906069902853

private theorem hprime_7064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2003239210918963370653706632328059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2003239210918963370653706632328059

private theorem hprime_7065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55661, 1), (330764581729, 1), (108806380103400181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55661
  · exact FacP15.primeP330764581729
  · exact FacP20.primeP108806380103400181

private theorem hprime_7066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (383, 1), (863, 1), (84217180237, 1), (92376126637427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP863
  · exact FacP14.primeP84217180237
  · exact FacP17.primeP92376126637427

private theorem hprime_7067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (941, 1), (1019, 1), (4261219, 1), (322843883, 1), (116801535941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP0.primeP1019
  · exact FacP7.primeP4261219
  · exact FacP10.primeP322843883
  · exact FacP14.primeP116801535941

private theorem hprime_7068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (449, 1), (10917554587, 1), (24031753883525736079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP13.primeP10917554587
  · exact FacP22.primeP24031753883525736079

private theorem hprime_7069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 2), (3024953, 1), (290481047048547526534057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP7.primeP3024953
  · exact FacP25.primeP290481047048547526534057

private theorem hprime_7070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (105388533979728743581165168339781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP105388533979728743581165168339781

private theorem hprime_7071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (353, 1), (99270407287, 1), (1843062524146743499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP14.primeP99270407287
  · exact FacP21.primeP1843062524146743499

private theorem hprime_7072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (25033, 1), (1044925036417, 1), (57246630774287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP1.primeP25033
  · exact FacP15.primeP1044925036417
  · exact FacP17.primeP57246630774287

private theorem hprime_7073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1919269307813357269318607577523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP1919269307813357269318607577523

private theorem hprime_7074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (28684759, 1), (151181587, 1), (15912754678629427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP28684759
  · exact FacP10.primeP151181587
  · exact FacP20.primeP15912754678629427

private theorem hprime_7075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (208995047, 1), (9574853185400598468106147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP208995047
  · exact FacP26.primeP9574853185400598468106147

private theorem hprime_7076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2001019010573306391081666300482689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2001019010573306391081666300482689

private theorem hprime_7077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6053, 1), (117671, 1), (6273691, 1), (348068250995134783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6053
  · exact FacP3.primeP117671
  · exact FacP7.primeP6273691
  · exact FacP21.primeP348068250995134783

private theorem hprime_7078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12473, 1), (248131861, 1), (646468025601648226553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12473
  · exact FacP10.primeP248131861
  · exact FacP23.primeP646468025601648226553

private theorem hprime_7079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (585019, 1), (7109280203, 1), (20914296342052499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP585019
  · exact FacP12.primeP7109280203
  · exact FacP20.primeP20914296342052499

private theorem hprime_7080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (74164263893, 1), (78638572883500231961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP74164263893
  · exact FacP22.primeP78638572883500231961

private theorem hprime_7081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (59546946133183, 1), (13660157106988547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP17.primeP59546946133183
  · exact FacP19.primeP13660157106988547

private theorem hprime_7082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (593, 1), (95093, 1), (729713, 1), (326717742067486619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP593
  · exact FacP3.primeP95093
  · exact FacP5.primeP729713
  · exact FacP21.primeP326717742067486619

private theorem hprime_7083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (571, 1), (12154932341, 1), (7028166341832257159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP13.primeP12154932341
  · exact FacP22.primeP7028166341832257159

private theorem hprime_7084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1999812049997622485152030162779659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1999812049997622485152030162779659

private theorem hprime_7085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (449, 1), (9787495166327, 1), (638211817184441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP16.primeP9787495166327
  · exact FacP18.primeP638211817184441

private theorem hprime_7086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1699, 1), (4888621, 1), (546298267, 1), (62956314940459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP7.primeP4888621
  · exact FacP11.primeP546298267
  · exact FacP17.primeP62956314940459

private theorem hprime_7087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (38548019, 1), (25012808782419937368247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP9.primeP38548019
  · exact FacP24.primeP25012808782419937368247

private theorem hprime_7088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (263, 1), (18121, 1), (3525355003681772130008507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP1.primeP18121
  · exact FacP25.primeP3525355003681772130008507

private theorem hprime_7089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1999150322978521100526208041717409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1999150322978521100526208041717409

private theorem hprime_7090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (311, 1), (65647, 1), (1934531, 1), (3028970121951776489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP2.primeP65647
  · exact FacP6.primeP1934531
  · exact FacP21.primeP3028970121951776489

private theorem hprime_7091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (131, 1), (467, 1), (3037789, 1), (100522934604745387859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP131
  · exact FacP0.primeP467
  · exact FacP7.primeP3037789
  · exact FacP23.primeP100522934604745387859

private theorem hprime_7092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1667, 1), (700831, 1), (25535077907415978909451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1667
  · exact FacP5.primeP700831
  · exact FacP24.primeP25535077907415978909451

private theorem hprime_7093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1665137, 1), (59925067547, 1), (20029818836703581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1665137
  · exact FacP14.primeP59925067547
  · exact FacP20.primeP20029818836703581

private theorem hprime_7094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (775958778619483, 1), (28939428751529657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP18.primeP775958778619483
  · exact FacP20.primeP28939428751529657

private theorem hprime_7095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (13291, 1), (98990774697734111506220141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP13291
  · exact FacP26.primeP98990774697734111506220141

private theorem hprime_7096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (60418067, 1), (1310002627, 1), (1942275786443177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP60418067
  · exact FacP11.primeP1310002627
  · exact FacP19.primeP1942275786443177

private theorem hprime_7097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (270463, 1), (7387700239338024525890007853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP270463
  · exact FacP27.primeP7387700239338024525890007853

private theorem hprime_7098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (3117911, 1), (5873883341, 1), (65603557157093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1663
  · exact FacP7.primeP3117911
  · exact FacP12.primeP5873883341
  · exact FacP17.primeP65603557157093

private theorem hprime_7099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (23, 1), (53, 1), (109, 1), (281, 1), (11482215357765461663934911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP281
  · exact FacP26.primeP11482215357765461663934911

private theorem hprime_7100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (277, 1), (15818357, 1), (1733175767344290902287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP277
  · exact FacP8.primeP15818357
  · exact FacP23.primeP1733175767344290902287

private theorem hprime_7101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (153610183868197155002233462230403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP153610183868197155002233462230403

private theorem hprime_7102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (971, 1), (7477, 1), (557852096507180082276689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP7477
  · exact FacP25.primeP557852096507180082276689

private theorem hprime_7103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3079, 1), (648438910755426662612568195941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3079
  · exact FacP28.primeP648438910755426662612568195941

private theorem hprime_7104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (515891338639, 1), (430610978341046962093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP515891338639
  · exact FacP23.primeP430610978341046962093

private theorem hprime_7105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (883, 1), (80910435329, 1), (56909039548272407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP883
  · exact FacP14.primeP80910435329
  · exact FacP20.primeP56909039548272407

private theorem hprime_7106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2971, 1), (21673115031324654347810446609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2971
  · exact FacP27.primeP21673115031324654347810446609

private theorem hprime_7107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (2544555672161, 1), (236772808472533279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP16.primeP2544555672161
  · exact FacP20.primeP236772808472533279

private theorem hprime_7108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (48119556197, 1), (5924327958657890840021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP48119556197
  · exact FacP24.primeP5924327958657890840021

private theorem hprime_7109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (10477, 1), (36793, 1), (32149297071578055909829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP10477
  · exact FacP2.primeP36793
  · exact FacP24.primeP32149297071578055909829

private theorem hprime_7110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (151, 1), (751, 1), (137353, 1), (4416505329648541880957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP751
  · exact FacP3.primeP137353
  · exact FacP24.primeP4416505329648541880957

private theorem hprime_7111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (102929, 1), (19379152717807921787081403571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP102929
  · exact FacP27.primeP19379152717807921787081403571

private theorem hprime_7112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (78501543624467, 1), (224839998247533979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP17.primeP78501543624467
  · exact FacP20.primeP224839998247533979

private theorem hprime_7113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (419, 1), (20899, 1), (736211389, 1), (2212760788685389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP419
  · exact FacP1.primeP20899
  · exact FacP11.primeP736211389
  · exact FacP19.primeP2212760788685389

private theorem hprime_7114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (311, 1), (78713, 1), (401345923398598824272491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP3.primeP78713
  · exact FacP25.primeP401345923398598824272491

private theorem hprime_7115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (335780171, 1), (135446318197, 1), (2307828696113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP335780171
  · exact FacP14.primeP135446318197
  · exact FacP16.primeP2307828696113

private theorem hprime_7116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19037, 1), (104742189504903793806588515707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19037
  · exact FacP28.primeP104742189504903793806588515707

private theorem hprime_7117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33940446053, 1), (58740126708082960968563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP33940446053
  · exact FacP24.primeP58740126708082960968563

private theorem hprime_7118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (19861, 1), (90844270327, 1), (4999219752016207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP19861
  · exact FacP14.primeP90844270327
  · exact FacP19.primeP4999219752016207

private theorem hprime_7119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15798394059907, 1), (126169623844057316777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP15798394059907
  · exact FacP23.primeP126169623844057316777

private theorem hprime_7120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (359, 1), (631, 1), (839, 1), (67217, 1), (22287557488015522601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP631
  · exact FacP0.primeP839
  · exact FacP3.primeP67217
  · exact FacP22.primeP22287557488015522601

private theorem hprime_7121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (163, 1), (199, 1), (1625722406842304820142255187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP163
  · exact FacP0.primeP199
  · exact FacP27.primeP1625722406842304820142255187

private theorem hprime_7122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (688924679, 1), (895230781, 1), (8436960464477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP11.primeP688924679
  · exact FacP11.primeP895230781
  · exact FacP16.primeP8436960464477

private theorem hprime_7123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (167079349729, 1), (38852006049235242463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP14.primeP167079349729
  · exact FacP22.primeP38852006049235242463

private theorem hprime_7124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (1494748850666669735365588877383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP28.primeP1494748850666669735365588877383

private theorem hprime_7125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (202818851, 1), (1436869307, 1), (2119885384285993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP10.primeP202818851
  · exact FacP11.primeP1436869307
  · exact FacP19.primeP2119885384285993

private theorem hprime_7126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12301, 1), (161966083451538094442971443959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12301
  · exact FacP28.primeP161966083451538094442971443959

private theorem hprime_7127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (369079, 1), (2777609, 1), (36666780075185234423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP369079
  · exact FacP6.primeP2777609
  · exact FacP22.primeP36666780075185234423

private theorem hprime_7128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (7416061724833, 1), (682878399249108889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP16.primeP7416061724833
  · exact FacP21.primeP682878399249108889

private theorem hprime_7129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (22531, 1), (348833473, 1), (173707037992644517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1459
  · exact FacP1.primeP22531
  · exact FacP10.primeP348833473
  · exact FacP20.primeP173707037992644517

private theorem hprime_7130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (6368581, 1), (141551362523, 1), (4176457799207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP7.primeP6368581
  · exact FacP14.primeP141551362523
  · exact FacP16.primeP4176457799207

private theorem hprime_7131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (911, 1), (10177, 1), (12853, 1), (7943473, 1), (72551100719197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP1.primeP10177
  · exact FacP1.primeP12853
  · exact FacP7.primeP7943473
  · exact FacP17.primeP72551100719197

private theorem hprime_7132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (3331, 1), (433482399665537528731157191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP3331
  · exact FacP27.primeP433482399665537528731157191

private theorem hprime_7133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (73912291, 1), (489910843, 1), (54983741572816093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP73912291
  · exact FacP11.primeP489910843
  · exact FacP20.primeP54983741572816093

private theorem hprime_7134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41931247, 1), (147928241, 1), (4790665616067871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP9.primeP41931247
  · exact FacP10.primeP147928241
  · exact FacP19.primeP4790665616067871

private theorem hprime_7135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4112927853101, 1), (484013642575823587939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP4112927853101
  · exact FacP23.primeP484013642575823587939

private theorem hprime_7136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (2372982155671, 1), (3694331240173327927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP16.primeP2372982155671
  · exact FacP21.primeP3694331240173327927

private theorem hprime_7137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2111, 1), (18919, 1), (22621, 1), (3277541963, 1), (23173666013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2111
  · exact FacP1.primeP18919
  · exact FacP1.primeP22621
  · exact FacP12.primeP3277541963
  · exact FacP13.primeP23173666013

private theorem hprime_7138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (5911056901, 1), (2531028330036180400873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP12.primeP5911056901
  · exact FacP23.primeP2531028330036180400873

private theorem hprime_7139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2393, 1), (20639, 1), (1388910481632686982273373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2393
  · exact FacP1.primeP20639
  · exact FacP25.primeP1388910481632686982273373

private theorem hprime_7140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (131, 1), (13472263814028988191312088147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP27.primeP13472263814028988191312088147

private theorem hprime_7141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1622492147, 1), (2987258753, 1), (31564803051473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1622492147
  · exact FacP12.primeP2987258753
  · exact FacP17.primeP31564803051473

private theorem hprime_7142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (1069, 1), (357698359, 1), (2076135713, 1), (2731849199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1069
  · exact FacP10.primeP357698359
  · exact FacP12.primeP2076135713
  · exact FacP12.primeP2731849199

private theorem hprime_7143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (381629, 1), (5210964630529613205625556921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP381629
  · exact FacP27.primeP5210964630529613205625556921

private theorem hprime_7144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1662684781, 1), (59108031397, 1), (20229859255187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1662684781
  · exact FacP14.primeP59108031397
  · exact FacP17.primeP20229859255187

private theorem hprime_7145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (820901, 1), (186271884651566170279570403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP820901
  · exact FacP26.primeP186271884651566170279570403

private theorem hprime_7146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (887, 1), (731821, 1), (24780211, 1), (6503445114446573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP887
  · exact FacP5.primeP731821
  · exact FacP8.primeP24780211
  · exact FacP19.primeP6503445114446573

private theorem hprime_7147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10516524383, 1), (188994799838697683113123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP10516524383
  · exact FacP25.primeP188994799838697683113123

private theorem hprime_7148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9349, 1), (17807, 1), (307301644469, 1), (2044066549493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP9349
  · exact FacP1.primeP17807
  · exact FacP15.primeP307301644469
  · exact FacP16.primeP2044066549493

private theorem hprime_7149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (659, 1), (10882480928671054638195839713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP659
  · exact FacP27.primeP10882480928671054638195839713

private theorem hprime_7150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (94169, 1), (44671153, 1), (362957048046236837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP3.primeP94169
  · exact FacP9.primeP44671153
  · exact FacP21.primeP362957048046236837

private theorem hprime_7151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (61, 1), (83, 1), (1249, 1), (13359509, 1), (236165791, 1), (332967347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP0.primeP1249
  · exact FacP8.primeP13359509
  · exact FacP10.primeP236165791
  · exact FacP10.primeP332967347

private theorem hprime_7152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (76511, 1), (119635093006878308135999797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP76511
  · exact FacP26.primeP119635093006878308135999797

private theorem hprime_7153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (483061, 1), (7669663, 1), (849556314072882133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP5.primeP483061
  · exact FacP7.primeP7669663
  · exact FacP21.primeP849556314072882133

private theorem hprime_7154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (28541, 1), (116612301712639540936167647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP2.primeP28541
  · exact FacP26.primeP116612301712639540936167647

private theorem hprime_7155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (41441663, 1), (1479763771, 1), (32377474340100143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP41441663
  · exact FacP11.primeP1479763771
  · exact FacP20.primeP32377474340100143

private theorem hprime_7156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (20069779, 1), (21707410771, 1), (38297151458959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP20069779
  · exact FacP13.primeP21707410771
  · exact FacP17.primeP38297151458959

private theorem hprime_7157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (21305460032723, 1), (1527479601522304103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP21305460032723
  · exact FacP21.primeP1527479601522304103

private theorem hprime_7158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (503, 1), (5273, 1), (5022555537096649701072769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP503
  · exact FacP0.primeP5273
  · exact FacP26.primeP5022555537096649701072769

private theorem hprime_7159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (92861, 1), (179393, 1), (32997416399, 1), (3049334723947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP92861
  · exact FacP4.primeP179393
  · exact FacP13.primeP32997416399
  · exact FacP16.primeP3049334723947

private theorem hprime_7160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (192811, 1), (77393129584468099278094793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP192811
  · exact FacP26.primeP77393129584468099278094793

private theorem hprime_7161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1123, 1), (19624453678619, 1), (12861501432893621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP17.primeP19624453678619
  · exact FacP19.primeP12861501432893621

private theorem hprime_7162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (661, 1), (90316847, 1), (1071973860347703664667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP9.primeP90316847
  · exact FacP23.primeP1071973860347703664667

private theorem hprime_7163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1983379259620698604916790691013189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1983379259620698604916790691013189

private theorem hprime_7164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (457985053, 1), (618557417775470239805729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP457985053
  · exact FacP25.primeP618557417775470239805729

private theorem hprime_7165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2551, 1), (45722243728754341837064581727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2551
  · exact FacP28.primeP45722243728754341837064581727

private theorem hprime_7166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (44501, 1), (151788967777, 1), (588200580569843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP2.primeP44501
  · exact FacP14.primeP151788967777
  · exact FacP18.primeP588200580569843

private theorem hprime_7167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (487, 1), (1722079979, 1), (81516815427438973067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP11.primeP1722079979
  · exact FacP22.primeP81516815427438973067

private theorem hprime_7168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (1919005479052306339063353901823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP28.primeP1919005479052306339063353901823

private theorem hprime_7169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4913131, 1), (72194762131, 1), (5588503405756819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4913131
  · exact FacP14.primeP72194762131
  · exact FacP19.primeP5588503405756819

private theorem hprime_7170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (31147, 1), (140461191407, 1), (293967572992631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP31147
  · exact FacP14.primeP140461191407
  · exact FacP18.primeP293967572992631

private theorem hprime_7171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2073971, 1), (955534737419328179755965979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2073971
  · exact FacP27.primeP955534737419328179755965979

private theorem hprime_7172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 2), (439, 1), (79417704443070629525165387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP26.primeP79417704443070629525165387

private theorem hprime_7173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5791, 1), (181157, 1), (31469323, 1), (60006762678905989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5791
  · exact FacP4.primeP181157
  · exact FacP9.primeP31469323
  · exact FacP20.primeP60006762678905989

private theorem hprime_7174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (89, 1), (6602045026097, 1), (7714883442205229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP16.primeP6602045026097
  · exact FacP19.primeP7714883442205229

private theorem hprime_7175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (661, 1), (25182879715420085796356921321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP28.primeP25182879715420085796356921321

private theorem hprime_7176 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2346211112943623074653355502630081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP2346211112943623074653355502630081

private theorem hprime_7177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (43, 1), (53, 1), (193, 1), (564667, 1), (311627443, 1), (33083206252891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP5.primeP564667
  · exact FacP10.primeP311627443
  · exact FacP17.primeP33083206252891

private theorem hprime_7178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (301841, 1), (12240248902183, 1), (536022961617653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP301841
  · exact FacP16.primeP12240248902183
  · exact FacP18.primeP536022961617653

private theorem hprime_7179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (821, 1), (55871, 1), (107125223237870143564693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP2.primeP55871
  · exact FacP25.primeP107125223237870143564693

private theorem hprime_7180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (83, 1), (148386516427, 1), (3033143982934521293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP14.primeP148386516427
  · exact FacP21.primeP3033143982934521293

private theorem hprime_7181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (857, 1), (1567, 1), (86709407226338867423212433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP0.primeP1567
  · exact FacP26.primeP86709407226338867423212433

private theorem hprime_7182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (43555527301518767, 1), (45446944160897117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP43555527301518767
  · exact FacP20.primeP45446944160897117

private theorem hprime_7183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1979426887558768190155805204350409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1979426887558768190155805204350409

private theorem hprime_7184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1979310700996749929039418238156139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1979310700996749929039418238156139

private theorem hprime_7185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (61, 1), (113053821053474912294701725437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP113053821053474912294701725437

private theorem hprime_7186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (45787669, 1), (290024507257629129428489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP9.primeP45787669
  · exact FacP25.primeP290024507257629129428489

private theorem hprime_7187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (331, 1), (347, 1), (7529, 1), (1735651, 1), (101387399761360331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP347
  · exact FacP0.primeP7529
  · exact FacP6.primeP1735651
  · exact FacP20.primeP101387399761360331

private theorem hprime_7188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (1783, 1), (10993, 1), (134744056274701882803469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP1783
  · exact FacP1.primeP10993
  · exact FacP25.primeP134744056274701882803469

private theorem hprime_7189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (61, 1), (383, 1), (4597, 1), (20487039319550707787431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP383
  · exact FacP0.primeP4597
  · exact FacP24.primeP20487039319550707787431

private theorem hprime_7190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (167, 1), (3011, 1), (567661, 1), (701741, 1), (147383398081691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP167
  · exact FacP0.primeP3011
  · exact FacP5.primeP567661
  · exact FacP5.primeP701741
  · exact FacP18.primeP147383398081691

private theorem hprime_7191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1847, 1), (62823641, 1), (47481404487717455323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP1847
  · exact FacP9.primeP62823641
  · exact FacP22.primeP47481404487717455323

private theorem hprime_7192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25853376029984507, 1), (76500669920523487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP25853376029984507
  · exact FacP20.primeP76500669920523487

private theorem hprime_7193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (569, 1), (2790633911683, 1), (8247017293860707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP569
  · exact FacP16.primeP2790633911683
  · exact FacP19.primeP8247017293860707

private theorem hprime_7194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (103154581, 1), (2738381330239143736843967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP103154581
  · exact FacP25.primeP2738381330239143736843967

private theorem hprime_7195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (66823094593, 1), (29587712498801102636923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP66823094593
  · exact FacP24.primeP29587712498801102636923

private theorem hprime_7196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (94771, 1), (3996253399, 1), (4102408630400518771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP94771
  · exact FacP12.primeP3996253399
  · exact FacP21.primeP4102408630400518771

private theorem hprime_7197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8171, 1), (3686615135549, 1), (65629780529218541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8171
  · exact FacP16.primeP3686615135549
  · exact FacP20.primeP65629780529218541

private theorem hprime_7198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (1768180283, 1), (1465245406646068725641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP11.primeP1768180283
  · exact FacP23.primeP1465245406646068725641

private theorem hprime_7199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (7853, 1), (625874341, 1), (695998733, 1), (44450679167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7853
  · exact FacP11.primeP625874341
  · exact FacP11.primeP695998733
  · exact FacP14.primeP44450679167

def facTablePart_17 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2084707344149, Q := 1930854481920, lo := 1258036, hi := 2516068, k := 5601372660065, N0 := 49656264757434725501386489666957221535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (13553, 1), (577690991054406726401871331, 1)], hprime := hprime_6800, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084687348203, Q := 1930835961600, lo := 1258108, hi := 2516214, k := 5600994778015, N0 := 49655312180939552226961412569274917985, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (5109441183755006868655250721113, 1)], hprime := hprime_6801, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084587368473, Q := 1930743360000, lo := 1258473, hi := 2516942, k := 5599105367765, N0 := 49650549435517492744135815113240232235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3347, 1), (87878581915064959021176557141, 1)], hprime := hprime_6802, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084567372527, Q := 1930724839680, lo := 1258545, hi := 2517088, k := 5598727485715, N0 := 49649596913843842225430653228508661485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2058867796551683277023871168505439, 1)], hprime := hprime_6803, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084507384689, Q := 1930669278720, lo := 1258764, hi := 2517525, k := 5597593839565, N0 := 49646739403644413425035082787264682035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22447, 1), (91716011111324425307251188047, 1)], hprime := hprime_6804, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084467392797, Q := 1930632238080, lo := 1258910, hi := 2517817, k := 5596838075465, N0 := 49644834442529396521204631837227639735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (83, 1), (1459, 1), (3467, 1), (7147223, 1), (761443091759957, 1)], hprime := hprime_6805, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084267433337, Q := 1930447034880, lo := 1259640, hi := 2519276, k := 5593059254965, N0 := 49635310185169539559251529216549756235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1157940761, 1), (93554252073413887422571, 1)], hprime := hprime_6806, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084207445499, Q := 1930391473920, lo := 1259859, hi := 2519714, k := 5591925608815, N0 := 49632453086131531426755322872436272785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (112501, 1), (3635878921, 1), (5031676129402811879, 1)], hprime := hprime_6807, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084167453607, Q := 1930354433280, lo := 1260005, hi := 2520007, k := 5591169844715, N0 := 49630548399124128301524447987152894485, pe := [(5, 1), (7, 3), (13, 2), (29, 1), (31, 1), (53, 1), (207629, 1), (17309107350331642504357, 1)], hprime := hprime_6808, heq := rfl },
  { C := 3380195, D := 1824768, P := 2084147457661, Q := 1930335912960, lo := 1260078, hi := 2520153, k := 5590791962665, N0 := 49629596069325807427838989347748888535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (89655197, 1), (115262731819, 1), (357547628159, 1)], hprime := hprime_6809, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083987490093, Q := 1930187750400, lo := 1260663, hi := 2521323, k := 5587768906265, N0 := 49621977759868376972674811510221237735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9049, 1), (10181, 1), (128519, 1), (173791463393351766199, 1)], hprime := hprime_6810, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083907506309, Q := 1930113669120, lo := 1260956, hi := 2521908, k := 5586257378065, N0 := 49618168824425752767972383443260343535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (72901, 1), (111959, 1), (217885139442289825643, 1)], hprime := hprime_6811, heq := rfl },
  { C := 3380195, D := 1824768, P := 1814022223147, Q := 1680144910080, lo := 12617201, hi := 25234399, k := 485983349215, N0 := 37598346921871945204361959812476605985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1458533, 1), (152709897221784692724799369, 1)], hprime := hprime_6812, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083667554957, Q := 1929891425280, lo := 1261835, hi := 2523666, k := 5581722793465, N0 := 49606742895242244245383742649589385735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (15737, 1), (2987443, 1), (87686215877914325821, 1)], hprime := hprime_6813, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083507587389, Q := 1929743262720, lo := 1262421, hi := 2524840, k := 5578699737065, N0 := 49599126340073541973256851626485184535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (3784199, 1), (468953042535958315125149, 1)], hprime := hprime_6814, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083487591443, Q := 1929724742400, lo := 1262495, hi := 2524987, k := 5578321855015, N0 := 49598174311793596256030926658310208985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2056735405838424062037359596031939, 1)], hprime := hprime_6815, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083447599551, Q := 1929687701760, lo := 1262642, hi := 2525280, k := 5577566090915, N0 := 49596270282644466199439034328435624285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (791334247073, 1), (4931637828941214529, 1)], hprime := hprime_6816, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083367615767, Q := 1929613620480, lo := 1262935, hi := 2525868, k := 5576054562715, N0 := 49592462333989251597695080094587920485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (202381, 1), (962809554823, 1), (245442531313871, 1)], hprime := hprime_6817, heq := rfl },
  { C := 3380195, D := 1824768, P := 2083247640091, Q := 1929502498560, lo := 1263376, hi := 2526750, k := 5573787270415, N0 := 49586750685114043473678724808570028785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (12479658683581, 1), (78874612195708751, 1)], hprime := hprime_6818, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082947700901, Q := 1929224693760, lo := 1264480, hi := 2528958, k := 5568119039665, N0 := 49572473001990995501285610933482035535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (15692134540438704332226659132839, 1)], hprime := hprime_6819, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082907709009, Q := 1929187653120, lo := 1264628, hi := 2529253, k := 5567363275565, N0 := 49570569466235570246172955520164046035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (587, 1), (84358523, 1), (509175973, 1), (11646719911219, 1)], hprime := hprime_6820, heq := rfl },
  { C := 3380195, D := 1824768, P := 133305347953, Q := 123467319360, lo := 1265002, hi := 2530001, k := 356203826125, N0 := 203038781754819833095242749893735475, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (6619, 1), (185881803040340006347834601, 1)], hprime := hprime_6821, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082767737387, Q := 1929058010880, lo := 1265144, hi := 2530285, k := 5564718101215, N0 := 49563907378904576320808216441542429985, pe := [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (229, 1), (257, 1), (105137, 1), (164194347217942960313, 1)], hprime := hprime_6822, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082667757657, Q := 1928965409280, lo := 1265513, hi := 2531023, k := 5562828690965, N0 := 49559149019204337295575836021566368235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2824291, 1), (727657704653075149287222979, 1)], hprime := hprime_6823, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082487794143, Q := 1928798726400, lo := 1266178, hi := 2532352, k := 5559427752515, N0 := 49550584547369895985216661001592151485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13544778274429, 1), (21671629923399952813, 1)], hprime := hprime_6824, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082407810359, Q := 1928724645120, lo := 1266473, hi := 2532944, k := 5557916224315, N0 := 49546778353003409566509993582167897285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (157, 1), (117041, 1), (109437997, 1), (6766208796971881, 1)], hprime := hprime_6825, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082367818467, Q := 1928687604480, lo := 1266621, hi := 2533240, k := 5557160460215, N0 := 49544875310641689112876575085406502985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (241, 1), (2003, 1), (100559, 1), (919075589, 1), (29201799259, 1)], hprime := hprime_6826, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082347822521, Q := 1928669084160, lo := 1266695, hi := 2533387, k := 5556782578165, N0 := 49543923803166209574989844640263489035, pe := [(5, 1), (7, 2), (13, 3), (53, 2), (191, 1), (367, 1), (42372702137, 1), (11032067919619, 1)], hprime := hprime_6827, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082187854953, Q := 1928520921600, lo := 1267287, hi := 2534572, k := 5553759521765, N0 := 49536312072291509806215492356823774235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27179, 1), (75579311401975737198547546091, 1)], hprime := hprime_6828, heq := rfl },
  { C := 3380195, D := 1824768, P := 2082107871169, Q := 1928446840320, lo := 1267584, hi := 2535164, k := 5552247993565, N0 := 49532506426140250944707977066906848035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (113, 1), (491, 1), (1121173, 1), (5182427, 1), (219704666263097, 1)], hprime := hprime_6829, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081887915763, Q := 1928243116800, lo := 1268399, hi := 2536796, k := 5548091291015, N0 := 49522041653020226966711144197707876985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (669856259, 1), (3065700009131667333764321, 1)], hprime := hprime_6830, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081807931979, Q := 1928169035520, lo := 1268696, hi := 2537390, k := 5546579762815, N0 := 49518236555084195662402781037298278785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1169149, 1), (16414371699858253026137413, 1)], hprime := hprime_6831, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081747944141, Q := 1928113474560, lo := 1268919, hi := 2537835, k := 5545446116665, N0 := 49515382827569837006681360289654862535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (28219, 1), (113209757, 1), (37807544827064234819, 1)], hprime := hprime_6832, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081707952249, Q := 1928076433920, lo := 1269068, hi := 2538132, k := 5544690352565, N0 := 49513480388244866865967009135351529035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (209762717224729, 1), (9788313901830785521, 1)], hprime := hprime_6833, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081647964411, Q := 1928020872960, lo := 1269291, hi := 2538578, k := 5543556706415, N0 := 49510626797784315099545376420084944785, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (81868147, 1), (83316247595814720986797, 1)], hprime := hprime_6834, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081468000897, Q := 1927854190080, lo := 1269960, hi := 2539917, k := 5540155767965, N0 := 49502066519796364601759715190841787235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2441284749425387, 1), (840848250770856947, 1)], hprime := hprime_6835, heq := rfl },
  { C := 3380195, D := 1824768, P := 1813842259633, Q := 1679978227200, lo := 12704859, hi := 25409714, k := 482582410765, N0 := 37590887240774838539594113782145141235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1326420762334121, 1), (1175205996569986009, 1)], hprime := hprime_6836, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790826925787, Q := 1658661338880, lo := 127063865, hi := 254127727, k := 47640171215, N0 := 36642976539160630106672559511454919985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1381, 1), (24593, 1), (418133065291200588259069, 1)], hprime := hprime_6837, heq := rfl },
  { C := 3380195, D := 1824768, P := 2081048086031, Q := 1927465263360, lo := 1271525, hi := 2543047, k := 5532220244915, N0 := 49482095415954424782222054335854558285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (157840142317913921377444789664443, 1)], hprime := hprime_6838, heq := rfl },
  { C := 3380195, D := 1824768, P := 24187273433, Q := 22402235520, lo := 1271726, hi := 2543448, k := 64288859285, N0 := 6684326883434451951644119874263915, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (40830367, 1), (11962710551770152410177, 1)], hprime := hprime_6839, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080988098193, Q := 1927409702400, lo := 1271749, hi := 2543495, k := 5531086598765, N0 := 49479242730048998485179022634275065235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14851, 1), (4643329839349, 1), (29754355320461311, 1)], hprime := hprime_6840, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080968102247, Q := 1927391182080, lo := 1271824, hi := 2543644, k := 5530708716715, N0 := 49478291853021030638071317138065478485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (11041194876949, 1), (5994454425013591781, 1)], hprime := hprime_6841, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080868122517, Q := 1927298580480, lo := 1272197, hi := 2544391, k := 5528819306465, N0 := 49473537604934998291832577689394376735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (3845294626211, 1), (585649398322010809, 1)], hprime := hprime_6842, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080788138733, Q := 1927224499200, lo := 1272496, hi := 2544989, k := 5527307778265, N0 := 49469734370930740682001331769309693735, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (7151, 1), (255197, 1), (6556603, 1), (306703882364531, 1)], hprime := hprime_6843, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080688159003, Q := 1927131897600, lo := 1272870, hi := 2545737, k := 5525418368015, N0 := 49464980534006129003661956417769087985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (281, 1), (45197, 1), (5569249178260864444243163, 1)], hprime := hprime_6844, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080568183327, Q := 1927020775680, lo := 1273319, hi := 2546635, k := 5523151075715, N0 := 49459276231214970146114239667149391485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4321346507, 1), (46118032049, 1), (10291309329373, 1)], hprime := hprime_6845, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080308236029, Q := 1926780011520, lo := 1274294, hi := 2548584, k := 5518238609065, N0 := 49446918036910469343329108174042632535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (154824361, 1), (13243801573157136475140869, 1)], hprime := hprime_6846, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080248248191, Q := 1926724450560, lo := 1274519, hi := 2549034, k := 5517104962915, N0 := 49444066365203214027104507912051696285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2273, 1), (124898520899, 1), (147392064961392533, 1)], hprime := hprime_6847, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080148268461, Q := 1926631848960, lo := 1274894, hi := 2549785, k := 5515215552665, N0 := 49439313761762864352463224851902578535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (84961, 1), (8412031, 1), (2868564950794842524899, 1)], hprime := hprime_6848, heq := rfl },
  { C := 3380195, D := 1824768, P := 2080068284677, Q := 1926557767680, lo := 1275194, hi := 2550386, k := 5513704024465, N0 := 49435511843475152879909944042635482735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (2010714779, 1), (8904671393, 1), (184966360973, 1)], hprime := hprime_6849, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079948309001, Q := 1926446645760, lo := 1275645, hi := 2551288, k := 5511436732165, N0 := 49429809240151199449679598893488503035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (1575521636258722479053803614709, 1)], hprime := hprime_6850, heq := rfl },
  { C := 3380195, D := 1824768, P := 1813722283957, Q := 1679867105280, lo := 12763987, hi := 25527970, k := 480315118465, N0 := 37585914531204854764314913859054660735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6905229803, 1), (225714635165579851171663, 1)], hprime := hprime_6851, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079668365757, Q := 1926187361280, lo := 1276699, hi := 2553395, k := 5506146383465, N0 := 49416504444897505745940148514329315735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (419, 1), (1770799, 1), (25811764061250309823267, 1)], hprime := hprime_6852, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079608377919, Q := 1926131800320, lo := 1276925, hi := 2553848, k := 5505012737315, N0 := 49413653650334614521234191659550104285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (571, 1), (489491640343, 1), (12884454813080387, 1)], hprime := hprime_6853, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079588381973, Q := 1926113280000, lo := 1277001, hi := 2553998, k := 5504634855265, N0 := 49412703403754158364905511112273944735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3014567, 1), (4425677159, 1), (153584248845409013, 1)], hprime := hprime_6854, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079548390081, Q := 1926076239360, lo := 1277151, hi := 2554300, k := 5503879091165, N0 := 49410802938004007430108107624196992035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (45863, 1), (369247, 1), (5023872923, 1), (23090442521, 1)], hprime := hprime_6855, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079308438729, Q := 1925853995520, lo := 1278057, hi := 2556111, k := 5499344506565, N0 := 49399400911004420401402499677045535035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (14285459, 1), (5505001331, 1), (174822175374029, 1)], hprime := hprime_6856, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079288442783, Q := 1925835475200, lo := 1278133, hi := 2556262, k := 5498966624515, N0 := 49398450801477771134373607162146207485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1124394043, 1), (1821828647044861805734973, 1)], hprime := hprime_6857, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079248450891, Q := 1925798434560, lo := 1278284, hi := 2556564, k := 5498210860415, N0 := 49396550609835233978175779738822918785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5471, 1), (16278515818756391764617361123, 1)], hprime := hprime_6858, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079108479269, Q := 1925668792320, lo := 1278813, hi := 2557623, k := 5495565686065, N0 := 49389900226899348399012938625182755535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (109, 1), (1289, 1), (64399, 1), (1950409, 1), (91310579879969, 1)], hprime := hprime_6859, heq := rfl },
  { C := 3380195, D := 1824768, P := 2079048491431, Q := 1925613231360, lo := 1279040, hi := 2558077, k := 5494432039915, N0 := 49387050199837775754385794751713803285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (143629691147, 1), (171792224012835873959, 1)], hprime := hprime_6860, heq := rfl },
  { C := 3380195, D := 1824768, P := 2078988503593, Q := 1925557670400, lo := 1279267, hi := 2558531, k := 5493298393765, N0 := 49384200255008487243338523697670950235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (599, 1), (1443407218249, 1), (338366238559784977, 1)], hprime := hprime_6861, heq := rfl },
  { C := 3380195, D := 1824768, P := 2078888523863, Q := 1925465068800, lo := 1279646, hi := 2559288, k := 5491408983515, N0 := 49379450529698082243992789317435304485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1361, 1), (11069, 1), (135922850611305530021183971, 1)], hprime := hprime_6862, heq := rfl },
  { C := 3380195, D := 1824768, P := 2078808540079, Q := 1925390987520, lo := 1279949, hi := 2559894, k := 5489897455315, N0 := 49375650913914326511675947452098986285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9689599357, 1), (14150466223, 1), (14933066472869, 1)], hprime := hprime_6863, heq := rfl },
  { C := 3380195, D := 1824768, P := 1813622304227, Q := 1679774503680, lo := 12813688, hi := 25627373, k := 478425708215, N0 := 37581770857828514248631858649170118985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (331, 1), (1069, 1), (8341836023317, 1), (18206422991357, 1)], hprime := hprime_6864, heq := rfl },
  { C := 3380195, D := 1824768, P := 2078348633321, Q := 1924965020160, lo := 1281695, hi := 2563386, k := 5481206168165, N0 := 49353805960171533659359718996615579035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (863, 1), (8867, 1), (246469, 1), (63831441833044850873, 1)], hprime := hprime_6865, heq := rfl },
  { C := 3380195, D := 1824768, P := 2078268649537, Q := 1924890938880, lo := 1281999, hi := 2563994, k := 5479694639965, N0 := 49350007331175187530001350964392451235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5922883, 1), (345514916625019170259566683, 1)], hprime := hprime_6866, heq := rfl },
  { C := 3380195, D := 1824768, P := 1813602308281, Q := 1679755983360, lo := 12823675, hi := 25647348, k := 478047826165, N0 := 37580942150564007523355205213668577035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (222629318743899810570511567866287, 1)], hprime := hprime_6867, heq := rfl },
  { C := 3380195, D := 1824768, P := 2078048694131, Q := 1924687215360, lo := 1282836, hi := 2565669, k := 5475537937415, N0 := 49339561855231173565414673053851425785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (347, 1), (13999, 1), (2685382050389, 1), (5408507725463, 1)], hprime := hprime_6868, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077908722509, Q := 1924557573120, lo := 1283370, hi := 2566736, k := 5472892763065, N0 := 49332915309801880886645896846762558535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (53993, 1), (301510502467, 1), (372889118695447, 1)], hprime := hprime_6869, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077788746833, Q := 1924446451200, lo := 1283827, hi := 2567652, k := 5470625470765, N0 := 49327218627202385074166394696294721235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1873, 1), (3142627, 1), (11983143193289148186871, 1)], hprime := hprime_6870, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077688767103, Q := 1924353849600, lo := 1284209, hi := 2568415, k := 5468736060515, N0 := 49322471642968117860816420963595715485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (4745481617035936934133420146369, 1)], hprime := hprime_6871, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077568791427, Q := 1924242727680, lo := 1284668, hi := 2569332, k := 5466468768215, N0 := 49316775563405372361255986155585938985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (35198039, 1), (106183577, 1), (4176959769523823, 1)], hprime := hprime_6872, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077548795481, Q := 1924224207360, lo := 1284744, hi := 2569485, k := 5466090886165, N0 := 49315826248790803052165864228472237035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (72271, 1), (4737788357, 1), (24782338496382667, 1)], hprime := hprime_6873, heq := rfl },
  { C := 3380195, D := 1824768, P := 187177655347, Q := 173363688960, lo := 12850119, hi := 25700234, k := 49236669895, N0 := 400305492966231315312981863766952505, pe := [(5, 1), (7, 1), (23327289283043, 1), (490296993373728449201, 1)], hprime := hprime_6874, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077268852237, Q := 1923964922880, lo := 1285816, hi := 2571628, k := 5460800537465, N0 := 49302536803563480950002673475518233735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (52290731274427, 1), (39098246856986980807, 1)], hprime := hprime_6875, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077208864399, Q := 1923909361920, lo := 1286045, hi := 2572088, k := 5459666891315, N0 := 49299689298291955068491629397782990285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5630501663, 1), (12520216160356173916117, 1)], hprime := hprime_6876, heq := rfl },
  { C := 3380195, D := 1824768, P := 189862334117, Q := 175850357760, lo := 1286665, hi := 2573328, k := 498787386545, N0 := 411871251035098149891005591290411855, pe := [(5, 1), (7, 1), (47, 2), (211, 1), (25247318766129583745145840647, 1)], hprime := hprime_6877, heq := rfl },
  { C := 3380195, D := 1824768, P := 2077008904939, Q := 1923724158720, lo := 1286812, hi := 2573621, k := 5455888070815, N0 := 49290198207953365317087230612298450785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (440177, 1), (4643505369968704177781320267, 1)], hprime := hprime_6878, heq := rfl },
  { C := 3380195, D := 1824768, P := 1813502328551, Q := 1679663381760, lo := 12873850, hi := 25747698, k := 476158415915, N0 := 37576798751295280786271726068537699285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (383, 1), (449, 1), (287503, 1), (1094029, 1), (347086794287537, 1)], hprime := hprime_6879, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076788949533, Q := 1923520435200, lo := 1287657, hi := 2575311, k := 5451731368265, N0 := 49279759063895229638150759797567063735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (2747168629, 1), (137017534788251158229, 1)], hprime := hprime_6880, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076768953587, Q := 1923501914880, lo := 1287734, hi := 2575465, k := 5451353486215, N0 := 49278810105620558241240086754633124985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1040405843, 1), (1964129705292721463586673, 1)], hprime := hprime_6881, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076668973857, Q := 1923409313280, lo := 1288118, hi := 2576234, k := 5449464075965, N0 := 49274065451301008145986509572340263235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2671, 1), (13948490787533, 1), (2886532295454617, 1)], hprime := hprime_6882, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076369034667, Q := 1923131508480, lo := 1289273, hi := 2578544, k := 5443795845215, N0 := 49259832858880426753223658349229997985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (1567, 1), (4229801969, 1), (156998801304693311, 1)], hprime := hprime_6883, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076309046829, Q := 1923075947520, lo := 1289505, hi := 2579006, k := 5442662199065, N0 := 49256986587093162875410706562886242535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (46589, 1), (2027257, 1), (43867355721603986381, 1)], hprime := hprime_6884, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076289050883, Q := 1923057427200, lo := 1289582, hi := 2579160, k := 5442284317015, N0 := 49256037848104582501379694371755234985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (521, 1), (65423, 1), (470621777, 1), (6701598564967591, 1)], hprime := hprime_6885, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076189071153, Q := 1922964825600, lo := 1289967, hi := 2579932, k := 5440394906765, N0 := 49251294290215487520524421448477029235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (8641, 1), (553526607098839658393914627, 1)], hprime := hprime_6886, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076109087369, Q := 1922890744320, lo := 1290276, hi := 2580549, k := 5438883378565, N0 := 49247499608368779802999948748706663035, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (151, 1), (797, 1), (140847576641, 1), (298955966371289, 1)], hprime := hprime_6887, heq := rfl },
  { C := 3380195, D := 1824768, P := 2076009107639, Q := 1922798142720, lo := 1290662, hi := 2581322, k := 5436993968315, N0 := 49242756461641105490044039922558953285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167, 1), (523914160807, 1), (752864444308662281, 1)], hprime := hprime_6888, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075869136017, Q := 1922668500480, lo := 1291204, hi := 2582404, k := 5434348793965, N0 := 49236116439973020741945174056607289235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (286541, 1), (2841823, 1), (2507337099947164364923, 1)], hprime := hprime_6889, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075769156287, Q := 1922575898880, lo := 1291590, hi := 2583178, k := 5432459383715, N0 := 49231373841460573986188417359966907485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5693, 1), (15383, 1), (278817478439, 1), (11944127478797, 1)], hprime := hprime_6890, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075509208989, Q := 1922335134720, lo := 1292598, hi := 2585192, k := 5427546917065, N0 := 49219044154347906157759196601241204535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4241, 1), (2519673505534117208203922339, 1)], hprime := hprime_6891, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075469217097, Q := 1922298094080, lo := 1292753, hi := 2585502, k := 5426791152965, N0 := 49217147416461302611916027593814082235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (70377068810314516807990487525741, 1)], hprime := hprime_6892, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075269257637, Q := 1922112890880, lo := 1293529, hi := 2587055, k := 5423012332465, N0 := 49207664275243512439899334686185798735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20420209523179933, 1), (99927561791432633, 1)], hprime := hprime_6893, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075209269799, Q := 1922057329920, lo := 1293762, hi := 2587521, k := 5421878686315, N0 := 49204819511048124344384051255987195285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (593, 1), (296753, 1), (46516232909, 1), (35609673275317, 1)], hprime := hprime_6894, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075089294123, Q := 1921946208000, lo := 1294228, hi := 2588454, k := 5419611394015, N0 := 49199130229354200554093102853868285985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (12268231, 1), (1269453854037026925829999, 1)], hprime := hprime_6895, heq := rfl },
  { C := 3380195, D := 1824768, P := 2075049302231, Q := 1921909167360, lo := 1294384, hi := 2588765, k := 5418855629915, N0 := 49197233875218256298289340337096293285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (217235687, 1), (9391225031308916866989857, 1)], hprime := hprime_6896, heq := rfl },
  { C := 3380195, D := 1824768, P := 189843819091, Q := 175833208320, lo := 1294587, hi := 2589171, k := 495687036775, N0 := 411790923138211212525855530995945625, pe := [(5, 4), (7, 2), (13446234224921182449823854073337, 1)], hprime := hprime_6897, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074989314393, Q := 1921853606400, lo := 1294617, hi := 2589232, k := 5417721983765, N0 := 49194389412541243359233590578126720235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19227619, 1), (106096925852671671887998531, 1)], hprime := hprime_6898, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074809350879, Q := 1921686923520, lo := 1295318, hi := 2590633, k := 5414321045315, N0 := 49185856517903909343545578217774596285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (379, 1), (4929469, 1), (83978917112022907393093, 1)], hprime := hprime_6899, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074789354933, Q := 1921668403200, lo := 1295396, hi := 2590789, k := 5413943163265, N0 := 49184908464184363416013506188527748735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (487, 1), (598298067387018354300933068021, 1)], hprime := hprime_6900, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074749363041, Q := 1921631362560, lo := 1295552, hi := 2591101, k := 5413187399165, N0 := 49183012384156032938809319736509420035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (397, 1), (1657, 1), (1063649, 1), (937606391, 1), (28521308791, 1)], hprime := hprime_6901, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074689375203, Q := 1921575801600, lo := 1295786, hi := 2591569, k := 5412053753015, N0 := 49180168332640440667652934074670342985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (514585009, 1), (59152187770492788606913, 1)], hprime := hprime_6902, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074669379257, Q := 1921557281280, lo := 1295864, hi := 2591725, k := 5411675870965, N0 := 49179220333742417495840777258374228235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2657, 1), (767543182733382243202219343977, 1)], hprime := hprime_6903, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074549403581, Q := 1921446159360, lo := 1296332, hi := 2592661, k := 5409408578665, N0 := 49173532532229608109987539605925104535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (13027506365143, 1), (12040360649282405351, 1)], hprime := hprime_6904, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074489415743, Q := 1921390598400, lo := 1296566, hi := 2593130, k := 5408274932515, N0 := 49170688754821629617430730008839691485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15881, 1), (7010317, 1), (17227337, 1), (1063127551916411, 1)], hprime := hprime_6905, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074389436013, Q := 1921297996800, lo := 1296957, hi := 2593911, k := 5406385522265, N0 := 49165949308546741315569098056866445735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (439, 1), (3709, 1), (878159, 1), (75046259648780105459, 1)], hprime := hprime_6906, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074369440067, Q := 1921279476480, lo := 1297035, hi := 2594067, k := 5406007640215, N0 := 49165001446702525033056729272947162985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1769528824919041, 1), (23513380320803171, 1)], hprime := hprime_6907, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074269460337, Q := 1921186874880, lo := 1297426, hi := 2594849, k := 5404118229965, N0 := 49160262274535250509794673385727581235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (257, 1), (557, 1), (837702256089413452107912533, 1)], hprime := hprime_6908, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074209472499, Q := 1921131313920, lo := 1297661, hi := 2595318, k := 5402984583815, N0 := 49157418880877931307277270279297297785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2038458174616542869885020538225059, 1)], hprime := hprime_6909, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074149484661, Q := 1921075752960, lo := 1297895, hi := 2595788, k := 5401850937665, N0 := 49154575569452896238339739992293113535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (646810211, 1), (51673945511, 1), (1967281464559, 1)], hprime := hprime_6910, heq := rfl },
  { C := 3380195, D := 1824768, P := 2074009513039, Q := 1920946110720, lo := 1298444, hi := 2596884, k := 5399205763315, N0 := 49147941495920030485851674731495958285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (36643, 1), (43691669530709986820237981, 1)], hprime := hprime_6911, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073909533309, Q := 1920853509120, lo := 1298836, hi := 2597668, k := 5397316353065, N0 := 49143203146075597298388347038537368535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1861, 1), (15107, 1), (1685711059573936835243369, 1)], hprime := hprime_6912, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073669581957, Q := 1920631265280, lo := 1299777, hi := 2599552, k := 5392781768465, N0 := 49131832038414844495714919195599210735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (291056734329047388973756222834627, 1)], hprime := hprime_6913, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073589598173, Q := 1920557184000, lo := 1300092, hi := 2600180, k := 5391270240265, N0 := 49128041961576048258663324383690399735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (40433, 1), (19891660277748575753407801, 1)], hprime := hprime_6914, heq := rfl },
  { C := 3380195, D := 1824768, P := 1813242381253, Q := 1679422617600, lo := 13006188, hi := 26012374, k := 471245949265, N0 := 37566026982216285006393026943736706735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1557786729513426705635207420432789, 1)], hprime := hprime_6915, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073349646821, Q := 1920334940160, lo := 1301035, hi := 2602068, k := 5386735655665, N0 := 49116672608204023639027183355175691535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (149, 1), (151, 1), (20719, 1), (27242147, 1), (2393831242960961, 1)], hprime := hprime_6916, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073289658983, Q := 1920279379200, lo := 1301272, hi := 2602540, k := 5385602009515, N0 := 49113830475441727818067830146612262485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2576206358328301, 1), (790561922773789139, 1)], hprime := hprime_6917, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073249667091, Q := 1920242338560, lo := 1301429, hi := 2602855, k := 5384846245415, N0 := 49111935765951466233861524018362253785, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (19, 1), (53, 1), (107, 1), (167, 1), (397, 1), (12809, 1), (762517631467496899, 1)], hprime := hprime_6918, heq := rfl },
  { C := 3380195, D := 1824768, P := 2073009715739, Q := 1920020094720, lo := 1302375, hi := 2604748, k := 5380311660815, N0 := 49100568276511215308702500230172460785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (557, 1), (4801, 1), (72949, 1), (216899, 1), (1552293234701527, 1)], hprime := hprime_6919, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072989719793, Q := 1920001574400, lo := 1302454, hi := 2604905, k := 5379933778765, N0 := 49099621045114510716969156395186605235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (1967593, 1), (9221998883, 1), (54977822542891, 1)], hprime := hprime_6920, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072889740063, Q := 1919908972800, lo := 1302849, hi := 2605695, k := 5378044368515, N0 := 49094885025184794647602225252634159485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2035865022815044356110397066250639, 1)], hprime := hprime_6921, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072869744117, Q := 1919890452480, lo := 1302928, hi := 2605853, k := 5377666486465, N0 := 49093937848609612811588796630599036735, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (25136875104977, 1), (224347953880701037, 1)], hprime := hprime_6922, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072649788711, Q := 1919686728960, lo := 1303797, hi := 2607592, k := 5373509783915, N0 := 49083519509319362928360149130670747285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5233, 1), (139967, 1), (280699, 1), (9899908380383088731, 1)], hprime := hprime_6923, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072589800873, Q := 1919631168000, lo := 1304035, hi := 2608067, k := 5372376137765, N0 := 49080678335933715332499312148745142235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8501, 1), (2840093, 1), (84298668026272392140473, 1)], hprime := hprime_6924, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072509817089, Q := 1919557086720, lo := 1304352, hi := 2608700, k := 5370864609565, N0 := 49076890232669738301364665003062712035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (355007, 1), (778343297113, 1), (7365151137225799, 1)], hprime := hprime_6925, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072449829251, Q := 1919501525760, lo := 1304589, hi := 2609175, k := 5369730963415, N0 := 49074049251159420350523531266464671785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (6628667770834704277417117255937, 1)], hprime := hprime_6926, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072269865737, Q := 1919334842880, lo := 1305303, hi := 2610602, k := 5366330024965, N0 := 49065526800022171299479366973227146235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (971, 1), (18701, 1), (16006895131196471332141937, 1)], hprime := hprime_6927, heq := rfl },
  { C := 3380195, D := 1824768, P := 2072149890061, Q := 1919223720960, lo := 1305779, hi := 2611554, k := 5364062732665, N0 := 49059845577092092600015954874865958535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3593, 1), (194263, 1), (200866933, 1), (14510525932955047, 1)], hprime := hprime_6928, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071989922493, Q := 1919075558400, lo := 1306414, hi := 2612825, k := 5361039676265, N0 := 49052271124852866720783947397924547735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (510246251617, 1), (19637942899457374439, 1)], hprime := hprime_6929, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071969926547, Q := 1919057038080, lo := 1306494, hi := 2612984, k := 5360661794215, N0 := 49051324359439105552669882873019920985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1268502133823917, 1), (1603512202598689967, 1)], hprime := hprime_6930, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071849950871, Q := 1918945916160, lo := 1306971, hi := 2613939, k := 5358394501915, N0 := 49045643958831868189005198968919725285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (32537083, 1), (317130703213, 1), (28157768179103, 1)], hprime := hprime_6931, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071570007627, Q := 1918686631680, lo := 1308086, hi := 2616168, k := 5353104153215, N0 := 49032390969917178640585624828203033985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2999, 1), (4889, 1), (10500799, 1), (1886596031021498893, 1)], hprime := hprime_6932, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071550011681, Q := 1918668111360, lo := 1308165, hi := 2616328, k := 5352726271165, N0 := 49031444396378747117491263548625972035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1709, 1), (273520043843, 1), (255862877267277271, 1)], hprime := hprime_6933, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071490023843, Q := 1918612550400, lo := 1308405, hi := 2616806, k := 5351592625015, N0 := 49028604730584975303928094922845518985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (150217, 1), (39388747, 1), (343614132698408478161, 1)], hprime := hprime_6934, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071450031951, Q := 1918575509760, lo := 1308564, hi := 2617125, k := 5350836860915, N0 := 49026711665740396391319245183117494285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4567, 1), (18394847, 1), (111001081, 1), (2449633386199, 1)], hprime := hprime_6935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2071270068437, Q := 1918408826880, lo := 1309283, hi := 2618562, k := 5347435922465, N0 := 49018193326217354019268721861184928735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (3617, 1), (1531282999859177344809435851, 1)], hprime := hprime_6936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070970129247, Q := 1918131022080, lo := 1310482, hi := 2620961, k := 5341767691715, N0 := 49003997738324632737448639379819303485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (434873, 1), (10693019615401085047305739, 1)], hprime := hprime_6937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070850153571, Q := 1918019900160, lo := 1310963, hi := 2621922, k := 5339500399415, N0 := 48998320078793533159779716123255747785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (174067, 1), (13520921, 1), (863318811902073657737, 1)], hprime := hprime_6938, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070790165733, Q := 1917964339200, lo := 1311203, hi := 2622403, k := 5338366753265, N0 := 48995481372376409571315063724113118735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (5288856799, 1), (1594005853344287542171, 1)], hprime := hprime_6939, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070710181949, Q := 1917890257920, lo := 1311524, hi := 2623044, k := 5336855225065, N0 := 48991696558403797883375329355474656535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33452289837679, 1), (60730850319701739971, 1)], hprime := hprime_6940, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790746942003, Q := 1658587257600, lo := 131221591, hi := 262443179, k := 46128643015, N0 := 36639703429281420308421422824956412985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (52392206066164885653401335304191, 1)], hprime := hprime_6941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070370250867, Q := 1917575412480, lo := 1312889, hi := 2625774, k := 5330431230215, N0 := 48975612729960500192298935874045492985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1200991486699, 1), (11349230449039733189, 1)], hprime := hprime_6942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070310263029, Q := 1917519851520, lo := 1313130, hi := 2626257, k := 5329297584065, N0 := 48972774681401649672473266030311657535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (883, 1), (7489, 1), (3975042410051, 1), (11036798250251, 1)], hprime := hprime_6943, heq := rfl },
  { C := 3380195, D := 1824768, P := 2070190287353, Q := 1917408729600, lo := 1313613, hi := 2627222, k := 5327030291765, N0 := 48967098830980801033561544801122284235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1695041, 1), (725034856223, 1), (97191680862119, 1)], hprime := hprime_6944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069990327893, Q := 1917223526400, lo := 1314418, hi := 2628834, k := 5323251471265, N0 := 48957639811233023378307545591816432735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (115213310422208830069995214609, 1)], hprime := hprime_6945, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069950336001, Q := 1917186485760, lo := 1314580, hi := 2629156, k := 5322495707165, N0 := 48955748116926513358696576175856728035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (84691, 1), (23970614330147998059012937099, 1)], hprime := hprime_6946, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069870352217, Q := 1917112404480, lo := 1314902, hi := 2629801, k := 5320984178965, N0 := 48951964837956538830914467769838784235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (23600081829403, 1), (6616464716014448951, 1)], hprime := hprime_6947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069750376541, Q := 1917001282560, lo := 1315386, hi := 2630770, k := 5318716886665, N0 := 48946290193609190817840881225565532535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (87603318228973, 1), (11949071194953947, 1)], hprime := hprime_6948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069710384649, Q := 1916964241920, lo := 1315548, hi := 2631093, k := 5317961122565, N0 := 48944398718588771821109572661408759035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (197, 1), (78646284410052177250366580887, 1)], hprime := hprime_6949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069510425189, Q := 1916779038720, lo := 1316356, hi := 2632709, k := 5314182302065, N0 := 48934941891701904394652181970132219535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2557, 1), (15080797, 1), (9300474259, 1), (332830235407, 1)], hprime := hprime_6950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069110506269, Q := 1916408632320, lo := 1317976, hi := 2635949, k := 5306624661065, N0 := 48916030979004307327733161235115780535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (171586824673129, 1), (11821702005232094821, 1)], hprime := hprime_6951, heq := rfl },
  { C := 3380195, D := 1824768, P := 2069090510323, Q := 1916390112000, lo := 1318057, hi := 2636112, k := 5306246779015, N0 := 48915085529307092296897061821028740985, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (83, 1), (21757, 1), (75503, 1), (2117239, 1), (18638158618741, 1)], hprime := hprime_6952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068970534647, Q := 1916278990080, lo := 1318544, hi := 2637086, k := 5303979486715, N0 := 48909413022999131756900168581834068485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1061, 1), (31481, 1), (503648813, 1), (1126755505583069, 1)], hprime := hprime_6953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068910546809, Q := 1916223429120, lo := 1318788, hi := 2637573, k := 5302845840565, N0 := 48906576893193577687271531191375881035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (204433999157, 1), (1417192468658180009491, 1)], hprime := hprime_6954, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068810567079, Q := 1916130827520, lo := 1319194, hi := 2638385, k := 5300956430315, N0 := 48901850192922730090290186250448011285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2027860260954705788525406852599959, 1)], hprime := hprime_6955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068750579241, Q := 1916075266560, lo := 1319438, hi := 2638873, k := 5299822784165, N0 := 48899014282403267043541209711792755035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (109, 1), (432631248456094780566301033207, 1)], hprime := hprime_6956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068690591403, Q := 1916019705600, lo := 1319682, hi := 2639361, k := 5298689138015, N0 := 48896178454116088130372105992563597985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (275591, 1), (387230020971720726261175391, 1)], hprime := hprime_6957, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068670595457, Q := 1916001185280, lo := 1319764, hi := 2639524, k := 5298311255965, N0 := 48895233196294202744555709823804123235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (4943, 1), (13711, 1), (101282393, 1), (414281967829777, 1)], hprime := hprime_6958, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068550619781, Q := 1915890063360, lo := 1320252, hi := 2640501, k := 5296043963665, N0 := 48889561841238220074677036056574839535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (12689, 1), (1413914140674350612394948437, 1)], hprime := hprime_6959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068450640051, Q := 1915797461760, lo := 1320659, hi := 2641316, k := 5294154553415, N0 := 48884835963290213813494419309907961785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (587459, 1), (84163827497784148845402361, 1)], hprime := hprime_6960, heq := rfl },
  { C := 3380195, D := 1824768, P := 2068370656267, Q := 1915723380480, lo := 1320985, hi := 2641968, k := 5292643025215, N0 := 48881055425396377071708071551426657985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (1804984812325932934951903678793, 1)], hprime := hprime_6961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067850761671, Q := 1915241852160, lo := 1323109, hi := 2646216, k := 5282818091915, N0 := 48856485492485417371891299963095815285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6234047377, 1), (41545324159, 1), (7822448381113, 1)], hprime := hprime_6962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067790773833, Q := 1915186291200, lo := 1323355, hi := 2646707, k := 5281684445765, N0 := 48853650897682500462420288535258146235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (11593, 1), (1920315247282264752309750403, 1)], hprime := hprime_6963, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067770777887, Q := 1915167770880, lo := 1323437, hi := 2646871, k := 5281306563715, N0 := 48852706051022035744503256463629167485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (2081, 1), (1160292053449967629080863321, 1)], hprime := hprime_6964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067710790049, Q := 1915112209920, lo := 1323683, hi := 2647362, k := 5280172917565, N0 := 48849871565862164346472075461692964035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (5428693, 1), (779014182086284433600947, 1)], hprime := hprime_6965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067650802211, Q := 1915056648960, lo := 1323929, hi := 2647854, k := 5279039271415, N0 := 48847037162934577082020767279182859785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (743, 1), (19181, 1), (332861086290128797463099, 1)], hprime := hprime_6966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067610810319, Q := 1915019608320, lo := 1324093, hi := 2648182, k := 5278283507315, N0 := 48845147606667454535486491168301734285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (27437, 1), (16214362810936227556311619, 1)], hprime := hprime_6967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067410850859, Q := 1914834405120, lo := 1324913, hi := 2649823, k := 5274504686815, N0 := 48835700373547069360014262743403434785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28429, 1), (71234203190199325582899057671, 1)], hprime := hprime_6968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067370858967, Q := 1914797364480, lo := 1325077, hi := 2650151, k := 5273748922715, N0 := 48833811036566037836359647484325240485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (38506327439, 1), (7512823959128971543343, 1)], hprime := hprime_6969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2067070919777, Q := 1914519559680, lo := 1326310, hi := 2652618, k := 5268080691965, N0 := 48819642174165659967998231316441855235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4253, 1), (20849, 1), (119563, 1), (31950829, 1), (31290637541, 1)], hprime := hprime_6970, heq := rfl },
  { C := 3380195, D := 1824768, P := 2066571021127, Q := 1914056551680, lo := 1328372, hi := 2656741, k := 5258633640715, N0 := 48796031971958593164055472115863946485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (167, 1), (227, 1), (1187, 1), (2526383, 1), (110531711, 1), (1477377949, 1)], hprime := hprime_6971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2066091118423, Q := 1913612064000, lo := 1330358, hi := 2660712, k := 5249564471515, N0 := 48773371550349039092822114152480968485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (991, 1), (21817, 1), (102437, 1), (29458340702708828371, 1)], hprime := hprime_6972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065991138693, Q := 1913519462400, lo := 1330772, hi := 2661542, k := 5247675061265, N0 := 48768651291607115292930806733264202735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (92039723, 1), (3209060080951924667969, 1)], hprime := hprime_6973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065971142747, Q := 1913500942080, lo := 1330855, hi := 2661708, k := 5247297179215, N0 := 48767707267269491910812502855896215985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (67, 1), (241, 1), (553654533199, 1), (2485838868852293, 1)], hprime := hprime_6974, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812662498819, Q := 1678885528320, lo := 13311583, hi := 26623162, k := 460287369815, N0 := 37542003215578469510696553779833871785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (1224854848761123129702451969829, 1)], hprime := hprime_6975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065851167071, Q := 1913389820160, lo := 1331353, hi := 2662704, k := 5245029886915, N0 := 48762043313119081263122382837015860285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (92219, 1), (2094955276879, 1), (10466451492947059, 1)], hprime := hprime_6976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065811175179, Q := 1913352779520, lo := 1331519, hi := 2663036, k := 5244274122815, N0 := 48760155401497641388185563114656718785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (427220571881, 1), (77588226111354667199, 1)], hprime := hprime_6977, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812642502873, Q := 1678867008000, lo := 13322373, hi := 26644743, k := 459909487765, N0 := 37541174946886144831179222047938192235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (59617, 1), (4072463, 1), (10175600443, 1), (630134537413, 1)], hprime := hprime_6978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065611215719, Q := 1913167576320, lo := 1332351, hi := 2664698, k := 5240495302315, N0 := 48750716391605669570700616632368339285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (439, 1), (158792950249061598986660551189, 1)], hprime := hprime_6979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065551227881, Q := 1913112015360, lo := 1332600, hi := 2665197, k := 5239361656165, N0 := 48747884866808026981544857129771707035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (499, 1), (3907, 1), (3165004002581, 1), (6685812764077, 1)], hprime := hprime_6980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065511235989, Q := 1913074974720, lo := 1332767, hi := 2665530, k := 5238605892065, N0 := 48745997229294200885207613472166229535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (200547256841, 1), (10079406656562577780349, 1)], hprime := hprime_6981, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790706950111, Q := 1658550216960, lo := 133404335, hi := 266808667, k := 45372878915, N0 := 36638066929163338165015769694657892285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1091, 1), (2029, 1), (4602023507, 1), (1796848919088401, 1)], hprime := hprime_6982, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812602510981, Q := 1678829967360, lo := 13344007, hi := 26688012, k := 459153723665, N0 := 37539518436912256850004516190622199535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (22153, 1), (145819, 1), (693809, 1), (3033048509179067, 1)], hprime := hprime_6983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065091321123, Q := 1912686048000, lo := 1334517, hi := 2669031, k := 5230670369015, N0 := 48726179241965317791393142388575710985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (424909, 1), (25497887, 1), (457008037, 1), (24005027677, 1)], hprime := hprime_6984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2065011337339, Q := 1912611966720, lo := 1334851, hi := 2669699, k := 5229158840815, N0 := 48722404844082029690237298480576480785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1744801, 1), (1157965307981134350533946059, 1)], hprime := hprime_6985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064851369771, Q := 1912463804160, lo := 1335520, hi := 2671037, k := 5226135784415, N0 := 48714856486887635533684932368183882785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (2521, 1), (2953, 1), (43951, 1), (28451775541985919229, 1)], hprime := hprime_6986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064771385987, Q := 1912389722880, lo := 1335854, hi := 2671706, k := 5224624256215, N0 := 48711082527576529478288410163790514985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (414918064699, 1), (2191944798870423341, 1)], hprime := hprime_6987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064591422473, Q := 1912223040000, lo := 1336608, hi := 2673213, k := 5221223317765, N0 := 48702591653636387721915408530175082235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (19230811, 1), (397971883, 1), (4325984723451173, 1)], hprime := hprime_6988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064471446797, Q := 1912111918080, lo := 1337111, hi := 2674219, k := 5218956025465, N0 := 48696931482171047218899438204895289735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (157, 1), (102763, 1), (8093369, 1), (132036761, 1), (894092401, 1)], hprime := hprime_6989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064411458959, Q := 1912056357120, lo := 1337363, hi := 2674722, k := 5217822379315, N0 := 48694101519786803167761262271394542285, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (149, 1), (20897, 1), (88843, 1), (104891471, 1), (314893150931, 1)], hprime := hprime_6990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064351471121, Q := 1912000796160, lo := 1337614, hi := 2675226, k := 5216688733165, N0 := 48691271639634843250202959157319894035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (641, 1), (62969, 1), (1220099272010390311375681, 1)], hprime := hprime_6991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064251491391, Q := 1911908194560, lo := 1338034, hi := 2676066, k := 5214799322915, N0 := 48686555355453319240005504677031256285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (595726133898523, 1), (3389027788227367933, 1)], hprime := hprime_6992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064191503553, Q := 1911852633600, lo := 1338286, hi := 2676570, k := 5213665676765, N0 := 48683725694587450345326862414759539235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1274771, 1), (118097237, 1), (1774021153, 1), (7559025919, 1)], hprime := hprime_6993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2064051531931, Q := 1911722991360, lo := 1338875, hi := 2677747, k := 5211020502415, N0 := 48677123472359305666109535878338140785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (212284243817621, 1), (49783624410835169, 1)], hprime := hprime_6994, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063771588687, Q := 1911463706880, lo := 1340054, hi := 2680104, k := 5205730153715, N0 := 48663920371030323822812805522788297485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7621843, 1), (264764545161973739381171173, 1)], hprime := hprime_6995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063711600849, Q := 1911408145920, lo := 1340307, hi := 2680610, k := 5204596507565, N0 := 48661091368022727996773145815925374035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (499, 1), (130446472441040215165834657861, 1)], hprime := hprime_6996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063691604903, Q := 1911389625600, lo := 1340391, hi := 2680779, k := 5204218625515, N0 := 48660148385294036973333230984621310485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (231001, 1), (213052867, 1), (41000100376866450917, 1)], hprime := hprime_6997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063651613011, Q := 1911352584960, lo := 1340560, hi := 2681116, k := 5203462861415, N0 := 48658262447247416304313358928488549785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1873, 1), (694717, 1), (8873017861, 1), (183383125403, 1)], hprime := hprime_6998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063571629227, Q := 1911278503680, lo := 1340897, hi := 2681792, k := 5201951333215, N0 := 48654490680797220477713445242124493985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (7951, 1), (612677711, 1), (2638044865857222007, 1)], hprime := hprime_6999, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063411661659, Q := 1911130341120, lo := 1341573, hi := 2683143, k := 5198928276815, N0 := 48646947586469010870272939573002244785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1192102435569337, 1), (1692211934265937507, 1)], hprime := hprime_7000, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812462539359, Q := 1678700325120, lo := 13420291, hi := 26840579, k := 456508549315, N0 := 37533720939816643383422600558007572285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1461391, 1), (43123228403, 1), (851645118571127, 1)], hprime := hprime_7001, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063271690037, Q := 1911000698880, lo := 1342165, hi := 2684327, k := 5196283102465, N0 := 48640347858620151576311755225839188735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (38056911151847203514849643591313, 1)], hprime := hprime_7002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063091726523, Q := 1910834016000, lo := 1342927, hi := 2685850, k := 5192882164015, N0 := 48631863152101319838429215049181195985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (241, 1), (34273, 1), (482394270103, 1), (16326783883811, 1)], hprime := hprime_7003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2063051734631, Q := 1910796975360, lo := 1343096, hi := 2686189, k := 5192126399915, N0 := 48629977762269926726608495122555763285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1194329, 1), (56583581, 1), (1755308583203536523, 1)], hprime := hprime_7004, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062991746793, Q := 1910741414400, lo := 1343350, hi := 2686698, k := 5190992753765, N0 := 48627149746049740503527309248806030235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (601, 1), (1153, 1), (4940517864849488561594917, 1)], hprime := hprime_7005, heq := rfl },
  { C := 3380195, D := 1824768, P := 133206230029, Q := 123375510720, lo := 1343356, hi := 2686709, k := 335178150265, N0 := 202736949546126569637610176163827335, pe := [(5, 1), (7, 1), (23, 1), (919, 1), (8322017489, 1), (32930088035472446317, 1)], hprime := hprime_7006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062611823819, Q := 1910389528320, lo := 1344963, hi := 2689923, k := 5183812994815, N0 := 48609240886271603748256845299508246785, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (2165119600619017572139978450889, 1)], hprime := hprime_7007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062571831927, Q := 1910352487680, lo := 1345133, hi := 2690264, k := 5183057230715, N0 := 48607355935012392682195447076488676485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (925033585627160978818993604941, 1)], hprime := hprime_7008, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812402551521, Q := 1678644764160, lo := 13453255, hi := 26906507, k := 455374903165, N0 := 37531236435258044501330139033549564035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4831, 1), (18314604109, 1), (17590210354218267371, 1)], hprime := hprime_7009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062491848143, Q := 1910278406400, lo := 1345473, hi := 2690944, k := 5181545702515, N0 := 48603586142137016061512481056351001485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3413, 1), (15913, 1), (2261913049247, 1), (16406532033173, 1)], hprime := hprime_7010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062391868413, Q := 1910185804800, lo := 1345899, hi := 2691795, k := 5179656292265, N0 := 48598874106623505619608455579744155735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1361, 1), (3079, 1), (7741, 1), (17839, 1), (279574271, 1), (429544691, 1)], hprime := hprime_7011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062371872467, Q := 1910167284480, lo := 1345984, hi := 2691965, k := 5179278410215, N0 := 48597931726931564909087608090898152985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (797, 1), (4798014804904888240165604081, 1)], hprime := hprime_7012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062311884629, Q := 1910111723520, lo := 1346240, hi := 2692476, k := 5178144764065, N0 := 48595104642677265533244980837310877535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49999, 1), (165612574141097, 1), (243360802882003, 1)], hprime := hprime_7013, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062211904899, Q := 1910019121920, lo := 1346666, hi := 2693329, k := 5176255353815, N0 := 48590393018325175759240319457834527785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (109, 1), (257, 1), (1439, 1), (943119796008914163542429, 1)], hprime := hprime_7014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062091929223, Q := 1909908000000, lo := 1347178, hi := 2694352, k := 5173988061515, N0 := 48584739370621043186894259473691938485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2579, 1), (9055931681, 1), (86263709850312078061, 1)], hprime := hprime_7015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2062071933277, Q := 1909889479680, lo := 1347263, hi := 2694523, k := 5173610179465, N0 := 48583797127982909365673200017222767735, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (1117, 1), (52187774779109, 1), (204501044796277, 1)], hprime := hprime_7016, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812362559629, Q := 1678607723520, lo := 13475323, hi := 26950642, k := 454619139065, N0 := 37529580144570247543035094028036502535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1556275353289249327930130376447709, 1)], hprime := hprime_7017, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061951957601, Q := 1909778357760, lo := 1347775, hi := 2695547, k := 5171342887165, N0 := 48578143864029436083366546523735308035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (677, 1), (859, 1), (51700770472546567888752589, 1)], hprime := hprime_7018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061911965709, Q := 1909741317120, lo := 1347946, hi := 2695889, k := 5170587123065, N0 := 48576259515806975330224215643173798535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1038077927, 1), (277209945341521254261581, 1)], hprime := hprime_7019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061791990033, Q := 1909630195200, lo := 1348459, hi := 2696915, k := 5168319830765, N0 := 48570606690425684093676883853292201235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4297, 1), (7499, 1), (131939, 1), (161141, 1), (2939938950463637, 1)], hprime := hprime_7020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061672014357, Q := 1909519073280, lo := 1348972, hi := 2697941, k := 5166052538465, N0 := 48564954193973529391449043341115000735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (149, 1), (2203, 1), (17033, 1), (3304587891964810041271, 1)], hprime := hprime_7021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061612026519, Q := 1909463512320, lo := 1349229, hi := 2698455, k := 5164918892315, N0 := 48562128069095878240704932314165549285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (416659, 1), (6640036807, 1), (727878999990500443, 1)], hprime := hprime_7022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061552038681, Q := 1909407951360, lo := 1349486, hi := 2698969, k := 5163785246165, N0 := 48559302026450511223540694106642197035, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (61, 1), (719, 1), (1307, 1), (334123861, 1), (278870140183469, 1)], hprime := hprime_7023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061492050843, Q := 1909352390400, lo := 1349743, hi := 2699483, k := 5162651600015, N0 := 48556476066037428339956328718544943985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2892053, 1), (99461637924193119473669609, 1)], hprime := hprime_7024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061412067059, Q := 1909278309120, lo := 1350086, hi := 2700169, k := 5161140071815, N0 := 48552708246736870925190310364633649785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (130973, 1), (5498947, 1), (2795534679337552821589, 1)], hprime := hprime_7025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061372075167, Q := 1909241268480, lo := 1350257, hi := 2700512, k := 5160384307715, N0 := 48550824391908114973527216400628735485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2013303934974419032698619796833039, 1)], hprime := hprime_7026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061352079221, Q := 1909222748160, lo := 1350343, hi := 2700683, k := 5160006425665, N0 := 48549882478199117686625648221863961535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (6971, 1), (7589, 1), (319796951714796954942469, 1)], hprime := hprime_7027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2061112127869, Q := 1909000504320, lo := 1351374, hi := 2702744, k := 5155471841065, N0 := 48538580226370946068165727845046200535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4041014441, 1), (498091809302265009513349, 1)], hprime := hprime_7028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060812188679, Q := 1908722699520, lo := 1352664, hi := 2705325, k := 5149803610315, N0 := 48524454261812124550637965811111231285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (1933523, 1), (1267596098470964637718073, 1)], hprime := hprime_7029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060412269759, Q := 1908352293120, lo := 1354389, hi := 2708776, k := 5142245969315, N0 := 48505622840322523277596003854657352285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1091, 1), (10093, 1), (332489, 1), (5134506831206176691, 1)], hprime := hprime_7030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060392273813, Q := 1908333772800, lo := 1354476, hi := 2708948, k := 5141868087265, N0 := 48504681365185708036453757379498440735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (3015577927303342401147783399167, 1)], hprime := hprime_7031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060352281921, Q := 1908296732160, lo := 1354649, hi := 2709294, k := 5141112323165, N0 := 48502798442322838932029222035655984035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3361, 1), (10987, 1), (12334206359, 1), (4415914775597093, 1)], hprime := hprime_7032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060272298137, Q := 1908222650880, lo := 1354994, hi := 2709986, k := 5139600794965, N0 := 48499032706240146234619981773872536235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (1051, 1), (1777, 1), (809587, 1), (997212581, 1), (2856192743, 1)], hprime := hprime_7033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060092334623, Q := 1908055968000, lo := 1355773, hi := 2711543, k := 5136199856515, N0 := 48490560334563934533718364511129423485, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (58247881987, 1), (93049895265229332007, 1)], hprime := hprime_7034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2060052342731, Q := 1908018927360, lo := 1355946, hi := 2711890, k := 5135444092415, N0 := 48488677685808679207893405232040630785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (126127, 1), (2754506003, 1), (5787637014074212439, 1)], hprime := hprime_7035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059972358947, Q := 1907944846080, lo := 1356293, hi := 2712583, k := 5133932564215, N0 := 48484912497941214067683317099764510985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4555318996215619, 1), (441367707611026481, 1)], hprime := hprime_7036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059912371109, Q := 1907889285120, lo := 1356553, hi := 2713103, k := 5132798918065, N0 := 48482088702978280035035602623221203535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3851, 1), (83857, 1), (317171, 1), (1785613, 1), (10992599490569, 1)], hprime := hprime_7037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059852383271, Q := 1907833724160, lo := 1356813, hi := 2713623, k := 5131665271915, N0 := 48479264990247630135967760966103995285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30727, 1), (65425733463717537408999189617, 1)], hprime := hprime_7038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059792395433, Q := 1907778163200, lo := 1357073, hi := 2714144, k := 5130531625765, N0 := 48476441359749264370479792128412886235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14833199482411337, 1), (135521633367757297, 1)], hprime := hprime_7039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059672419757, Q := 1907667041280, lo := 1357594, hi := 2715185, k := 5128264333465, N0 := 48470794345449385240243472911308965735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (41020107178146707943014105803661, 1)], hprime := hprime_7040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059512452189, Q := 1907518878720, lo := 1358289, hi := 2716576, k := 5125241277065, N0 := 48463265504717092119980922609377244535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2400841, 1), (155805150751, 1), (47544660904523, 1)], hprime := hprime_7041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059492456243, Q := 1907500358400, lo := 1358376, hi := 2716750, k := 5124863395015, N0 := 48462324440741697546738040231348828985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (12979, 1), (2122537997, 1), (23077872658604573, 1)], hprime := hprime_7042, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812162600169, Q := 1678422520320, lo := 13586770, hi := 27173537, k := 450840318565, N0 := 37521299239346490308759021129978523035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1555931960993012245853577488284409, 1)], hprime := hprime_7043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059392476513, Q := 1907407756800, lo := 1358811, hi := 2717620, k := 5122973984765, N0 := 48457619257918531569823416373583583235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1277, 1), (567991, 1), (571049, 1), (212854487, 1), (3256028747, 1)], hprime := hprime_7044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059252504891, Q := 1907278114560, lo := 1359421, hi := 2718839, k := 5120328810415, N0 := 48451032385716758492182349463367368785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (6563, 1), (43733609704947138897130690399, 1)], hprime := hprime_7045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059212512999, Q := 1907241073920, lo := 1359595, hi := 2719188, k := 5119573046315, N0 := 48449150504462821746436203165588835285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (11825888176726307, 1), (13068380772520049, 1)], hprime := hprime_7046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059152525161, Q := 1907185512960, lo := 1359857, hi := 2719711, k := 5118439400165, N0 := 48446327751108820072466877735109451035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (43607, 1), (517639465632393740671142983, 1)], hprime := hprime_7047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059092537323, Q := 1907129952000, lo := 1360118, hi := 2720234, k := 5117305754015, N0 := 48443505079987102532077425124056165985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107999, 1), (79011155807, 1), (235418258761660123, 1)], hprime := hprime_7048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2059072541377, Q := 1907111431680, lo := 1360206, hi := 2720408, k := 5116927871965, N0 := 48442564207887037603854245991355315235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3361, 1), (41011, 1), (1407751993, 1), (10352490362123363, 1)], hprime := hprime_7049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2058952565701, Q := 1907000309760, lo := 1360729, hi := 2721456, k := 5114660579665, N0 := 48436919167161977679534874440477775535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (691, 1), (223597964709768335787465731123, 1)], hprime := hprime_7050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2058712614349, Q := 1906778065920, lo := 1361778, hi := 2723553, k := 5110125995065, N0 := 48425630072499267433854605171835886535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2008112381194247042664507782369309, 1)], hprime := hprime_7051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2058412675159, Q := 1906500261120, lo := 1363092, hi := 2726180, k := 5104457764315, N0 := 48411520554397272632301407023120757285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (85021, 1), (8441884397, 1), (1519294828085327, 1)], hprime := hprime_7052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2058372683267, Q := 1906463220480, lo := 1363267, hi := 2726531, k := 5103702000215, N0 := 48409639440644654466634073706652482985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1307678447, 1), (1535124545962820410471037, 1)], hprime := hprime_7053, heq := rfl },
  { C := 3380195, D := 1824768, P := 1812062620439, Q := 1678329918720, lo := 13643197, hi := 27286391, k := 448950908315, N0 := 37517159129369128914870454761891613285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2351, 1), (28277, 1), (3343171671297841685572531, 1)], hprime := hprime_7054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2058052748131, Q := 1906166895360, lo := 1364672, hi := 2729341, k := 5097655887415, N0 := 48394591846340255278573372285723875785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (171049, 1), (617497814288149703579966489, 1)], hprime := hprime_7055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2057952768401, Q := 1906074293760, lo := 1365111, hi := 2730220, k := 5095766477165, N0 := 48389889952808454644853661205002598035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (178897, 1), (7082069, 1), (14548837, 1), (6403640712697, 1)], hprime := hprime_7056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2057812796779, Q := 1905944651520, lo := 1365728, hi := 2731452, k := 5093121302815, N0 := 48383307685614593047685472182647938785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (74831, 1), (26811847468215478496810073589, 1)], hprime := hprime_7057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2057752808941, Q := 1905889090560, lo := 1365992, hi := 2731981, k := 5091987656665, N0 := 48380486851013887823913179205444202535, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (1307057, 1), (1825124289713809679689957, 1)], hprime := hprime_7058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2057412877859, Q := 1905574245120, lo := 1367491, hi := 2734980, k := 5085563661815, N0 := 48364503674886369634601116701560459785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (26125024027, 1), (2476401604322913150007, 1)], hprime := hprime_7059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2057212918399, Q := 1905389041920, lo := 1368375, hi := 2736747, k := 5081784841315, N0 := 48355103040060326821056819284785040285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (724313, 1), (31105612694121783178277087, 1)], hprime := hprime_7060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2057172926507, Q := 1905352001280, lo := 1368552, hi := 2737101, k := 5081029077215, N0 := 48353223022738163769787790227331421985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (3006161631359615471330546020417, 1)], hprime := hprime_7061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2056793003533, Q := 1905000115200, lo := 1370236, hi := 2740468, k := 5073849318265, N0 := 48335364680993246410419195012133913735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2229246413, 1), (29004004444817876770063, 1)], hprime := hprime_7062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2056613040019, Q := 1904833432320, lo := 1371035, hi := 2742066, k := 5070448379815, N0 := 48326906617734473952415448329532061785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (1176757792324736638906069902853, 1)], hprime := hprime_7063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2056213121099, Q := 1904463025920, lo := 1372814, hi := 2745626, k := 5062890738815, N0 := 48308113571310801683314135438591142785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2003239210918963370653706632328059, 1)], hprime := hprime_7064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2056193125153, Q := 1904444505600, lo := 1372903, hi := 2745804, k := 5062512856765, N0 := 48307174014927282892368921416707879235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55661, 1), (330764581729, 1), (108806380103400181, 1)], hprime := hprime_7065, heq := rfl },
  { C := 3380195, D := 1824768, P := 2056153133261, Q := 1904407464960, lo := 1373082, hi := 2746160, k := 5061757092665, N0 := 48305294929571006688338450979416718535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (383, 1), (863, 1), (84217180237, 1), (92376126637427, 1)], hprime := hprime_7066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2056093145423, Q := 1904351904000, lo := 1373349, hi := 2746695, k := 5060623446515, N0 := 48302476370063495826942639339668393485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (941, 1), (1019, 1), (4261219, 1), (322843883, 1), (116801535941, 1)], hprime := hprime_7067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055913181909, Q := 1904185221120, lo := 1374153, hi := 2748302, k := 5057222508065, N0 := 48294021184934668044234441336980013535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (449, 1), (10917554587, 1), (24031753883525736079, 1)], hprime := hprime_7068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055853194071, Q := 1904129660160, lo := 1374421, hi := 2748838, k := 5056088861915, N0 := 48291202954356293717158120974936085285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 2), (3024953, 1), (290481047048547526534057, 1)], hprime := hprime_7069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055773210287, Q := 1904055578880, lo := 1374778, hi := 2749553, k := 5054577333715, N0 := 48287445441502014377736162655762557485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (105388533979728743581165168339781, 1)], hprime := hprime_7070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055653234611, Q := 1903944456960, lo := 1375315, hi := 2750626, k := 5052310041415, N0 := 48281809446328209147202801241755929785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (353, 1), (99270407287, 1), (1843062524146743499, 1)], hprime := hprime_7071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055613242719, Q := 1903907416320, lo := 1375494, hi := 2750984, k := 5051554277315, N0 := 48279930854365637744651567721021364285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (25033, 1), (1044925036417, 1), (57246630774287, 1)], hprime := hprime_7072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055473271097, Q := 1903777774080, lo := 1376121, hi := 2752238, k := 5048909102965, N0 := 48273356070309632303251805266441732235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1919269307813357269318607577523, 1)], hprime := hprime_7073, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055173331907, Q := 1903499969280, lo := 1377466, hi := 2754930, k := 5043240872215, N0 := 48259268754924353568264268362773386985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (28684759, 1), (151181587, 1), (15912754678629427, 1)], hprime := hprime_7074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055113344069, Q := 1903444408320, lo := 1377736, hi := 2755469, k := 5042107226065, N0 := 48256451538544150222006379440318015535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (208995047, 1), (9574853185400598468106147, 1)], hprime := hprime_7075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2055073352177, Q := 1903407367680, lo := 1377915, hi := 2755828, k := 5041351461965, N0 := 48254573439975283620934382836140045235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2001019010573306391081666300482689, 1)], hprime := hprime_7076, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811822669087, Q := 1678107674880, lo := 13780580, hi := 27561157, k := 444416323715, N0 := 37507223797389348416776454098645487485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6053, 1), (117671, 1), (6273691, 1), (348068250995134783, 1)], hprime := hprime_7077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054953376501, Q := 1903296245760, lo := 1378455, hi := 2756907, k := 5039084169665, N0 := 48248939363554774840598053875409065535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12473, 1), (248131861, 1), (646468025601648226553, 1)], hprime := hprime_7078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054873392717, Q := 1903222164480, lo := 1378815, hi := 2757627, k := 5037572641465, N0 := 48245183495346178172773551944757521735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (585019, 1), (7109280203, 1), (20914296342052499, 1)], hprime := hprime_7079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054773412987, Q := 1903129562880, lo := 1379265, hi := 2758527, k := 5035683231215, N0 := 48240488865666142671942606580008339985, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (74164263893, 1), (78638572883500231961, 1)], hprime := hprime_7080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054653437311, Q := 1903018440960, lo := 1379806, hi := 2759609, k := 5033415938915, N0 := 48234855611568475227405005813538352285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (59546946133183, 1), (13660157106988547, 1)], hprime := hprime_7081, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790626966327, Q := 1658476135680, lo := 137995485, hi := 275990968, k := 43861350715, N0 := 36634794038570219389644293859962316485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (593, 1), (95093, 1), (729713, 1), (326717742067486619, 1)], hprime := hprime_7082, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054513465689, Q := 1902888798720, lo := 1380437, hi := 2760872, k := 5030770764565, N0 := 48228283897517744106320495284199757035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (571, 1), (12154932341, 1), (7028166341832257159, 1)], hprime := hprime_7083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054453477851, Q := 1902833237760, lo := 1380708, hi := 2761413, k := 5029637118415, N0 := 48225467585692666229441207375431476785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1999812049997622485152030162779659, 1)], hprime := hprime_7084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054413485959, Q := 1902796197120, lo := 1380889, hi := 2761775, k := 5028881354315, N0 := 48223590090160549941288278113711567285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (449, 1), (9787495166327, 1), (638211817184441, 1)], hprime := hprime_7085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054353498121, Q := 1902740636160, lo := 1381160, hi := 2762317, k := 5027747708165, N0 := 48220773915389278953708778237320119035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1699, 1), (4888621, 1), (546298267, 1), (62956314940459, 1)], hprime := hprime_7086, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811762681249, Q := 1678052113920, lo := 13815365, hi := 27630726, k := 443282677565, N0 := 37504740169975113626202635981399204035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (38548019, 1), (25012808782419937368247, 1)], hprime := hprime_7087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054213526499, Q := 1902610993920, lo := 1381793, hi := 2763582, k := 5025102533815, N0 := 48214203160715196057722783934619347785, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (263, 1), (18121, 1), (3525355003681772130008507, 1)], hprime := hprime_7088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2054113546769, Q := 1902518392320, lo := 1382245, hi := 2764487, k := 5023213123565, N0 := 48209510038627036339189506926015318035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1999150322978521100526208041717409, 1)], hprime := hprime_7089, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811742685303, Q := 1678033593600, lo := 13826999, hi := 27653995, k := 442904795515, N0 := 37503912312444209614584668346634020485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (311, 1), (65647, 1), (1934531, 1), (3028970121951776489, 1)], hprime := hprime_7090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053993571093, Q := 1902407270400, lo := 1382789, hi := 2765574, k := 5020945831265, N0 := 48203878593639619833409108186919512735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (131, 1), (467, 1), (3037789, 1), (100522934604745387859, 1)], hprime := hprime_7091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053913587309, Q := 1902333189120, lo := 1383151, hi := 2766299, k := 5019434303065, N0 := 48200124479719751348621893070691418535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1667, 1), (700831, 1), (25535077907415978909451, 1)], hprime := hprime_7092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053853599471, Q := 1902277628160, lo := 1383423, hi := 2766843, k := 5018300656915, N0 := 48197308990217514807541333356184130285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1665137, 1), (59925067547, 1), (20029818836703581, 1)], hprime := hprime_7093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053813607579, Q := 1902240587520, lo := 1383605, hi := 2767206, k := 5017544892815, N0 := 48195432042900626076587556223971548785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (775958778619483, 1), (28939428751529657, 1)], hprime := hprime_7094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053793611633, Q := 1902222067200, lo := 1383695, hi := 2767388, k := 5017167010765, N0 := 48194493582947562400040646461102941235, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (13291, 1), (98990774697734111506220141, 1)], hprime := hprime_7095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053753619741, Q := 1902185026560, lo := 1383877, hi := 2767751, k := 5016411246665, N0 := 48192616690452196424806784541841092535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (60418067, 1), (1310002627, 1), (1942275786443177, 1)], hprime := hprime_7096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053573656227, Q := 1902018343680, lo := 1384694, hi := 2769386, k := 5013010308215, N0 := 48184171126500612270943706412006318985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (270463, 1), (7387700239338024525890007853, 1)], hprime := hprime_7097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053553660281, Q := 1901999823360, lo := 1384785, hi := 2769567, k := 5012632426165, N0 := 48183232776190594105836627075039177035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (3117911, 1), (5873883341, 1), (65603557157093, 1)], hprime := hprime_7098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053493672443, Q := 1901944262400, lo := 1385058, hi := 2770113, k := 5011498780015, N0 := 48180417780082062366235304277088483985, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (23, 1), (53, 1), (109, 1), (281, 1), (11482215357765461663934911, 1)], hprime := hprime_7099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2053153741361, Q := 1901629416960, lo := 1386606, hi := 2773209, k := 5005074785165, N0 := 48164467688743527253892072788971986035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (277, 1), (15818357, 1), (1733175767344290902287, 1)], hprime := hprime_7100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052973777847, Q := 1901462734080, lo := 1387427, hi := 2774852, k := 5001673846715, N0 := 48156024591760467107425179241920188485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (153610183868197155002233462230403, 1)], hprime := hprime_7101, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052853802171, Q := 1901351612160, lo := 1387975, hi := 2775948, k := 4999406554415, N0 := 48150396271599847677679947641016152785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (971, 1), (7477, 1), (557852096507180082276689, 1)], hprime := hprime_7102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052773818387, Q := 1901277530880, lo := 1388341, hi := 2776679, k := 4997895026215, N0 := 48146644240897843910249510616915904985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3079, 1), (648438910755426662612568195941, 1)], hprime := hprime_7103, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811642705573, Q := 1677940992000, lo := 13885471, hi := 27770939, k := 441015385265, N0 := 37499773161843496445794618205184934735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (515891338639, 1), (430610978341046962093, 1)], hprime := hprime_7104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052653842711, Q := 1901166408960, lo := 1388890, hi := 2777777, k := 4995627733915, N0 := 48141016468952452037703431145519197285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (883, 1), (80910435329, 1), (56909039548272407, 1)], hprime := hprime_7105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052553862981, Q := 1901073807360, lo := 1389348, hi := 2778693, k := 4993738323665, N0 := 48136326910263271440964642978712799535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2971, 1), (21673115031324654347810446609, 1)], hprime := hprime_7106, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811622709627, Q := 1677922471680, lo := 13897225, hi := 27794448, k := 440637503215, N0 := 37498945359134115189896565783370483985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (2544555672161, 1), (236772808472533279, 1)], hprime := hprime_7107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052253923791, Q := 1900796002560, lo := 1390723, hi := 2781444, k := 4988070092915, N0 := 48122259604733798543746158802061926285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (48119556197, 1), (5924327958657890840021, 1)], hprime := hprime_7108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2052113952169, Q := 1900666360320, lo := 1391366, hi := 2782730, k := 4985424918565, N0 := 48115695565696253223449778085825923035, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (10477, 1), (36793, 1), (32149297071578055909829, 1)], hprime := hprime_7109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051953984601, Q := 1900518197760, lo := 1392102, hi := 2784201, k := 4982401862165, N0 := 48108194355011428986024495111063533035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (151, 1), (751, 1), (137353, 1), (4416505329648541880957, 1)], hprime := hprime_7110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051814012979, Q := 1900388555520, lo := 1392747, hi := 2785490, k := 4979756687815, N0 := 48101631275350531890826630621465353785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (102929, 1), (19379152717807921787081403571, 1)], hprime := hprime_7111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051714033249, Q := 1900295953920, lo := 1393207, hi := 2786412, k := 4977867277565, N0 := 48096943635414647744284874907934604035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (78501543624467, 1), (224839998247533979, 1)], hprime := hprime_7112, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811562721789, Q := 1677866910720, lo := 13932610, hi := 27865217, k := 439503857065, N0 := 37496462005827494177922323730877864535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (419, 1), (20899, 1), (736211389, 1), (2212760788685389, 1)], hprime := hprime_7113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051694037303, Q := 1900277433600, lo := 1393299, hi := 2786596, k := 4977489395515, N0 := 48096006134838232292836481371703820485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (311, 1), (78713, 1), (401345923398598824272491, 1)], hprime := hprime_7114, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051594057573, Q := 1900184832000, lo := 1393761, hi := 2787518, k := 4975599985265, N0 := 48091318769009961924894301722926734735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (335780171, 1), (135446318197, 1), (2307828696113, 1)], hprime := hprime_7115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051454085951, Q := 1900055189760, lo := 1394407, hi := 2788811, k := 4972954810915, N0 := 48084756840601042699814656705293944285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19037, 1), (104742189504903793806588515707, 1)], hprime := hprime_7116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051294118383, Q := 1899907027200, lo := 1395146, hi := 2790289, k := 4969931754515, N0 := 48077258042063219714065643100363797485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33940446053, 1), (58740126708082960968563, 1)], hprime := hprime_7117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051154146761, Q := 1899777384960, lo := 1395794, hi := 2791585, k := 4967286580165, N0 := 48070697073030948714084514309368831035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (19861, 1), (90844270327, 1), (4999219752016207, 1)], hprime := hprime_7118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2051094158923, Q := 1899721824000, lo := 1396072, hi := 2792140, k := 4966152934015, N0 := 48067885366213782317678104288462105985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15798394059907, 1), (126169623844057316777, 1)], hprime := hprime_7119, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050994179193, Q := 1899629222400, lo := 1396535, hi := 2793067, k := 4964263523765, N0 := 48063199370923580842733804963453340235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (359, 1), (631, 1), (839, 1), (67217, 1), (22287557488015522601, 1)], hprime := hprime_7120, heq := rfl },
  { C := 3380195, D := 1824768, P := 60953628793, Q := 56455203840, lo := 1396628, hi := 2793253, k := 147523463605, N0 := 42450513957148792368018236858078795, pe := [(5, 1), (7, 1), (23, 1), (163, 1), (199, 1), (1625722406842304820142255187, 1)], hprime := hprime_7121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050914195409, Q := 1899555141120, lo := 1396906, hi := 2793809, k := 4962751995565, N0 := 48059450739155987929938111142298526035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (688924679, 1), (895230781, 1), (8436960464477, 1)], hprime := hprime_7122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050874203517, Q := 1899518100480, lo := 1397091, hi := 2794180, k := 4961996231465, N0 := 48057576478093714229260179444671851735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (167079349729, 1), (38852006049235242463, 1)], hprime := hprime_7123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050694240003, Q := 1899351417600, lo := 1397927, hi := 2795851, k := 4958595293015, N0 := 48049142755591045310898787312195362985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (1494748850666669735365588877383, 1)], hprime := hprime_7124, heq := rfl },
  { C := 3380195, D := 1824768, P := 189621638779, Q := 175627415040, lo := 1398000, hi := 2795996, k := 458482839535, N0 := 410827599427715440054280988610203665, pe := [(5, 1), (7, 1), (19, 1), (202818851, 1), (1436869307, 1), (2119885384285993, 1)], hprime := hprime_7125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050614256219, Q := 1899277336320, lo := 1398299, hi := 2796594, k := 4957083764815, N0 := 48045394672038679955302245620547876785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12301, 1), (161966083451538094442971443959, 1)], hprime := hprime_7126, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050554268381, Q := 1899221775360, lo := 1398578, hi := 2797152, k := 4955950118665, N0 := 48042583705312070761114690974476044535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (369079, 1), (2777609, 1), (36666780075185234423, 1)], hprime := hprime_7127, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811462742059, Q := 1677774309120, lo := 13991992, hi := 27983982, k := 437614446815, N0 := 37492323266388201677031637686559274785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (7416061724833, 1), (682878399249108889, 1)], hprime := hprime_7128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050394300813, Q := 1899073612800, lo := 1399322, hi := 2798641, k := 4952927062265, N0 := 48035088196065613118560590146589865735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (22531, 1), (348833473, 1), (173707037992644517, 1)], hprime := hprime_7129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050274325137, Q := 1898962490880, lo := 1399881, hi := 2799759, k := 4950659769965, N0 := 48029466947881429176684421016330361235, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (6368581, 1), (141551362523, 1), (4176457799207, 1)], hprime := hprime_7130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050214337299, Q := 1898906929920, lo := 1400161, hi := 2800318, k := 4949526123815, N0 := 48026656447137763406116145680339757785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (911, 1), (10177, 1), (12853, 1), (7943473, 1), (72551100719197, 1)], hprime := hprime_7131, heq := rfl },
  { C := 3380195, D := 1824768, P := 2050014377839, Q := 1898721726720, lo := 1401094, hi := 2802185, k := 4945747303315, N0 := 48017288705225374024520976034004018285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (3331, 1), (433482399665537528731157191, 1)], hprime := hprime_7132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049914398109, Q := 1898629125120, lo := 1401561, hi := 2803119, k := 4943857893065, N0 := 48012605176903696556972861291778228535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (73912291, 1), (489910843, 1), (54983741572816093, 1)], hprime := hprime_7133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049894402163, Q := 1898610604800, lo := 1401654, hi := 2803306, k := 4943480011015, N0 := 48011668498650122441323195949808436985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41931247, 1), (147928241, 1), (4790665616067871, 1)], hprime := hprime_7134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049774426487, Q := 1898499482880, lo := 1402215, hi := 2804428, k := 4941212718715, N0 := 48006048621004007392444907143317252485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4112927853101, 1), (484013642575823587939, 1)], hprime := hprime_7135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049414499459, Q := 1898166117120, lo := 1403902, hi := 2807801, k := 4934410841815, N0 := 47989190961640481451726988390070079785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (2372982155671, 1), (3694331240173327927, 1)], hprime := hprime_7136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049374507567, Q := 1898129076480, lo := 1404089, hi := 2808176, k := 4933655077715, N0 := 47987318071116276644046937016211725485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2111, 1), (18919, 1), (22621, 1), (3277541963, 1), (23173666013, 1)], hprime := hprime_7137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049314519729, Q := 1898073515520, lo := 1404371, hi := 2808739, k := 4932521431565, N0 := 47984508803856872877176753971612610035, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (5911056901, 1), (2531028330036180400873, 1)], hprime := hprime_7138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2049054572431, Q := 1897832751360, lo := 1405593, hi := 2811182, k := 4927608964915, N0 := 47972336262639184319884491136162478285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2393, 1), (20639, 1), (1388910481632686982273373, 1)], hprime := hprime_7139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048894604863, Q := 1897684588800, lo := 1406346, hi := 2812689, k := 4924585908515, N0 := 47964846235545002249321911603349579485, pe := [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (131, 1), (13472263814028988191312088147, 1)], hprime := hprime_7140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048814621079, Q := 1897610507520, lo := 1406723, hi := 2813442, k := 4923074380315, N0 := 47961101441284002236920282688746061285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1622492147, 1), (2987258753, 1), (31564803051473, 1)], hprime := hprime_7141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048754633241, Q := 1897554946560, lo := 1407005, hi := 2814008, k := 4921940734165, N0 := 47958292941525917050128912625457205035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (1069, 1), (357698359, 1), (2076135713, 1), (2731849199, 1)], hprime := hprime_7142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048714641349, Q := 1897517905920, lo := 1407194, hi := 2814385, k := 4921184970065, N0 := 47956420654038462555367928594056911535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (381629, 1), (5210964630529613205625556921, 1)], hprime := hprime_7143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048454694051, Q := 1897277141760, lo := 1408421, hi := 2816840, k := 4916272503415, N0 := 47944251676219753119870154600404411785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1662684781, 1), (59108031397, 1), (20229859255187, 1)], hprime := hprime_7144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048294726483, Q := 1897128979200, lo := 1409178, hi := 2818353, k := 4913249447015, N0 := 47936763841986481278104183585620824985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (820901, 1), (186271884651566170279570403, 1)], hprime := hprime_7145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048174750807, Q := 1897017857280, lo := 1409746, hi := 2819489, k := 4910982154715, N0 := 47931148350062186686819111815188264485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (887, 1), (731821, 1), (24780211, 1), (6503445114446573, 1)], hprime := hprime_7146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2048154754861, Q := 1896999336960, lo := 1409841, hi := 2819678, k := 4910604272665, N0 := 47930212466720692529108217061004098535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10516524383, 1), (188994799838697683113123, 1)], hprime := hprime_7147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047794827833, Q := 1896665971200, lo := 1411548, hi := 2823093, k := 4903802395765, N0 := 47913368128987196228329695054784996235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (9349, 1), (17807, 1), (307301644469, 1), (2044066549493, 1)], hprime := hprime_7148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047614864319, Q := 1896499288320, lo := 1412404, hi := 2824804, k := 4900401457315, N0 := 47904947070256283881268717113927784285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (659, 1), (10882480928671054638195839713, 1)], hprime := hprime_7149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047554876481, Q := 1896443727360, lo := 1412689, hi := 2825375, k := 4899267811165, N0 := 47902140215143881366074803439160912035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (94169, 1), (44671153, 1), (362957048046236837, 1)], hprime := hprime_7150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047514884589, Q := 1896406686720, lo := 1412879, hi := 2825756, k := 4898512047065, N0 := 47900269024086881985712123666775274535, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (61, 1), (83, 1), (1249, 1), (13359509, 1), (236165791, 1), (332967347, 1)], hprime := hprime_7151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047494888643, Q := 1896388166400, lo := 1412975, hi := 2825946, k := 4898134165015, N0 := 47899333442263762984460762583820138985, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (76511, 1), (119635093006878308135999797, 1)], hprime := hprime_7152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047394908913, Q := 1896295564800, lo := 1413451, hi := 2826899, k := 4896244754765, N0 := 47894655670201974867503745201421293235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (483061, 1), (7669663, 1), (849556314072882133, 1)], hprime := hprime_7153, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811202794761, Q := 1677533544960, lo := 14148813, hi := 28297622, k := 432701980165, N0 := 37481563612865734911254200623870231035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (28541, 1), (116612301712639540936167647, 1)], hprime := hprime_7154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047094969723, Q := 1896017760000, lo := 1414882, hi := 2829761, k := 4890576524015, N0 := 47880623724554679409630573377993075985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (41441663, 1), (1479763771, 1), (32377474340100143, 1)], hprime := hprime_7155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2047074973777, Q := 1895999239680, lo := 1414977, hi := 2829952, k := 4890198641965, N0 := 47879688334606890053398915540365505235, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (20069779, 1), (21707410771, 1), (38297151458959, 1)], hprime := hprime_7156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2046915006209, Q := 1895851077120, lo := 1415742, hi := 2831481, k := 4887175585565, N0 := 47872205543953711737865144117049336035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (21305460032723, 1), (1527479601522304103, 1)], hprime := hprime_7157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2046775034587, Q := 1895721434880, lo := 1416412, hi := 2832820, k := 4884530411215, N0 := 47865658581820504824322352234966599985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (503, 1), (5273, 1), (5022555537096649701072769, 1)], hprime := hprime_7158, heq := rfl },
  { C := 3380195, D := 1824768, P := 189584608727, Q := 175593116160, lo := 1416889, hi := 2833775, k := 452282139995, N0 := 410667155151992614677520699957066405, pe := [(5, 1), (7, 2), (92861, 1), (179393, 1), (32997416399, 1), (3049334723947, 1)], hprime := hprime_7159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2046655058911, Q := 1895610312960, lo := 1416986, hi := 2833970, k := 4882263118915, N0 := 47860047256331939667750836648789732285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (192811, 1), (77393129584468099278094793, 1)], hprime := hprime_7160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2046375115667, Q := 1895351028480, lo := 1418329, hi := 2836656, k := 4876972770215, N0 := 47846955442694151935881988583227472985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1123, 1), (19624453678619, 1), (12861501432893621, 1)], hprime := hprime_7161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2046255139991, Q := 1895239906560, lo := 1418906, hi := 2837809, k := 4874705477915, N0 := 47841345213636041893708777256065261285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (661, 1), (90316847, 1), (1071973860347703664667, 1)], hprime := hprime_7162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045995192693, Q := 1894999142400, lo := 1420157, hi := 2840311, k := 4869793011265, N0 := 47829190845753146857568407513783052735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1983379259620698604916790691013189, 1)], hprime := hprime_7163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045815229179, Q := 1894832459520, lo := 1421024, hi := 2842046, k := 4866392072815, N0 := 47820777187927806532695983321274768785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (457985053, 1), (618557417775470239805729, 1)], hprime := hprime_7164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045715249449, Q := 1894739857920, lo := 1421507, hi := 2843011, k := 4864502662565, N0 := 47816103253372611316133030845427219035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2551, 1), (45722243728754341837064581727, 1)], hprime := hprime_7165, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045595273773, Q := 1894628736000, lo := 1422086, hi := 2844170, k := 4862235370265, N0 := 47810494833424752212717021545639189735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (44501, 1), (151788967777, 1), (588200580569843, 1)], hprime := hprime_7166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045575277827, Q := 1894610215680, lo := 1422183, hi := 2844363, k := 4861857488215, N0 := 47809560128745997302984303869895778985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (487, 1), (1722079979, 1), (81516815427438973067, 1)], hprime := hprime_7167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045455302151, Q := 1894499093760, lo := 1422763, hi := 2845523, k := 4859590195915, N0 := 47803952092548797489607701060762879285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (1919005479052306339063353901823, 1)], hprime := hprime_7168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045415310259, Q := 1894462053120, lo := 1422956, hi := 2845910, k := 4858834431815, N0 := 47802082820245094559442053741652889785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4913131, 1), (72194762131, 1), (5588503405756819, 1)], hprime := hprime_7169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045215350799, Q := 1894276849920, lo := 1423925, hi := 2847847, k := 4855055611315, N0 := 47792737006941807465812969275610270285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (31147, 1), (140461191407, 1), (293967572992631, 1)], hprime := hprime_7170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2045155362961, Q := 1894221288960, lo := 1424216, hi := 2848428, k := 4853921965165, N0 := 47789933441120770293813968377887366035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2073971, 1), (955534737419328179755965979, 1)], hprime := hprime_7171, heq := rfl },
  { C := 3380195, D := 1824768, P := 1811042827193, Q := 1677385382400, lo := 14247100, hi := 28494197, k := 429678923765, N0 := 37474943055122458558546898489679540235, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 2), (439, 1), (79417704443070629525165387, 1)], hprime := hprime_7172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044795435933, Q := 1893887923200, lo := 1425963, hi := 2851923, k := 4847120088265, N0 := 47773113773072514066997292199498023735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5791, 1), (181157, 1), (31469323, 1), (60006762678905989, 1)], hprime := hprime_7173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044755444041, Q := 1893850882560, lo := 1426158, hi := 2852312, k := 4846364324165, N0 := 47771245103805561449750712222846095035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (89, 1), (6602045026097, 1), (7714883442205229, 1)], hprime := hprime_7174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044695456203, Q := 1893795321600, lo := 1426449, hi := 2852896, k := 4845230678015, N0 := 47768442168432035968530736274056617985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (661, 1), (25182879715420085796356921321, 1)], hprime := hprime_7175, heq := rfl },
  { C := 3380195, D := 1824768, P := 189566093701, Q := 175575966720, lo := 1426529, hi := 2853056, k := 449181790225, N0 := 410586944765134038064337212960264175, pe := [(5, 2), (7, 1), (2346211112943623074653355502630081, 1)], hprime := hprime_7176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044675460257, Q := 1893776801280, lo := 1426547, hi := 2853091, k := 4844852795965, N0 := 47767507874914701726697382695443703235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (43, 1), (53, 1), (193, 1), (564667, 1), (311627443, 1), (33083206252891, 1)], hprime := hprime_7177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044455504851, Q := 1893573077760, lo := 1427618, hi := 2855233, k := 4840696093415, N0 := 47757231249260775379449560673159701785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (301841, 1), (12240248902183, 1), (536022961617653, 1)], hprime := hprime_7178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044395517013, Q := 1893517516800, lo := 1427911, hi := 2855818, k := 4839562447265, N0 := 47754428725048670566128948821500720735, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (821, 1), (55871, 1), (107125223237870143564693, 1)], hprime := hprime_7179, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044195557553, Q := 1893332313600, lo := 1428887, hi := 2857770, k := 4835783626765, N0 := 47745087571574817708692657456270389235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (83, 1), (148386516427, 1), (3033143982934521293, 1)], hprime := hprime_7180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2044015594039, Q := 1893165630720, lo := 1429766, hi := 2859530, k := 4832382688315, N0 := 47736681314655049406008787012111033285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (857, 1), (1567, 1), (86709407226338867423212433, 1)], hprime := hprime_7181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043975602147, Q := 1893128590080, lo := 1429962, hi := 2859921, k := 4831626924215, N0 := 47734813358067892613121104803818630985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (43555527301518767, 1), (45446944160897117, 1)], hprime := hprime_7182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043955606201, Q := 1893110069760, lo := 1430060, hi := 2860117, k := 4831249042165, N0 := 47733879393479694905607242502910113035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1979426887558768190155805204350409, 1)], hprime := hprime_7183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043895618363, Q := 1893054508800, lo := 1430354, hi := 2860704, k := 4830115396015, N0 := 47731077554536624538785570813135291985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1979310700996749929039418238156139, 1)], hprime := hprime_7184, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043855626471, Q := 1893017468160, lo := 1430549, hi := 2861096, k := 4829359631915, N0 := 47729209707592513257337719030744355285, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (61, 1), (113053821053474912294701725437, 1)], hprime := hprime_7185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043555687281, Q := 1892739663360, lo := 1432020, hi := 2864038, k := 4823691401165, N0 := 47715202020469037205527028938015402035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (45787669, 1), (290024507257629129428489, 1)], hprime := hprime_7186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043355727821, Q := 1892554460160, lo := 1433003, hi := 2866003, k := 4819912580665, N0 := 47705864704501777248484802479336366535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (331, 1), (347, 1), (7529, 1), (1735651, 1), (101387399761360331, 1)], hprime := hprime_7187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043295739983, Q := 1892498899200, lo := 1433298, hi := 2866593, k := 4818778934515, N0 := 47703063687881548217461858983822537485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (1783, 1), (10993, 1), (134744056274701882803469, 1)], hprime := hprime_7188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043255748091, Q := 1892461858560, lo := 1433495, hi := 2866986, k := 4818023170415, N0 := 47701196389152664493213159330938928785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (61, 1), (383, 1), (4597, 1), (20487039319550707787431, 1)], hprime := hprime_7189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043195760253, Q := 1892406297600, lo := 1433790, hi := 2867577, k := 4816889524265, N0 := 47698395509586242351490003867801931735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (167, 1), (3011, 1), (567661, 1), (701741, 1), (147383398081691, 1)], hprime := hprime_7190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043175764307, Q := 1892387777280, lo := 1433888, hi := 2867774, k := 4816511642215, N0 := 47697461901337942556155590451073176985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1847, 1), (62823641, 1), (47481404487717455323, 1)], hprime := hprime_7191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2043115776469, Q := 1892332216320, lo := 1434184, hi := 2868365, k := 4815377996065, N0 := 47694661131414565925872265413837645535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25853376029984507, 1), (76500669920523487, 1)], hprime := hprime_7192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2042895821063, Q := 1892128492800, lo := 1435268, hi := 2870534, k := 4811221293515, N0 := 47684392345238393646572318843508434485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (569, 1), (2790633911683, 1), (8247017293860707, 1)], hprime := hprime_7193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2042875825117, Q := 1892109972480, lo := 1435367, hi := 2870731, k := 4810843411465, N0 := 47683458874043900740537693459156511735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (103154581, 1), (2738381330239143736843967, 1)], hprime := hprime_7194, heq := rfl },
  { C := 3380195, D := 1824768, P := 2042775845387, Q := 1892017370880, lo := 1435861, hi := 2871718, k := 4808954001215, N0 := 47678791655125243099664354569773729985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (66823094593, 1), (29587712498801102636923, 1)], hprime := hprime_7195, heq := rfl },
  { C := 3380195, D := 1824768, P := 1810862863679, Q := 1677218699520, lo := 14359339, hi := 28718676, k := 426277985315, N0 := 37467495626635687797180102553836856285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (94771, 1), (3996253399, 1), (4102408630400518771, 1)], hprime := hprime_7196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2042695861603, Q := 1891943289600, lo := 1436256, hi := 2872509, k := 4807442473015, N0 := 47675058044454885254125429097119702985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8171, 1), (3686615135549, 1), (65629780529218541, 1)], hprime := hprime_7197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2042595881873, Q := 1891850688000, lo := 1436750, hi := 2873498, k := 4805553062765, N0 := 47670391236697648281151454304867417235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (1768180283, 1), (1465245406646068725641, 1)], hprime := hprime_7198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2042575885927, Q := 1891832167680, lo := 1436849, hi := 2873695, k := 4805175180715, N0 := 47669457902556962264416616952892326485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (7853, 1), (625874341, 1), (695998733, 1), (44450679167, 1)], hprime := hprime_7199, heq := rfl }]
