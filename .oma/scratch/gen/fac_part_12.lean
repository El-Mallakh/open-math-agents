-- fac_part_12.lean (t387): gap-table entries 4800..5199 (400 entries).
-- hprime_4800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_4800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (390673, 1), (174763097, 1), (3408152480129834765857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP390673
  · exact FacP10.primeP174763097
  · exact FacP24.primeP3408152480129834765857

private theorem hprime_4801 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (173, 1), (15173, 1), (58919572742114619664380839131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP1.primeP15173
  · exact FacP28.primeP58919572742114619664380839131

private theorem hprime_4802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7980103950741898756348447829690382263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7980103950741898756348447829690382263

private theorem hprime_4803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (64246698945572707, 1), (9235005267600448447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP64246698945572707
  · exact FacP22.primeP9235005267600448447

private theorem hprime_4804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (3389, 1), (29473, 1), (421834397, 1), (72011422401017357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP3389
  · exact FacP2.primeP29473
  · exact FacP11.primeP421834397
  · exact FacP20.primeP72011422401017357

private theorem hprime_4805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (22721, 1), (22494679943, 1), (1512382797543071593289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP22721
  · exact FacP13.primeP22494679943
  · exact FacP23.primeP1512382797543071593289

private theorem hprime_4806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (64443937, 1), (11993811714074214821767287907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP64443937
  · exact FacP27.primeP11993811714074214821767287907

private theorem hprime_4807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1205447, 1), (1555728197659, 1), (16243757293949447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1205447
  · exact FacP15.primeP1555728197659
  · exact FacP20.primeP16243757293949447

private theorem hprime_4808 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (723601900739729675329216849826387543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP723601900739729675329216849826387543

private theorem hprime_4809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1301, 1), (3701, 1), (1656917503173057598720771054093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1301
  · exact FacP0.primeP3701
  · exact FacP28.primeP1656917503173057598720771054093

private theorem hprime_4810 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (51970179211381, 1), (2283214944345326623591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP51970179211381
  · exact FacP23.primeP2283214944345326623591

private theorem hprime_4811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3812729, 1), (202695428943184082207941136227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3812729
  · exact FacP28.primeP202695428943184082207941136227

private theorem hprime_4812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (577, 1), (2591, 1), (5861, 1), (51517, 1), (247298327, 1), (1096459408381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP577
  · exact FacP0.primeP2591
  · exact FacP0.primeP5861
  · exact FacP2.primeP51517
  · exact FacP10.primeP247298327
  · exact FacP15.primeP1096459408381

private theorem hprime_4813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1409, 1), (19577756685087827, 1), (28010242404135533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1409
  · exact FacP20.primeP19577756685087827
  · exact FacP20.primeP28010242404135533

private theorem hprime_4814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (89622741690495259026273855150499813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP30.primeP89622741690495259026273855150499813

private theorem hprime_4815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (7013, 1), (332081, 1), (14422509128122826643497771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7013
  · exact FacP4.primeP332081
  · exact FacP26.primeP14422509128122826643497771

private theorem hprime_4816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2080578219070209007721166160172892371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2080578219070209007721166160172892371

private theorem hprime_4817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (60041, 1), (12865422372238697666566656404207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP60041
  · exact FacP29.primeP12865422372238697666566656404207

private theorem hprime_4818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15775455127, 1), (2988293147732862597421537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP15775455127
  · exact FacP25.primeP2988293147732862597421537

private theorem hprime_4819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (780088115580889, 1), (601318190977911482099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP18.primeP780088115580889
  · exact FacP23.primeP601318190977911482099

private theorem hprime_4820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (11454067, 1), (191457254090655801249340379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP11454067
  · exact FacP26.primeP191457254090655801249340379

private theorem hprime_4821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (257, 1), (3408812909891347520833693811120311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP257
  · exact FacP30.primeP3408812909891347520833693811120311

private theorem hprime_4822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (53, 1), (355356030164521670069333369678039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP355356030164521670069333369678039

private theorem hprime_4823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (2728395140453176189087665344567533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP30.primeP2728395140453176189087665344567533

private theorem hprime_4824 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (19, 1), (23, 1), (293, 1), (1096038152537971, 1), (1488720014050417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP18.primeP1096038152537971
  · exact FacP19.primeP1488720014050417

private theorem hprime_4825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (208741405697536901833388407339451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP29.primeP208741405697536901833388407339451

private theorem hprime_4826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (59388968072141390204823610657629529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP59388968072141390204823610657629529

private theorem hprime_4827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5657, 1), (367713535721422599413010891914183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5657
  · exact FacP29.primeP367713535721422599413010891914183

private theorem hprime_4828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (769, 1), (773, 1), (1179535411, 1), (5157272304995838855103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP769
  · exact FacP0.primeP773
  · exact FacP11.primeP1179535411
  · exact FacP24.primeP5157272304995838855103

private theorem hprime_4829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (346587771459567757431680729965680163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP346587771459567757431680729965680163

private theorem hprime_4830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (771898117515523983871535203261928593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP771898117515523983871535203261928593

private theorem hprime_4831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (80629999, 1), (9572026431542508943954671863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP80629999
  · exact FacP27.primeP9572026431542508943954671863

private theorem hprime_4832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (424519, 1), (45064049747, 1), (63074702615955272729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP424519
  · exact FacP14.primeP45064049747
  · exact FacP22.primeP63074702615955272729

private theorem hprime_4833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (130647136519059155494230888107144239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP30.primeP130647136519059155494230888107144239

private theorem hprime_4834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (5303, 1), (244313, 1), (2203661, 1), (442930574549391283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP0.primeP5303
  · exact FacP4.primeP244313
  · exact FacP6.primeP2203661
  · exact FacP21.primeP442930574549391283

private theorem hprime_4835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7071948487, 1), (109093274864192193578021209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP7071948487
  · exact FacP26.primeP109093274864192193578021209

private theorem hprime_4836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (2465549069, 1), (8621091747713844938815483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP12.primeP2465549069
  · exact FacP26.primeP8621091747713844938815483

private theorem hprime_4837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17729, 1), (157669, 1), (14255421149, 1), (199953974866558907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP17729
  · exact FacP3.primeP157669
  · exact FacP13.primeP14255421149
  · exact FacP20.primeP199953974866558907

private theorem hprime_4838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (106853, 1), (1580873242349, 1), (574748077955568547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP106853
  · exact FacP15.primeP1580873242349
  · exact FacP21.primeP574748077955568547

private theorem hprime_4839 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (97, 1), (1471, 1), (552793, 1), (85033144422961676690873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP1471
  · exact FacP5.primeP552793
  · exact FacP24.primeP85033144422961676690873

private theorem hprime_4840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (76032953393, 1), (27347485697403946395523927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP76032953393
  · exact FacP26.primeP27347485697403946395523927

private theorem hprime_4841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (101, 1), (1839809, 1), (543959957, 1), (85713292728292847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP101
  · exact FacP6.primeP1839809
  · exact FacP11.primeP543959957
  · exact FacP20.primeP85713292728292847

private theorem hprime_4842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (22335013506976493899269425612149051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP22335013506976493899269425612149051

private theorem hprime_4843 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (2356691, 1), (13444837862942034982489716883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP6.primeP2356691
  · exact FacP27.primeP13444837862942034982489716883

private theorem hprime_4844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (113, 1), (409, 1), (4203168931182469773191393486443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP113
  · exact FacP0.primeP409
  · exact FacP29.primeP4203168931182469773191393486443

private theorem hprime_4845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (1322245375813, 1), (4450378340302855748849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP15.primeP1322245375813
  · exact FacP24.primeP4450378340302855748849

private theorem hprime_4846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29399, 1), (163290583483441, 1), (1387568681272973711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP29399
  · exact FacP18.primeP163290583483441
  · exact FacP21.primeP1387568681272973711

private theorem hprime_4847 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (4057, 1), (3707063, 1), (103700324137, 1), (1864982304683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP4057
  · exact FacP7.primeP3707063
  · exact FacP14.primeP103700324137
  · exact FacP16.primeP1864982304683

private theorem hprime_4848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (41893, 1), (505075854049231, 1), (19808151627703597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP2.primeP41893
  · exact FacP18.primeP505075854049231
  · exact FacP20.primeP19808151627703597

private theorem hprime_4849 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (1631143, 1), (1166665543, 1), (20751608023116143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP6.primeP1631143
  · exact FacP11.primeP1166665543
  · exact FacP20.primeP20751608023116143

private theorem hprime_4850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (313, 1), (1871, 1), (2341, 1), (167191, 1), (14924238877, 1), (17330385313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP0.primeP1871
  · exact FacP0.primeP2341
  · exact FacP4.primeP167191
  · exact FacP13.primeP14924238877
  · exact FacP13.primeP17330385313

private theorem hprime_4851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2470771679, 1), (3044331949, 1), (1058478116963535223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP2470771679
  · exact FacP12.primeP3044331949
  · exact FacP21.primeP1058478116963535223

private theorem hprime_4852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (73, 1), (4686142271073869, 1), (82571341368638623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP73
  · exact FacP19.primeP4686142271073869
  · exact FacP20.primeP82571341368638623

private theorem hprime_4853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (76872858535307746461647252408339417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP76872858535307746461647252408339417

private theorem hprime_4854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (35677, 1), (300953, 1), (188483924557, 1), (247697734253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP35677
  · exact FacP4.primeP300953
  · exact FacP14.primeP188483924557
  · exact FacP14.primeP247697734253

private theorem hprime_4855 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (359, 1), (251057, 1), (1709526413586394390640264657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP4.primeP251057
  · exact FacP27.primeP1709526413586394390640264657

private theorem hprime_4856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (4129, 1), (6287, 1), (93241, 1), (23913283, 1), (1194367621301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP4129
  · exact FacP0.primeP6287
  · exact FacP3.primeP93241
  · exact FacP8.primeP23913283
  · exact FacP15.primeP1194367621301

private theorem hprime_4857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (571, 1), (653, 1), (2585662950917853987032108969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP571
  · exact FacP0.primeP653
  · exact FacP27.primeP2585662950917853987032108969

private theorem hprime_4858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (587033, 1), (1876669913, 1), (16260513050187533297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP5.primeP587033
  · exact FacP12.primeP1876669913
  · exact FacP22.primeP16260513050187533297

private theorem hprime_4859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (243004187917, 1), (9019723095882425499383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP14.primeP243004187917
  · exact FacP24.primeP9019723095882425499383

private theorem hprime_4860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (593110233366090069857218547432591983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP593110233366090069857218547432591983

private theorem hprime_4861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17159, 1), (119927435143, 1), (3867189343203889362571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP17159
  · exact FacP14.primeP119927435143
  · exact FacP24.primeP3867189343203889362571

private theorem hprime_4862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (11182148802829, 1), (66731773924145552003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP16.primeP11182148802829
  · exact FacP22.primeP66731773924145552003

private theorem hprime_4863 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (127759284061, 1), (25637776269467578563563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP14.primeP127759284061
  · exact FacP24.primeP25637776269467578563563

private theorem hprime_4864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5519, 1), (6679, 1), (17491, 1), (1070987, 1), (5229985868696010091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5519
  · exact FacP0.primeP6679
  · exact FacP1.primeP17491
  · exact FacP6.primeP1070987
  · exact FacP22.primeP5229985868696010091

private theorem hprime_4865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (39939102880436994052679808838334881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP39939102880436994052679808838334881

private theorem hprime_4866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (16931, 1), (1310524823, 1), (2668239632557181048987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP16931
  · exact FacP11.primeP1310524823
  · exact FacP23.primeP2668239632557181048987

private theorem hprime_4867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19207, 1), (205820063, 1), (1538843263, 1), (25566123872897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP19207
  · exact FacP10.primeP205820063
  · exact FacP11.primeP1538843263
  · exact FacP17.primeP25566123872897

private theorem hprime_4868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (359, 1), (5443, 1), (22271, 1), (40327967, 1), (178383721401059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP359
  · exact FacP0.primeP5443
  · exact FacP1.primeP22271
  · exact FacP9.primeP40327967
  · exact FacP18.primeP178383721401059

private theorem hprime_4869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1283, 1), (16198477, 1), (15556156433, 1), (2380227649590211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1283
  · exact FacP8.primeP16198477
  · exact FacP13.primeP15556156433
  · exact FacP19.primeP2380227649590211

private theorem hprime_4870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2861, 1), (3310609, 1), (259098978461, 1), (3241260317553689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2861
  · exact FacP7.primeP3310609
  · exact FacP15.primeP259098978461
  · exact FacP19.primeP3241260317553689

private theorem hprime_4871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (311, 1), (823, 1), (3005883309648737144533435737473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP0.primeP823
  · exact FacP29.primeP3005883309648737144533435737473

private theorem hprime_4872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (10853, 1), (341421589, 1), (126261538152959285181877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP10853
  · exact FacP10.primeP341421589
  · exact FacP25.primeP126261538152959285181877

private theorem hprime_4873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (167, 1), (97883, 1), (91081362409, 1), (186541177247586313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP167
  · exact FacP3.primeP97883
  · exact FacP14.primeP91081362409
  · exact FacP20.primeP186541177247586313

private theorem hprime_4874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2749, 1), (142097, 1), (5318711639589177529851604787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2749
  · exact FacP3.primeP142097
  · exact FacP27.primeP5318711639589177529851604787

private theorem hprime_4875 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (97, 1), (59359, 1), (5343732586650977020004554651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP2.primeP59359
  · exact FacP27.primeP5343732586650977020004554651

private theorem hprime_4876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (5717, 1), (21775685988044920688612404757003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP5717
  · exact FacP29.primeP21775685988044920688612404757003

private theorem hprime_4877 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (36821, 1), (250301, 1), (215511843011, 1), (14991423767599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP2.primeP36821
  · exact FacP4.primeP250301
  · exact FacP14.primeP215511843011
  · exact FacP17.primeP14991423767599

private theorem hprime_4878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (443, 1), (169137173, 1), (97346182741, 1), (284813268617879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP443
  · exact FacP10.primeP169137173
  · exact FacP14.primeP97346182741
  · exact FacP18.primeP284813268617879

private theorem hprime_4879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (23, 1), (1531, 1), (39043, 1), (510002394509, 1), (8779764109939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1531
  · exact FacP2.primeP39043
  · exact FacP15.primeP510002394509
  · exact FacP16.primeP8779764109939

private theorem hprime_4880 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (41, 1), (37561, 1), (29513128943, 1), (116678251544862671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP2.primeP37561
  · exact FacP13.primeP29513128943
  · exact FacP20.primeP116678251544862671

private theorem hprime_4881 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (22027, 1), (200671, 1), (1180937, 1), (16568011, 1), (1192521820507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP22027
  · exact FacP4.primeP200671
  · exact FacP6.primeP1180937
  · exact FacP8.primeP16568011
  · exact FacP15.primeP1192521820507

private theorem hprime_4882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (621851641, 1), (1236410612976359759392382063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP621851641
  · exact FacP27.primeP1236410612976359759392382063

private theorem hprime_4883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (199, 1), (1031, 1), (673426093, 1), (427927769284285236817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP0.primeP1031
  · exact FacP11.primeP673426093
  · exact FacP23.primeP427927769284285236817

private theorem hprime_4884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (51483250176006058618604199099413113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP51483250176006058618604199099413113

private theorem hprime_4885 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (79, 1), (101, 1), (167, 1), (12073, 1), (38847406319, 1), (49191340442149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP101
  · exact FacP0.primeP167
  · exact FacP1.primeP12073
  · exact FacP13.primeP38847406319
  · exact FacP17.primeP49191340442149

private theorem hprime_4886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (249949451, 1), (3792534209, 1), (8383872050326885477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP249949451
  · exact FacP12.primeP3792534209
  · exact FacP22.primeP8383872050326885477

private theorem hprime_4887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (125445025361, 1), (6124679313612562138751569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP125445025361
  · exact FacP26.primeP6124679313612562138751569

private theorem hprime_4888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9721, 1), (69289032343, 1), (74785687453323567311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP9721
  · exact FacP14.primeP69289032343
  · exact FacP22.primeP74785687453323567311

private theorem hprime_4889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (72900907340182792136101020070471549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP30.primeP72900907340182792136101020070471549

private theorem hprime_4890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2190697049448339598517812612949429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP2190697049448339598517812612949429

private theorem hprime_4891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (257, 1), (1373563, 1), (64416796823942477448268237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP6.primeP1373563
  · exact FacP26.primeP64416796823942477448268237

private theorem hprime_4892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (1116461195546089, 1), (65947546872853485701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP1116461195546089
  · exact FacP22.primeP65947546872853485701

private theorem hprime_4893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (767704657265755658239003425555641167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP767704657265755658239003425555641167

private theorem hprime_4894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7869023, 1), (97536924471147156408149899843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7869023
  · exact FacP28.primeP97536924471147156408149899843

private theorem hprime_4895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (37634573499645223345801726486991309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP30.primeP37634573499645223345801726486991309

private theorem hprime_4896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (29, 1), (89, 1), (10607, 1), (24133, 1), (10865711, 1), (58213162898025769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP89
  · exact FacP1.primeP10607
  · exact FacP1.primeP24133
  · exact FacP8.primeP10865711
  · exact FacP20.primeP58213162898025769

private theorem hprime_4897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (36263, 1), (2425628237119249932888727181497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP2.primeP36263
  · exact FacP28.primeP2425628237119249932888727181497

private theorem hprime_4898 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (71, 1), (1068517060619576468497813788659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP28.primeP1068517060619576468497813788659

private theorem hprime_4899 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (29, 1), (8805781, 1), (123952883125219535379151741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP8.primeP8805781
  · exact FacP26.primeP123952883125219535379151741

private theorem hprime_4900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (1531, 1), (3253, 1), (6298790677453, 1), (39827274389047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1531
  · exact FacP0.primeP3253
  · exact FacP16.primeP6298790677453
  · exact FacP17.primeP39827274389047

private theorem hprime_4901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8870535239, 1), (86480162574140624702665261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP8870535239
  · exact FacP26.primeP86480162574140624702665261

private theorem hprime_4902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2357, 1), (371155397759438190742969845604237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2357
  · exact FacP29.primeP371155397759438190742969845604237

private theorem hprime_4903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (2351, 1), (225051383, 1), (61456068025538219647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP2351
  · exact FacP10.primeP225051383
  · exact FacP22.primeP61456068025538219647

private theorem hprime_4904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1875674280209489, 1), (408916250969620964981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP1875674280209489
  · exact FacP23.primeP408916250969620964981

private theorem hprime_4905 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (7487, 1), (20487975666670359901482513405221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7487
  · exact FacP29.primeP20487975666670359901482513405221

private theorem hprime_4906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (214519570829918272577826354495475289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP30.primeP214519570829918272577826354495475289

private theorem hprime_4907 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (181, 1), (62673311993, 1), (2542732407623052938581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP14.primeP62673311993
  · exact FacP23.primeP2542732407623052938581

private theorem hprime_4908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (26396563777, 1), (28849506667, 1), (2725452659421929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP26396563777
  · exact FacP13.primeP28849506667
  · exact FacP19.primeP2725452659421929

private theorem hprime_4909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (227, 1), (11504900983, 1), (22588894568114422275659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP13.primeP11504900983
  · exact FacP24.primeP22588894568114422275659

private theorem hprime_4910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (149, 1), (1187047, 1), (916846862219171149031387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP6.primeP1187047
  · exact FacP25.primeP916846862219171149031387

private theorem hprime_4911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (71, 1), (17351, 1), (14477075912765310929468205911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP71
  · exact FacP1.primeP17351
  · exact FacP27.primeP14477075912765310929468205911

private theorem hprime_4912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (521, 1), (4293193074595362272275209885137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP521
  · exact FacP29.primeP4293193074595362272275209885137

private theorem hprime_4913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (811, 1), (1069, 1), (5220306862571129301737126767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP811
  · exact FacP0.primeP1069
  · exact FacP27.primeP5220306862571129301737126767

private theorem hprime_4914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (255973713075942560912195418606596533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP30.primeP255973713075942560912195418606596533

private theorem hprime_4915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (151, 1), (1540709, 1), (14473159, 1), (6357919058854326281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP151
  · exact FacP6.primeP1540709
  · exact FacP8.primeP14473159
  · exact FacP22.primeP6357919058854326281

private theorem hprime_4916 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (23, 1), (51968110485287, 1), (45387155955390289207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP17.primeP51968110485287
  · exact FacP22.primeP45387155955390289207

private theorem hprime_4917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1269483680767120116074708783650763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1269483680767120116074708783650763

private theorem hprime_4918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (740222759, 1), (314051761220207501045718277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP740222759
  · exact FacP27.primeP314051761220207501045718277

private theorem hprime_4919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1061, 2), (17815517258805457742234993657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1061
  · exact FacP27.primeP17815517258805457742234993657

private theorem hprime_4920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2850980532467, 1), (18040986602078715633377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP2850980532467
  · exact FacP24.primeP18040986602078715633377

private theorem hprime_4921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (32917, 1), (9938030129, 1), (2342682364080284308721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP32917
  · exact FacP13.primeP9938030129
  · exact FacP23.primeP2342682364080284308721

private theorem hprime_4922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2971, 1), (6199, 1), (209821, 1), (198290118126856683325733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2971
  · exact FacP0.primeP6199
  · exact FacP4.primeP209821
  · exact FacP25.primeP198290118126856683325733

private theorem hprime_4923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9502651, 1), (218346938348866259365986623831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP9502651
  · exact FacP28.primeP218346938348866259365986623831

private theorem hprime_4924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (63743, 1), (70977107, 1), (11367318206291268349553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP63743
  · exact FacP9.primeP70977107
  · exact FacP24.primeP11367318206291268349553

private theorem hprime_4925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (227, 1), (177625522148580723996454580674801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP29.primeP177625522148580723996454580674801

private theorem hprime_4926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (88817, 1), (18405559981, 1), (531309108411233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP3.primeP88817
  · exact FacP13.primeP18405559981
  · exact FacP18.primeP531309108411233

private theorem hprime_4927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (39983, 1), (19157325119230766256204669374621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP39983
  · exact FacP29.primeP19157325119230766256204669374621

private theorem hprime_4928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19114662934025377, 1), (414858735342391756553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP19114662934025377
  · exact FacP23.primeP414858735342391756553

private theorem hprime_4929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (4051, 1), (4644301517, 1), (10479458949356076721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP4051
  · exact FacP12.primeP4644301517
  · exact FacP22.primeP10479458949356076721

private theorem hprime_4930 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (13537, 1), (11313927513026296986812258026573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP13537
  · exact FacP29.primeP11313927513026296986812258026573

private theorem hprime_4931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (3313, 1), (48165794061096993601903541483869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP3313
  · exact FacP29.primeP48165794061096993601903541483869

private theorem hprime_4932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (181, 1), (1201, 1), (18248266747, 1), (2531732835440747287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP181
  · exact FacP0.primeP1201
  · exact FacP13.primeP18248266747
  · exact FacP21.primeP2531732835440747287

private theorem hprime_4933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (9783862376069, 1), (1102319028454036386583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP16.primeP9783862376069
  · exact FacP23.primeP1102319028454036386583

private theorem hprime_4934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (211, 1), (577, 1), (240479, 1), (4635496487, 1), (82037890868977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP211
  · exact FacP0.primeP577
  · exact FacP4.primeP240479
  · exact FacP12.primeP4635496487
  · exact FacP17.primeP82037890868977

private theorem hprime_4935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (59, 1), (617, 1), (2243, 1), (54359199717279915908338927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP59
  · exact FacP0.primeP617
  · exact FacP0.primeP2243
  · exact FacP26.primeP54359199717279915908338927

private theorem hprime_4936 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (153130332808470879194183395909885487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP153130332808470879194183395909885487

private theorem hprime_4937 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (601, 1), (70841, 1), (8683637, 1), (354849809, 1), (5492414412857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP601
  · exact FacP3.primeP70841
  · exact FacP8.primeP8683637
  · exact FacP10.primeP354849809
  · exact FacP16.primeP5492414412857

private theorem hprime_4938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (337, 1), (43651, 1), (5654921, 1), (6792432315658013513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP337
  · exact FacP2.primeP43651
  · exact FacP7.primeP5654921
  · exact FacP22.primeP6792432315658013513

private theorem hprime_4939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (241, 1), (409, 1), (1306451948859599645357183861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP241
  · exact FacP0.primeP409
  · exact FacP27.primeP1306451948859599645357183861

private theorem hprime_4940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (337, 1), (5503, 1), (614874108593, 1), (38838663006424481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP0.primeP337
  · exact FacP0.primeP5503
  · exact FacP15.primeP614874108593
  · exact FacP20.primeP38838663006424481

private theorem hprime_4941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7351, 1), (252899, 1), (15787787, 1), (26080264668913700879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7351
  · exact FacP4.primeP252899
  · exact FacP8.primeP15787787
  · exact FacP22.primeP26080264668913700879

private theorem hprime_4942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (18367, 1), (27611, 1), (16482659, 1), (1829128013, 1), (518437641971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP18367
  · exact FacP1.primeP27611
  · exact FacP8.primeP16482659
  · exact FacP12.primeP1829128013
  · exact FacP15.primeP518437641971

private theorem hprime_4943 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (31637676308217610071427277445346487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP31637676308217610071427277445346487

private theorem hprime_4944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41444308283392697, 1), (18465979948553377069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP41444308283392697
  · exact FacP22.primeP18465979948553377069

private theorem hprime_4945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (441180919, 1), (2673418719617467151611409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP441180919
  · exact FacP25.primeP2673418719617467151611409

private theorem hprime_4946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (83, 1), (197, 1), (17739899, 1), (1773965657689185516088333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP197
  · exact FacP8.primeP17739899
  · exact FacP25.primeP1773965657689185516088333

private theorem hprime_4947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (25047650274601, 1), (991541940253251555583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP25047650274601
  · exact FacP23.primeP991541940253251555583

private theorem hprime_4948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16383803, 1), (15007849697597, 1), (32225432295728381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP16383803
  · exact FacP17.primeP15007849697597
  · exact FacP20.primeP32225432295728381

private theorem hprime_4949 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (233, 1), (1637, 1), (9719, 1), (41272613970436231435824683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP1637
  · exact FacP1.primeP9719
  · exact FacP26.primeP41272613970436231435824683

private theorem hprime_4950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1553, 1), (4567665499, 1), (83563257755738808741959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1553
  · exact FacP12.primeP4567665499
  · exact FacP24.primeP83563257755738808741959

private theorem hprime_4951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12391, 1), (1511126975399, 1), (40851317549817821587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12391
  · exact FacP15.primeP1511126975399
  · exact FacP22.primeP40851317549817821587

private theorem hprime_4952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (1385569, 1), (1192766474465345529809808361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1385569
  · exact FacP27.primeP1192766474465345529809808361

private theorem hprime_4953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (29071250005621, 1), (559728193335597348599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP17.primeP29071250005621
  · exact FacP23.primeP559728193335597348599

private theorem hprime_4954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (871144776289, 1), (55788196725479838165643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP15.primeP871144776289
  · exact FacP24.primeP55788196725479838165643

private theorem hprime_4955 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (3955013, 1), (376328203, 1), (3962172517, 1), (5363939351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP7.primeP3955013
  · exact FacP10.primeP376328203
  · exact FacP12.primeP3962172517
  · exact FacP12.primeP5363939351

private theorem hprime_4956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (43, 1), (3613, 1), (574451167, 1), (208966074371023624913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP3613
  · exact FacP11.primeP574451167
  · exact FacP23.primeP208966074371023624913

private theorem hprime_4957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (307, 1), (6024541387, 1), (2445909487153321227113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP12.primeP6024541387
  · exact FacP23.primeP2445909487153321227113

private theorem hprime_4958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (79, 1), (293, 1), (383171, 1), (1460748477032580959550641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP79
  · exact FacP0.primeP293
  · exact FacP4.primeP383171
  · exact FacP25.primeP1460748477032580959550641

private theorem hprime_4959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (225637, 1), (763223, 1), (189959857, 1), (63374528049801503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP225637
  · exact FacP5.primeP763223
  · exact FacP10.primeP189959857
  · exact FacP20.primeP63374528049801503

private theorem hprime_4960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (211, 1), (160247261, 1), (4983280186211790255469981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP211
  · exact FacP10.primeP160247261
  · exact FacP26.primeP4983280186211790255469981

private theorem hprime_4961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (21228821308456841907947709739326817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP21228821308456841907947709739326817

private theorem hprime_4962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (1201, 1), (195617197, 1), (206656144397, 1), (425427066083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP1201
  · exact FacP10.primeP195617197
  · exact FacP14.primeP206656144397
  · exact FacP15.primeP425427066083

private theorem hprime_4963 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17093674792461989, 1), (237142162394118073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP17093674792461989
  · exact FacP20.primeP237142162394118073

private theorem hprime_4964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (70111728619, 1), (3472547972837, 1), (14784265677967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP70111728619
  · exact FacP16.primeP3472547972837
  · exact FacP17.primeP14784265677967

private theorem hprime_4965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (119131, 1), (12547194643, 1), (4129162802632431209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP3.primeP119131
  · exact FacP13.primeP12547194643
  · exact FacP21.primeP4129162802632431209

private theorem hprime_4966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (272980636352740183452139096508084971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP272980636352740183452139096508084971

private theorem hprime_4967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (1093, 1), (24121, 1), (215809981, 1), (7062068520350122871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP1093
  · exact FacP1.primeP24121
  · exact FacP10.primeP215809981
  · exact FacP22.primeP7062068520350122871

private theorem hprime_4968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (13127, 1), (3917184845295404393560670137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP13127
  · exact FacP27.primeP3917184845295404393560670137

private theorem hprime_4969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31139, 1), (24527410420247829604454992737353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP31139
  · exact FacP29.primeP24527410420247829604454992737353

private theorem hprime_4970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1895488126452191459538397944226157011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1895488126452191459538397944226157011

private theorem hprime_4971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (472160033, 1), (4206276127, 1), (384472060971532279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP472160033
  · exact FacP12.primeP4206276127
  · exact FacP21.primeP384472060971532279

private theorem hprime_4972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (233, 1), (36899, 1), (181517480087, 1), (16513164908369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP233
  · exact FacP2.primeP36899
  · exact FacP14.primeP181517480087
  · exact FacP17.primeP16513164908369

private theorem hprime_4973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (55889, 1), (141587439929498610521366670554783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP55889
  · exact FacP29.primeP141587439929498610521366670554783

private theorem hprime_4974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (229, 1), (3121, 1), (4476650963087212011718653950569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP229
  · exact FacP0.primeP3121
  · exact FacP29.primeP4476650963087212011718653950569

private theorem hprime_4975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (15581521733521610176213299095704817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP15581521733521610176213299095704817

private theorem hprime_4976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (347, 1), (95657664739655943782914507121599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP29.primeP95657664739655943782914507121599

private theorem hprime_4977 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (30531449651590301031386598314448247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP30531449651590301031386598314448247

private theorem hprime_4978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (40357, 1), (6556354099, 1), (29900633711332844796857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP40357
  · exact FacP12.primeP6556354099
  · exact FacP24.primeP29900633711332844796857

private theorem hprime_4979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (878159, 1), (1426602247571680630532676899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP5.primeP878159
  · exact FacP27.primeP1426602247571680630532676899

private theorem hprime_4980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (307, 1), (1901, 1), (953664604279, 1), (14213492652293242211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP307
  · exact FacP0.primeP1901
  · exact FacP15.primeP953664604279
  · exact FacP22.primeP14213492652293242211

private theorem hprime_4981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (101, 1), (757, 1), (342187, 1), (407238511, 1), (3769637837135707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP757
  · exact FacP4.primeP342187
  · exact FacP10.primeP407238511
  · exact FacP19.primeP3769637837135707

private theorem hprime_4982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4729, 1), (1102411, 1), (146365960777891336835787211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4729
  · exact FacP6.primeP1102411
  · exact FacP26.primeP146365960777891336835787211

private theorem hprime_4983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (72921541061, 1), (6451279316495419621763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP14.primeP72921541061
  · exact FacP24.primeP6451279316495419621763

private theorem hprime_4984 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (29, 1), (1183821497, 1), (28689559228976312361067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP11.primeP1183821497
  · exact FacP24.primeP28689559228976312361067

private theorem hprime_4985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5576783, 1), (1418293656887567711001508386107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP5576783
  · exact FacP28.primeP1418293656887567711001508386107

private theorem hprime_4986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20635923829667477281720102287887533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP20635923829667477281720102287887533

private theorem hprime_4987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97, 1), (400849, 1), (1618931, 1), (3030248879545064601751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP97
  · exact FacP5.primeP400849
  · exact FacP6.primeP1618931
  · exact FacP24.primeP3030248879545064601751

private theorem hprime_4988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (416268886483347720609321140009885513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP416268886483347720609321140009885513

private theorem hprime_4989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (233, 1), (1079900338584352961001996344009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP233
  · exact FacP28.primeP1079900338584352961001996344009

private theorem hprime_4990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (37, 1), (30109, 1), (45827008049, 1), (2786388312015137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP2.primeP30109
  · exact FacP14.primeP45827008049
  · exact FacP19.primeP2786388312015137

private theorem hprime_4991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (1613, 1), (42491, 1), (610152746963, 1), (851492033028751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP1613
  · exact FacP2.primeP42491
  · exact FacP15.primeP610152746963
  · exact FacP18.primeP851492033028751

private theorem hprime_4992 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (359, 1), (4178985501036075333635992473767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP359
  · exact FacP29.primeP4178985501036075333635992473767

private theorem hprime_4993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (75503, 1), (482827, 1), (407980513, 1), (33338990324251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP3.primeP75503
  · exact FacP5.primeP482827
  · exact FacP10.primeP407980513
  · exact FacP17.primeP33338990324251

private theorem hprime_4994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (379, 1), (1039, 1), (2897, 1), (53093, 1), (130542791877786680280743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP379
  · exact FacP0.primeP1039
  · exact FacP0.primeP2897
  · exact FacP2.primeP53093
  · exact FacP25.primeP130542791877786680280743

private theorem hprime_4995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (255313, 1), (11333081, 1), (263540895953451566072191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP255313
  · exact FacP8.primeP11333081
  · exact FacP25.primeP263540895953451566072191

private theorem hprime_4996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (10691, 1), (559883, 1), (909494977, 1), (2642423373110621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP10691
  · exact FacP5.primeP559883
  · exact FacP11.primeP909494977
  · exact FacP19.primeP2642423373110621

private theorem hprime_4997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1049, 1), (921009132019, 1), (789114114385158538489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1049
  · exact FacP15.primeP921009132019
  · exact FacP23.primeP789114114385158538489

private theorem hprime_4998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (21067, 1), (83582671, 1), (5982149947, 1), (48611189298883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP21067
  · exact FacP9.primeP83582671
  · exact FacP12.primeP5982149947
  · exact FacP17.primeP48611189298883

private theorem hprime_4999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (74013689254107073, 1), (283288024264706213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP20.primeP74013689254107073
  · exact FacP21.primeP283288024264706213

private theorem hprime_5000 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (2227333, 1), (182628847, 1), (16294354247008901951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2227333
  · exact FacP10.primeP182628847
  · exact FacP22.primeP16294354247008901951

private theorem hprime_5001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (811, 1), (997, 1), (2879, 1), (58699807, 1), (57844877580906046789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP811
  · exact FacP0.primeP997
  · exact FacP0.primeP2879
  · exact FacP9.primeP58699807
  · exact FacP22.primeP57844877580906046789

private theorem hprime_5002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181, 1), (521, 1), (593, 1), (40885072751968157916364531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP0.primeP521
  · exact FacP0.primeP593
  · exact FacP26.primeP40885072751968157916364531

private theorem hprime_5003 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (53, 1), (1607, 1), (694580251, 1), (135605396449817161991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1607
  · exact FacP11.primeP694580251
  · exact FacP23.primeP135605396449817161991

private theorem hprime_5004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (124794645993738473226744733070348093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP124794645993738473226744733070348093

private theorem hprime_5005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (59, 1), (971, 1), (47522671447, 1), (61762124235023190037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP0.primeP971
  · exact FacP14.primeP47522671447
  · exact FacP22.primeP61762124235023190037

private theorem hprime_5006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (43579, 1), (11477269, 1), (44204383, 1), (485417504874943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP2.primeP43579
  · exact FacP8.primeP11477269
  · exact FacP9.primeP44204383
  · exact FacP18.primeP485417504874943

private theorem hprime_5007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38239, 1), (2277662407411277, 1), (36732563693850373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP38239
  · exact FacP19.primeP2277662407411277
  · exact FacP20.primeP36732563693850373

private theorem hprime_5008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149, 1), (89087, 1), (51777016619, 1), (29154473719735601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP3.primeP89087
  · exact FacP14.primeP51777016619
  · exact FacP20.primeP29154473719735601

private theorem hprime_5009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (433, 1), (2522582363846221996040057846201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP433
  · exact FacP28.primeP2522582363846221996040057846201

private theorem hprime_5010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6963128736581, 1), (85098923463139786288787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP6963128736581
  · exact FacP24.primeP85098923463139786288787

private theorem hprime_5011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3594774862404871115508924422064923227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3594774862404871115508924422064923227

private theorem hprime_5012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4078717, 1), (1590001951, 1), (117462461775582365009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP4078717
  · exact FacP11.primeP1590001951
  · exact FacP23.primeP117462461775582365009

private theorem hprime_5013 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (8917423, 1), (80617431972208313909785280983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP8917423
  · exact FacP28.primeP80617431972208313909785280983

private theorem hprime_5014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (491, 1), (4413119, 1), (15282365113353452913835199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP491
  · exact FacP7.primeP4413119
  · exact FacP26.primeP15282365113353452913835199

private theorem hprime_5015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (479, 1), (41759, 1), (1201077940087, 1), (26848230941501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP2.primeP41759
  · exact FacP15.primeP1201077940087
  · exact FacP17.primeP26848230941501

private theorem hprime_5016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (691, 1), (2203, 1), (12199288345419174974028094199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP691
  · exact FacP0.primeP2203
  · exact FacP27.primeP12199288345419174974028094199

private theorem hprime_5017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (201304447, 1), (912482022047404819692905803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP10.primeP201304447
  · exact FacP27.primeP912482022047404819692905803

private theorem hprime_5018 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (29, 1), (37, 1), (1303, 1), (6089, 1), (715427925988023676441991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP0.primeP1303
  · exact FacP0.primeP6089
  · exact FacP25.primeP715427925988023676441991

private theorem hprime_5019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (4397, 1), (29453, 1), (56681, 1), (23433047153, 1), (102920146897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP4397
  · exact FacP2.primeP29453
  · exact FacP2.primeP56681
  · exact FacP13.primeP23433047153
  · exact FacP14.primeP102920146897

private theorem hprime_5020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14633, 1), (5943043, 1), (8753140875446942907914791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14633
  · exact FacP7.primeP5943043
  · exact FacP26.primeP8753140875446942907914791

private theorem hprime_5021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (257, 1), (44987, 1), (192994887079302428990813369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP257
  · exact FacP2.primeP44987
  · exact FacP26.primeP192994887079302428990813369

private theorem hprime_5022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (29989, 1), (148457, 1), (3637230489740194379916589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP2.primeP29989
  · exact FacP3.primeP148457
  · exact FacP25.primeP3637230489740194379916589

private theorem hprime_5023 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (810547, 1), (75149233, 1), (11797737630524567793257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP810547
  · exact FacP9.primeP75149233
  · exact FacP24.primeP11797737630524567793257

private theorem hprime_5024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (1752353, 1), (914776657, 1), (1574042539, 1), (23888423131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP6.primeP1752353
  · exact FacP11.primeP914776657
  · exact FacP11.primeP1574042539
  · exact FacP13.primeP23888423131

private theorem hprime_5025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (9109, 1), (90389845417393, 1), (6892124659933927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP9109
  · exact FacP17.primeP90389845417393
  · exact FacP19.primeP6892124659933927

private theorem hprime_5026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (117370696637, 1), (1102694670314674316808101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP14.primeP117370696637
  · exact FacP25.primeP1102694670314674316808101

private theorem hprime_5027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (89, 1), (151, 1), (151499, 1), (397289596219, 1), (634438342414573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP151
  · exact FacP3.primeP151499
  · exact FacP15.primeP397289596219
  · exact FacP18.primeP634438342414573

private theorem hprime_5028 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (131, 1), (4889, 1), (13523, 1), (59344627, 1), (5015904250882541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP131
  · exact FacP0.primeP4889
  · exact FacP1.primeP13523
  · exact FacP9.primeP59344627
  · exact FacP19.primeP5015904250882541

private theorem hprime_5029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (41, 1), (3907, 1), (6379, 1), (7369, 1), (107308601490889085873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP3907
  · exact FacP0.primeP6379
  · exact FacP0.primeP7369
  · exact FacP23.primeP107308601490889085873

private theorem hprime_5030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (967, 1), (99581, 1), (8129413, 1), (9618084985275416653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP967
  · exact FacP3.primeP99581
  · exact FacP7.primeP8129413
  · exact FacP22.primeP9618084985275416653

private theorem hprime_5031 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (174629160787501162063583177270792149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP174629160787501162063583177270792149

private theorem hprime_5032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (312309462000317107499687839090043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP29.primeP312309462000317107499687839090043

private theorem hprime_5033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (383, 1), (54167, 1), (490543, 1), (225518609, 1), (2899944634282277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP383
  · exact FacP2.primeP54167
  · exact FacP5.primeP490543
  · exact FacP10.primeP225518609
  · exact FacP19.primeP2899944634282277

private theorem hprime_5034 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (24979, 1), (90854715837548478992830148041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP1.primeP24979
  · exact FacP28.primeP90854715837548478992830148041

private theorem hprime_5035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (62327, 1), (996875845877268569261963861473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP2.primeP62327
  · exact FacP28.primeP996875845877268569261963861473

private theorem hprime_5036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (824941070249748242312403894717483241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP824941070249748242312403894717483241

private theorem hprime_5037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1493, 1), (323545487, 1), (16333569376078864222419439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1493
  · exact FacP10.primeP323545487
  · exact FacP26.primeP16333569376078864222419439

private theorem hprime_5038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (127, 1), (556716817842668197062110162432269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP127
  · exact FacP30.primeP556716817842668197062110162432269

private theorem hprime_5039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (59, 1), (653, 1), (15467, 1), (51002246255872177151457839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP653
  · exact FacP1.primeP15467
  · exact FacP26.primeP51002246255872177151457839

private theorem hprime_5040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (293, 1), (933967, 1), (1543453829, 1), (105849997716659953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP5.primeP933967
  · exact FacP11.primeP1543453829
  · exact FacP20.primeP105849997716659953

private theorem hprime_5041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (606828201866897115310016393783385619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP606828201866897115310016393783385619

private theorem hprime_5042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (559571, 1), (132552836443, 1), (270025859320246069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP559571
  · exact FacP14.primeP132552836443
  · exact FacP21.primeP270025859320246069

private theorem hprime_5043 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (853299413, 1), (37021073267418932436836017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP11.primeP853299413
  · exact FacP26.primeP37021073267418932436836017

private theorem hprime_5044 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (59, 1), (577, 1), (343341777625728877149186452023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP577
  · exact FacP28.primeP343341777625728877149186452023

private theorem hprime_5045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (58367, 1), (578050666763, 1), (22515916078356758023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP58367
  · exact FacP15.primeP578050666763
  · exact FacP22.primeP22515916078356758023

private theorem hprime_5046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (173, 1), (4102129243, 1), (20196523027566254007167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP173
  · exact FacP12.primeP4102129243
  · exact FacP24.primeP20196523027566254007167

private theorem hprime_5047 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (131, 1), (179, 1), (1747099, 1), (214711097, 1), (20173527110263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP131
  · exact FacP0.primeP179
  · exact FacP6.primeP1747099
  · exact FacP10.primeP214711097
  · exact FacP17.primeP20173527110263

private theorem hprime_5048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (10696205458182125319266096296987667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP30.primeP10696205458182125319266096296987667

private theorem hprime_5049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (367, 1), (419, 1), (10909, 1), (1470861647, 1), (103082917127719643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP367
  · exact FacP0.primeP419
  · exact FacP1.primeP10909
  · exact FacP11.primeP1470861647
  · exact FacP20.primeP103082917127719643

private theorem hprime_5050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (739, 1), (11119, 1), (20414203552963433693419449557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP739
  · exact FacP1.primeP11119
  · exact FacP27.primeP20414203552963433693419449557

private theorem hprime_5051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277979613797255488609688754267919937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP277979613797255488609688754267919937

private theorem hprime_5052 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (10337, 1), (17629433, 1), (13173365148178812508219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP10337
  · exact FacP8.primeP17629433
  · exact FacP24.primeP13173365148178812508219

private theorem hprime_5053 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 1), (1447, 1), (316184484080557, 1), (48216901540739209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1447
  · exact FacP18.primeP316184484080557
  · exact FacP20.primeP48216901540739209

private theorem hprime_5054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (349, 1), (10391, 1), (2086457, 1), (3459179830327659991061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP349
  · exact FacP1.primeP10391
  · exact FacP6.primeP2086457
  · exact FacP24.primeP3459179830327659991061

private theorem hprime_5055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (1939591850549641, 1), (4034282245283040029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP19.primeP1939591850549641
  · exact FacP21.primeP4034282245283040029

private theorem hprime_5056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (4815593, 1), (11236549, 1), (410112500707693346111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4815593
  · exact FacP8.primeP11236549
  · exact FacP23.primeP410112500707693346111

private theorem hprime_5057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (41, 1), (43, 1), (47, 1), (29127345881, 1), (112599027785898372809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP13.primeP29127345881
  · exact FacP23.primeP112599027785898372809

private theorem hprime_5058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (182608407064051, 1), (43153712526205586995783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP182608407064051
  · exact FacP24.primeP43153712526205586995783

private theorem hprime_5059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (20454307957, 1), (10318982963450237659675151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP13.primeP20454307957
  · exact FacP26.primeP10318982963450237659675151

private theorem hprime_5060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (252104579, 1), (167400118110902379087831001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP252104579
  · exact FacP26.primeP167400118110902379087831001

private theorem hprime_5061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (659, 1), (14503, 1), (14759, 1), (443658883, 1), (153448301771287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP659
  · exact FacP1.primeP14503
  · exact FacP1.primeP14759
  · exact FacP11.primeP443658883
  · exact FacP18.primeP153448301771287

private theorem hprime_5062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 2), (47, 1), (36935524464993257161697005162457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP29.primeP36935524464993257161697005162457

private theorem hprime_5063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (107, 1), (1889, 1), (14221, 1), (132880676823732212497215787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP0.primeP1889
  · exact FacP1.primeP14221
  · exact FacP26.primeP132880676823732212497215787

private theorem hprime_5064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (10133, 1), (47221, 1), (279091435307178609068930413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP1.primeP10133
  · exact FacP2.primeP47221
  · exact FacP27.primeP279091435307178609068930413

private theorem hprime_5065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (27239, 1), (24548401, 1), (4116919501, 1), (275525548333127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP27239
  · exact FacP8.primeP24548401
  · exact FacP12.primeP4116919501
  · exact FacP18.primeP275525548333127

private theorem hprime_5066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (719, 1), (1097, 1), (5701, 1), (76171087198662763685327861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP719
  · exact FacP0.primeP1097
  · exact FacP0.primeP5701
  · exact FacP26.primeP76171087198662763685327861

private theorem hprime_5067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (251, 1), (5849, 1), (1028941, 1), (11538437, 1), (3346975295028643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP5849
  · exact FacP6.primeP1028941
  · exact FacP8.primeP11538437
  · exact FacP19.primeP3346975295028643

private theorem hprime_5068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (307, 1), (1019, 1), (56022604837319, 1), (124675866124097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP307
  · exact FacP0.primeP1019
  · exact FacP17.primeP56022604837319
  · exact FacP18.primeP124675866124097

private theorem hprime_5069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1831, 1), (54331, 1), (7622942303502075819105433549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1831
  · exact FacP2.primeP54331
  · exact FacP27.primeP7622942303502075819105433549

private theorem hprime_5070 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (10459, 1), (14500518000251165236140174040717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10459
  · exact FacP29.primeP14500518000251165236140174040717

private theorem hprime_5071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (53, 1), (89, 1), (72547, 1), (130340518620658549931203769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP3.primeP72547
  · exact FacP26.primeP130340518620658549931203769

private theorem hprime_5072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (719041, 1), (96940499225839623886338505019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP5.primeP719041
  · exact FacP28.primeP96940499225839623886338505019

private theorem hprime_5073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (149, 1), (1033, 1), (21521, 1), (2150185392779, 1), (18128428985371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP149
  · exact FacP0.primeP1033
  · exact FacP1.primeP21521
  · exact FacP16.primeP2150185392779
  · exact FacP17.primeP18128428985371

private theorem hprime_5074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2125057663, 1), (356740998636116867197560661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP2125057663
  · exact FacP27.primeP356740998636116867197560661

private theorem hprime_5075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (758069020395389530083457515018591149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP758069020395389530083457515018591149

private theorem hprime_5076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (727, 1), (1578631, 1), (660463357704855116331749651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP6.primeP1578631
  · exact FacP27.primeP660463357704855116331749651

private theorem hprime_5077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (133303, 1), (11686453, 1), (122528507, 1), (41256080067489907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP133303
  · exact FacP8.primeP11686453
  · exact FacP10.primeP122528507
  · exact FacP20.primeP41256080067489907

private theorem hprime_5078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (101, 1), (547, 1), (28111, 1), (9208161146265860421943579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP101
  · exact FacP0.primeP547
  · exact FacP1.primeP28111
  · exact FacP26.primeP9208161146265860421943579

private theorem hprime_5079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (347, 1), (607, 1), (751, 1), (221197, 1), (14643161222140474982687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP347
  · exact FacP0.primeP607
  · exact FacP0.primeP751
  · exact FacP4.primeP221197
  · exact FacP24.primeP14643161222140474982687

private theorem hprime_5080 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (73, 1), (16547, 1), (26139072499141656569786598829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP1.primeP16547
  · exact FacP28.primeP26139072499141656569786598829

private theorem hprime_5081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (3203, 1), (5743, 1), (98177686333, 1), (410458854168593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP3203
  · exact FacP0.primeP5743
  · exact FacP14.primeP98177686333
  · exact FacP18.primeP410458854168593

private theorem hprime_5082 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2017, 1), (930211, 1), (1503899, 1), (53711558701326977719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2017
  · exact FacP5.primeP930211
  · exact FacP6.primeP1503899
  · exact FacP22.primeP53711558701326977719

private theorem hprime_5083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (9721, 1), (25208657, 1), (237845425789641907309253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP9721
  · exact FacP8.primeP25208657
  · exact FacP25.primeP237845425789641907309253

private theorem hprime_5084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (15229213, 1), (60991990691, 1), (1307341957888661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP8.primeP15229213
  · exact FacP14.primeP60991990691
  · exact FacP19.primeP1307341957888661

private theorem hprime_5085 : ∀ q e, (q, e) ∈ [(5, 2), (23, 1), (3017593, 1), (23917987762900984758568111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP7.primeP3017593
  · exact FacP26.primeP23917987762900984758568111

private theorem hprime_5086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (2909, 1), (1988033959694621373431148123863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP2909
  · exact FacP28.primeP1988033959694621373431148123863

private theorem hprime_5087 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (233, 1), (137897731, 1), (411256679, 1), (1792841838194357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP10.primeP137897731
  · exact FacP10.primeP411256679
  · exact FacP19.primeP1792841838194357

private theorem hprime_5088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1559, 1), (53201, 1), (94907949493364723381707112341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1559
  · exact FacP2.primeP53201
  · exact FacP28.primeP94907949493364723381707112341

private theorem hprime_5089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (7355376911069310876894259707501641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP30.primeP7355376911069310876894259707501641

private theorem hprime_5090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (59, 1), (21089, 1), (594010500119, 1), (27697780856351581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP1.primeP21089
  · exact FacP15.primeP594010500119
  · exact FacP20.primeP27697780856351581

private theorem hprime_5091 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (47, 1), (233, 1), (307, 1), (55247283982789, 1), (163108172869777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP233
  · exact FacP0.primeP307
  · exact FacP17.primeP55247283982789
  · exact FacP18.primeP163108172869777

private theorem hprime_5092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 3), (75539, 1), (698729, 1), (1278826278720996585869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP3.primeP75539
  · exact FacP5.primeP698729
  · exact FacP23.primeP1278826278720996585869

private theorem hprime_5093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (13844053, 1), (282194181970437159909728003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP13844053
  · exact FacP27.primeP282194181970437159909728003

private theorem hprime_5094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 2), (641, 1), (809, 1), (9704667659779, 1), (283722641928343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP641
  · exact FacP0.primeP809
  · exact FacP16.primeP9704667659779
  · exact FacP18.primeP283722641928343

private theorem hprime_5095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (101266757, 1), (71523975193740760139708771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP9.primeP101266757
  · exact FacP26.primeP71523975193740760139708771

private theorem hprime_5096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 2), (53, 1), (659, 1), (33289, 1), (65140155196137547410509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP2.primeP33289
  · exact FacP24.primeP65140155196137547410509

private theorem hprime_5097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (26694067, 1), (106355462194636605319845367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP26694067
  · exact FacP26.primeP106355462194636605319845367

private theorem hprime_5098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (89, 1), (158854249, 1), (162085116899554515678251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP89
  · exact FacP10.primeP158854249
  · exact FacP25.primeP162085116899554515678251

private theorem hprime_5099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (356453, 1), (3235382768603, 1), (656577301753475513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP356453
  · exact FacP16.primeP3235382768603
  · exact FacP21.primeP656577301753475513

private theorem hprime_5100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6803, 1), (274719338615084937435765675389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6803
  · exact FacP28.primeP274719338615084937435765675389

private theorem hprime_5101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (389, 1), (1667, 1), (1789, 1), (524753506900561008044647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP389
  · exact FacP0.primeP1667
  · exact FacP0.primeP1789
  · exact FacP25.primeP524753506900561008044647

private theorem hprime_5102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (44171, 1), (19707601, 1), (1352780068787581121803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP2.primeP44171
  · exact FacP8.primeP19707601
  · exact FacP23.primeP1352780068787581121803

private theorem hprime_5103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (127, 1), (769, 1), (10987800098760498796513132321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP127
  · exact FacP0.primeP769
  · exact FacP27.primeP10987800098760498796513132321

private theorem hprime_5104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13963357500880243, 1), (1441229628353405921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP13963357500880243
  · exact FacP21.primeP1441229628353405921

private theorem hprime_5105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4567, 1), (27816552817, 1), (61940871851130689873579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4567
  · exact FacP13.primeP27816552817
  · exact FacP24.primeP61940871851130689873579

private theorem hprime_5106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (317, 1), (7393, 1), (39465389, 1), (112009211, 1), (505165227989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP317
  · exact FacP0.primeP7393
  · exact FacP9.primeP39465389
  · exact FacP10.primeP112009211
  · exact FacP15.primeP505165227989

private theorem hprime_5107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1493, 1), (14314843, 1), (35423575470990094399633103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1493
  · exact FacP8.primeP14314843
  · exact FacP26.primeP35423575470990094399633103

private theorem hprime_5108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (641, 1), (13270147535570360037601559921267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP641
  · exact FacP29.primeP13270147535570360037601559921267

private theorem hprime_5109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (259681, 1), (5826311, 1), (16012133227, 1), (8718999798739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP4.primeP259681
  · exact FacP7.primeP5826311
  · exact FacP13.primeP16012133227
  · exact FacP16.primeP8718999798739

private theorem hprime_5110 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (283, 1), (733, 1), (814709537, 1), (895840235120190948541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP733
  · exact FacP11.primeP814709537
  · exact FacP23.primeP895840235120190948541

private theorem hprime_5111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (2012743, 1), (126100494983430316202814147361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP6.primeP2012743
  · exact FacP28.primeP126100494983430316202814147361

private theorem hprime_5112 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (139, 1), (5443, 1), (115679, 1), (372613, 1), (10778333, 1), (2633211401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP139
  · exact FacP0.primeP5443
  · exact FacP3.primeP115679
  · exact FacP4.primeP372613
  · exact FacP8.primeP10778333
  · exact FacP12.primeP2633211401

private theorem hprime_5113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (853, 1), (5297, 1), (9854187883681696751225518129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP853
  · exact FacP0.primeP5297
  · exact FacP27.primeP9854187883681696751225518129

private theorem hprime_5114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (756891727189500751197476851597098119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP756891727189500751197476851597098119

private theorem hprime_5115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (1987, 1), (16560103137899129917445265262057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1987
  · exact FacP29.primeP16560103137899129917445265262057

private theorem hprime_5116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (709, 1), (132011111, 1), (38292421423762557382373411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP709
  · exact FacP10.primeP132011111
  · exact FacP26.primeP38292421423762557382373411

private theorem hprime_5117 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1515721, 1), (1134736854319, 1), (62346128436539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP6.primeP1515721
  · exact FacP15.primeP1134736854319
  · exact FacP17.primeP62346128436539

private theorem hprime_5118 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (43, 1), (47, 1), (5009, 1), (14877986887, 1), (200975072768018249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP0.primeP5009
  · exact FacP13.primeP14877986887
  · exact FacP20.primeP200975072768018249

private theorem hprime_5119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (35407, 1), (108987768000961, 1), (3323378424989461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP2.primeP35407
  · exact FacP18.primeP108987768000961
  · exact FacP19.primeP3323378424989461

private theorem hprime_5120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (73, 1), (128173, 1), (872537647, 1), (13373329311812933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP73
  · exact FacP3.primeP128173
  · exact FacP11.primeP872537647
  · exact FacP19.primeP13373329311812933

private theorem hprime_5121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (521, 1), (3965486088121898792490599209759441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP521
  · exact FacP30.primeP3965486088121898792490599209759441

private theorem hprime_5122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5107, 1), (35281, 1), (5370517, 1), (21302707, 1), (970961457539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5107
  · exact FacP2.primeP35281
  · exact FacP7.primeP5370517
  · exact FacP8.primeP21302707
  · exact FacP15.primeP970961457539

private theorem hprime_5123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (18838009, 1), (40159533036856392520616076667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP18838009
  · exact FacP28.primeP40159533036856392520616076667

private theorem hprime_5124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (59, 1), (173, 1), (18792436891372503601636261519961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP59
  · exact FacP0.primeP173
  · exact FacP29.primeP18792436891372503601636261519961

private theorem hprime_5125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (48514331, 1), (1364547477983, 1), (160933541530009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP9.primeP48514331
  · exact FacP15.primeP1364547477983
  · exact FacP18.primeP160933541530009

private theorem hprime_5126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (25657, 1), (767360469307, 1), (399426943337403740327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP25657
  · exact FacP15.primeP767360469307
  · exact FacP23.primeP399426943337403740327

private theorem hprime_5127 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (683, 1), (4999, 1), (30485071, 1), (2231363383, 1), (50100709181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP683
  · exact FacP0.primeP4999
  · exact FacP9.primeP30485071
  · exact FacP12.primeP2231363383
  · exact FacP14.primeP50100709181

private theorem hprime_5128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (739, 1), (9871391759, 1), (259752386949657988630961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP739
  · exact FacP13.primeP9871391759
  · exact FacP25.primeP259752386949657988630961

private theorem hprime_5129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7489, 1), (509408802031099, 1), (541446207222958351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7489
  · exact FacP18.primeP509408802031099
  · exact FacP21.primeP541446207222958351

private theorem hprime_5130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (47, 1), (383, 1), (86993, 1), (194119, 1), (149333633, 1), (4680822942529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP0.primeP383
  · exact FacP3.primeP86993
  · exact FacP4.primeP194119
  · exact FacP10.primeP149333633
  · exact FacP16.primeP4680822942529

private theorem hprime_5131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1283, 1), (935566961005656663232474043957957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1283
  · exact FacP30.primeP935566961005656663232474043957957

private theorem hprime_5132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7861549117530025254832996604804844569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7861549117530025254832996604804844569

private theorem hprime_5133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29543981, 1), (63178302422303, 1), (1106532919701617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP29543981
  · exact FacP17.primeP63178302422303
  · exact FacP18.primeP1106532919701617

private theorem hprime_5134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (42239, 1), (4184881, 1), (1267133099, 1), (57199518090293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP2.primeP42239
  · exact FacP7.primeP4184881
  · exact FacP11.primeP1267133099
  · exact FacP17.primeP57199518090293

private theorem hprime_5135 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (227, 1), (25933, 1), (137339, 1), (54112681867, 1), (2706958575257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP1.primeP25933
  · exact FacP3.primeP137339
  · exact FacP14.primeP54112681867
  · exact FacP16.primeP2706958575257

private theorem hprime_5136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (3652447, 1), (10924226968095486925698086113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP7.primeP3652447
  · exact FacP27.primeP10924226968095486925698086113

private theorem hprime_5137 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (137, 1), (280973879, 1), (18611402749684586779102117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP10.primeP280973879
  · exact FacP26.primeP18611402749684586779102117

private theorem hprime_5138 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (4139, 1), (544897, 1), (19595353, 1), (28594884607902521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4139
  · exact FacP5.primeP544897
  · exact FacP8.primeP19595353
  · exact FacP20.primeP28594884607902521

private theorem hprime_5139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (991, 1), (443093079683, 1), (116605099384530587317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP991
  · exact FacP15.primeP443093079683
  · exact FacP23.primeP116605099384530587317

private theorem hprime_5140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (934014506334863, 1), (333969334900779623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP18.primeP934014506334863
  · exact FacP21.primeP333969334900779623

private theorem hprime_5141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (1913, 1), (1707067909425353, 1), (3259373468043031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP1913
  · exact FacP19.primeP1707067909425353
  · exact FacP19.primeP3259373468043031

private theorem hprime_5142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8533516279, 1), (419701728088468641735225949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP8533516279
  · exact FacP27.primeP419701728088468641735225949

private theorem hprime_5143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (47, 1), (33289, 1), (76603963, 1), (554097367, 1), (307468366727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP2.primeP33289
  · exact FacP9.primeP76603963
  · exact FacP11.primeP554097367
  · exact FacP15.primeP307468366727

private theorem hprime_5144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (2797, 1), (15311073896893, 1), (297598620867514669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP0.primeP2797
  · exact FacP17.primeP15311073896893
  · exact FacP21.primeP297598620867514669

private theorem hprime_5145 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (10973, 1), (2204863, 1), (1304170455163527558257597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP1.primeP10973
  · exact FacP6.primeP2204863
  · exact FacP25.primeP1304170455163527558257597

private theorem hprime_5146 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (183125589054713, 1), (165007617511053366983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP183125589054713
  · exact FacP23.primeP165007617511053366983

private theorem hprime_5147 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (233, 1), (3813292772743, 1), (749258841703919087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP233
  · exact FacP16.primeP3813292772743
  · exact FacP21.primeP749258841703919087

private theorem hprime_5148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (163, 1), (50221, 1), (2863735447, 1), (10809464697163535069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP163
  · exact FacP2.primeP50221
  · exact FacP12.primeP2863735447
  · exact FacP22.primeP10809464697163535069

private theorem hprime_5149 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (101, 1), (28214708963884919505031888661239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP101
  · exact FacP29.primeP28214708963884919505031888661239

private theorem hprime_5150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1439, 2), (10941810549053, 1), (33326290397455141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1439
  · exact FacP16.primeP10941810549053
  · exact FacP20.primeP33326290397455141

private theorem hprime_5151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4554193910891, 1), (165749036529959335598377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP4554193910891
  · exact FacP25.primeP165749036529959335598377

private theorem hprime_5152 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (17, 1), (59, 1), (67, 1), (401, 1), (258800762826429531674858113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP59
  · exact FacP0.primeP67
  · exact FacP0.primeP401
  · exact FacP27.primeP258800762826429531674858113

private theorem hprime_5153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (43, 1), (24989, 1), (8428909, 1), (11996030202409565430593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP1.primeP24989
  · exact FacP7.primeP8428909
  · exact FacP24.primeP11996030202409565430593

private theorem hprime_5154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (430589, 1), (48753684139, 1), (403949450209814923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP5.primeP430589
  · exact FacP14.primeP48753684139
  · exact FacP21.primeP403949450209814923

private theorem hprime_5155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (317, 1), (5119, 1), (4838913750865034594710031146769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP317
  · exact FacP0.primeP5119
  · exact FacP29.primeP4838913750865034594710031146769

private theorem hprime_5156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (44393915355235949291466438601382719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP44393915355235949291466438601382719

private theorem hprime_5157 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (19, 1), (23, 1), (479, 1), (1051, 1), (6619, 1), (10159, 1), (2381791, 1), (7578620099527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP0.primeP1051
  · exact FacP0.primeP6619
  · exact FacP1.primeP10159
  · exact FacP6.primeP2381791
  · exact FacP16.primeP7578620099527

private theorem hprime_5158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (402859, 1), (12693488040283, 1), (10662407821031353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP402859
  · exact FacP16.primeP12693488040283
  · exact FacP19.primeP10662407821031353

private theorem hprime_5159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (421, 1), (11933, 1), (230203, 1), (328429, 1), (134732628201925181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP421
  · exact FacP1.primeP11933
  · exact FacP4.primeP230203
  · exact FacP4.primeP328429
  · exact FacP20.primeP134732628201925181

private theorem hprime_5160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (2186719511, 1), (9325827923619935022556537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP12.primeP2186719511
  · exact FacP26.primeP9325827923619935022556537

private theorem hprime_5161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (21191185136591095631595801989424503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP21191185136591095631595801989424503

private theorem hprime_5162 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (982328673266400357222284699839219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP982328673266400357222284699839219

private theorem hprime_5163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (32789, 1), (612283733289414061731416999117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP32789
  · exact FacP28.primeP612283733289414061731416999117

private theorem hprime_5164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1153, 1), (14197, 1), (479522866776731197566580680089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1153
  · exact FacP1.primeP14197
  · exact FacP28.primeP479522866776731197566580680089

private theorem hprime_5165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (27947, 1), (36287046843961, 1), (57215903168771803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP27947
  · exact FacP17.primeP36287046843961
  · exact FacP20.primeP57215903168771803

private theorem hprime_5166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (31019, 1), (776497, 1), (239019261319161767729671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP2.primeP31019
  · exact FacP5.primeP776497
  · exact FacP25.primeP239019261319161767729671

private theorem hprime_5167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (184740282799, 1), (371793173077, 1), (10978641984269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP184740282799
  · exact FacP15.primeP371793173077
  · exact FacP16.primeP10978641984269

private theorem hprime_5168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (37, 1), (42961, 1), (5971042063295017658320512863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP2.primeP42961
  · exact FacP27.primeP5971042063295017658320512863

private theorem hprime_5169 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (485186803819, 1), (310804681001857905341539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP485186803819
  · exact FacP25.primeP310804681001857905341539

private theorem hprime_5170 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (30465544777, 1), (60538720500627740334731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP13.primeP30465544777
  · exact FacP24.primeP60538720500627740334731

private theorem hprime_5171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4733644117, 1), (31786967750261977814290843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP4733644117
  · exact FacP26.primeP31786967750261977814290843

private theorem hprime_5172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1361, 1), (323927, 1), (64090163, 1), (85990283, 1), (176091889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP4.primeP323927
  · exact FacP9.primeP64090163
  · exact FacP9.primeP85990283
  · exact FacP10.primeP176091889

private theorem hprime_5173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (103, 1), (313, 1), (1907, 1), (2998031, 1), (511133206252239847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP103
  · exact FacP0.primeP313
  · exact FacP0.primeP1907
  · exact FacP7.primeP2998031
  · exact FacP21.primeP511133206252239847

private theorem hprime_5174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (15017, 1), (1159843, 1), (458637479, 1), (720216190110283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP1.primeP15017
  · exact FacP6.primeP1159843
  · exact FacP11.primeP458637479
  · exact FacP18.primeP720216190110283

private theorem hprime_5175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37, 1), (1848881772007, 1), (106822985265179477519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP16.primeP1848881772007
  · exact FacP23.primeP106822985265179477519

private theorem hprime_5176 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (11503, 1), (1929533351, 1), (1420887381157920219977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP1.primeP11503
  · exact FacP12.primeP1929533351
  · exact FacP23.primeP1420887381157920219977

private theorem hprime_5177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3011, 1), (168353, 1), (1486549233077309614199841229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3011
  · exact FacP4.primeP168353
  · exact FacP27.primeP1486549233077309614199841229

private theorem hprime_5178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 2), (119520281850699145840596920921891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP29.primeP119520281850699145840596920921891

private theorem hprime_5179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (43, 1), (1067371, 1), (4413578317, 1), (218767105470589537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP6.primeP1067371
  · exact FacP12.primeP4413578317
  · exact FacP20.primeP218767105470589537

private theorem hprime_5180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (28661, 1), (224129, 1), (5884393, 1), (207473481994360072063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP28661
  · exact FacP4.primeP224129
  · exact FacP7.primeP5884393
  · exact FacP23.primeP207473481994360072063

private theorem hprime_5181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16305130778546699, 1), (196114910609050057633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP16305130778546699
  · exact FacP23.primeP196114910609050057633

private theorem hprime_5182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (257, 1), (561703, 1), (14998493, 1), (400229010810128371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP257
  · exact FacP5.primeP561703
  · exact FacP8.primeP14998493
  · exact FacP21.primeP400229010810128371

private theorem hprime_5183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (28107779828535840997314043402370389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP30.primeP28107779828535840997314043402370389

private theorem hprime_5184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (57580537260929, 1), (10475318658086156498297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP17.primeP57580537260929
  · exact FacP24.primeP10475318658086156498297

private theorem hprime_5185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (857, 1), (280607, 1), (3131235384541269233605807687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP857
  · exact FacP4.primeP280607
  · exact FacP27.primeP3131235384541269233605807687

private theorem hprime_5186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (199, 1), (2081, 1), (68209, 1), (919210882397188368321641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP199
  · exact FacP0.primeP2081
  · exact FacP3.primeP68209
  · exact FacP25.primeP919210882397188368321641

private theorem hprime_5187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (4857287, 1), (624002243, 1), (136132864398734696627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP7.primeP4857287
  · exact FacP11.primeP624002243
  · exact FacP23.primeP136132864398734696627

private theorem hprime_5188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (37, 1), (46309, 1), (29853979, 1), (989827633, 1), (41358600419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP2.primeP46309
  · exact FacP9.primeP29853979
  · exact FacP11.primeP989827633
  · exact FacP13.primeP41358600419

private theorem hprime_5189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1087, 1), (1151, 1), (7643, 1), (904933, 1), (152928661, 1), (568893181903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1087
  · exact FacP0.primeP1151
  · exact FacP0.primeP7643
  · exact FacP5.primeP904933
  · exact FacP10.primeP152928661
  · exact FacP15.primeP568893181903

private theorem hprime_5190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (691, 1), (51831504354716633, 1), (99830042759647429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP691
  · exact FacP20.primeP51831504354716633
  · exact FacP20.primeP99830042759647429

private theorem hprime_5191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (76828583776302377, 1), (26844681522019418543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP76828583776302377
  · exact FacP22.primeP26844681522019418543

private theorem hprime_5192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1433, 1), (3735443, 1), (1464184893070451714997109777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1433
  · exact FacP7.primeP3735443
  · exact FacP27.primeP1464184893070451714997109777

private theorem hprime_5193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2564648055280303, 1), (9334384085201955977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP2564648055280303
  · exact FacP22.primeP9334384085201955977

private theorem hprime_5194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (2229264649, 1), (4272581242918910320312909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP12.primeP2229264649
  · exact FacP25.primeP4272581242918910320312909

private theorem hprime_5195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6849499, 1), (7464238881038010392000070583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP6849499
  · exact FacP27.primeP7464238881038010392000070583

private theorem hprime_5196 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (17, 2), (23, 2), (53, 1), (1710732201403, 1), (4023931559894417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP15.primeP1710732201403
  · exact FacP19.primeP4023931559894417

private theorem hprime_5197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (1283, 1), (28229, 1), (8381954969, 1), (116797796450460089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP1283
  · exact FacP1.primeP28229
  · exact FacP13.primeP8381954969
  · exact FacP20.primeP116797796450460089

private theorem hprime_5198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1621, 1), (30859, 1), (15040212950702293389465062117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1621
  · exact FacP2.primeP30859
  · exact FacP27.primeP15040212950702293389465062117

private theorem hprime_5199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (571, 1), (13721872192996631273077782767304829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP571
  · exact FacP30.primeP13721872192996631273077782767304829

def facTablePart_12 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 22818196949, Q := 21721271040, lo := 743411, hi := 1486819, k := 3838811620805, N0 := 8144233017992305696353879484975233595, pe := [(5, 1), (7, 1), (390673, 1), (174763097, 1), (3408152480129834765857, 1)], hprime := hprime_4800, heq := rfl },
  { C := 125067215, D := 65691648, P := 199493038957, Q := 189902926080, lo := 743576, hi := 1487149, k := 33554196264925, N0 := 622505273012504400586039215009169213475, pe := [(5, 2), (7, 1), (23, 1), (173, 1), (15173, 1), (58919572742114619664380839131, 1)], hprime := hprime_4801, heq := rfl },
  { C := 125067215, D := 65691648, P := 133627094507, Q := 127203316800, lo := 743938, hi := 1487873, k := 22464783884795, N0 := 279303638275966456472195674039163379205, pe := [(5, 1), (7, 1), (7980103950741898756348447829690382263, 1)], hprime := hprime_4802, heq := rfl },
  { C := 125067215, D := 65691648, P := 174742447679, Q := 166341954240, lo := 7439503, hi := 14879002, k := 2937636631055, N0 := 477621475566584821496970717947207503345, pe := [(5, 1), (7, 1), (23, 1), (64246698945572707, 1), (9235005267600448447, 1)], hprime := hprime_4803, heq := rfl },
  { C := 125067215, D := 65691648, P := 10743217249, Q := 10226764800, lo := 744240, hi := 1488477, k := 1805368389265, N0 := 1805328581753998287243916037342138735, pe := [(5, 1), (7, 1), (17, 1), (3389, 1), (29473, 1), (421834397, 1), (72011422401017357, 1)], hprime := hprime_4804, heq := rfl },
  { C := 125067215, D := 65691648, P := 199452123253, Q := 189863976960, lo := 744546, hi := 1489090, k := 33503583409765, N0 := 622249948430963047815760325243508353435, pe := [(5, 1), (7, 1), (23, 1), (22721, 1), (22494679943, 1), (1512382797543071593289, 1)], hprime := hprime_4805, heq := rfl },
  { C := 125067215, D := 65691648, P := 199445303969, Q := 189857485440, lo := 744708, hi := 1489414, k := 33495147933905, N0 := 622207399425786874205242051084353736495, pe := [(5, 1), (7, 1), (23, 1), (64443937, 1), (11993811714074214821767287907, 1)], hprime := hprime_4806, heq := rfl },
  { C := 125067215, D := 65691648, P := 8256095503, Q := 7859194560, lo := 74479164, hi := 148958326, k := 13863835615, N0 := 1066194358092306217352410948020119585, pe := [(5, 1), (7, 1), (1205447, 1), (1555728197659, 1), (16243757293949447, 1)], hprime := hprime_4807, heq := rfl },
  { C := 125067215, D := 65691648, P := 89975672887, Q := 85650324480, lo := 744843, hi := 1489683, k := 15107923786375, N0 := 126630332629452693182612948719617820025, pe := [(5, 2), (7, 1), (723601900739729675329216849826387543, 1)], hprime := hprime_4808, heq := rfl },
  { C := 125067215, D := 65691648, P := 133609975777, Q := 127187020800, lo := 744847, hi := 1489692, k := 22434477705745, N0 := 279232080214352142881433897118009718255, pe := [(5, 1), (7, 1), (1301, 1), (3701, 1), (1656917503173057598720771054093, 1)], hprime := hprime_4809, heq := rfl },
  { C := 125067215, D := 65691648, P := 174739038037, Q := 166338708480, lo := 7450054, hi := 14900105, k := 2933418893125, N0 := 477602836588812930383401253736413913275, pe := [(5, 2), (7, 1), (23, 1), (51970179211381, 1), (2283214944345326623591, 1)], hprime := hprime_4810, heq := rfl },
  { C := 125067215, D := 65691648, P := 199431665401, Q := 189844502400, lo := 745033, hi := 1490063, k := 33478276982185, N0 := 622122305779789428570943966310434953815, pe := [(5, 1), (7, 1), (23, 1), (3812729, 1), (202695428943184082207941136227, 1)], hprime := hprime_4811, heq := rfl },
  { C := 125067215, D := 65691648, P := 68234550817, Q := 64954350720, lo := 745342, hi := 1490681, k := 11449675408465, N0 := 72827636312360829162049714457766665135, pe := [(5, 1), (7, 1), (17, 1), (577, 1), (2591, 1), (5861, 1), (51517, 1), (247298327, 1), (1096459408381, 1)], hprime := hprime_4812, heq := rfl },
  { C := 125067215, D := 65691648, P := 199411207549, Q := 189825027840, lo := 745520, hi := 1491037, k := 33452970554605, N0 := 621994676221680514086342998010532907795, pe := [(5, 1), (7, 1), (23, 1), (1409, 1), (19577756685087827, 1), (28010242404135533, 1)], hprime := hprime_4813, heq := rfl },
  { C := 125067215, D := 65691648, P := 133596280793, Q := 127173984000, lo := 745577, hi := 1491150, k := 22410232762505, N0 := 279174840365892731866843058793806917495, pe := [(5, 1), (7, 1), (89, 1), (89622741690495259026273855150499813, 1)], hprime := hprime_4814, heq := rfl },
  { C := 125067215, D := 65691648, P := 199394159339, Q := 189808799040, lo := 745926, hi := 1491850, k := 33431881864955, N0 := 621888328258236401485451170049842653445, pe := [(5, 1), (7, 1), (23, 2), (7013, 1), (332081, 1), (14422509128122826643497771, 1)], hprime := hprime_4815, heq := rfl },
  { C := 125067215, D := 65691648, P := 68231084759, Q := 64951051200, lo := 746059, hi := 1492116, k := 11438083679015, N0 := 72820237667457315270240815606051232985, pe := [(5, 1), (7, 1), (2080578219070209007721166160172892371, 1)], hprime := hprime_4816, heq := rfl },
  { C := 125067215, D := 65691648, P := 199383930413, Q := 189799061760, lo := 746171, hi := 1492338, k := 33419228651165, N0 := 621824523844524835511654536817818952035, pe := [(5, 1), (7, 1), (23, 1), (60041, 1), (12865422372238697666566656404207, 1)], hprime := hprime_4817, heq := rfl },
  { C := 125067215, D := 65691648, P := 10270534891, Q := 9776793600, lo := 7463640, hi := 14927277, k := 172102007035, N0 := 1649958956043347449110804299640456965, pe := [(5, 1), (7, 1), (15775455127, 1), (2988293147732862597421537, 1)], hprime := hprime_4818, heq := rfl },
  { C := 125067215, D := 65691648, P := 133579162063, Q := 127157688000, lo := 746491, hi := 1492978, k := 22379926583455, N0 := 279103298806358517921127739904453576545, pe := [(5, 1), (7, 1), (17, 1), (780088115580889, 1), (601318190977911482099, 1)], hprime := hprime_4819, heq := rfl },
  { C := 125067215, D := 65691648, P := 7986889961, Q := 7602940800, lo := 746750, hi := 1493497, k := 1337663148185, N0 := 997798718275630007759125925126483815, pe := [(5, 1), (7, 1), (13, 1), (11454067, 1), (191457254090655801249340379, 1)], hprime := hprime_4820, heq := rfl },
  { C := 125067215, D := 65691648, P := 44274982379, Q := 42146576640, lo := 746903, hi := 1493802, k := 7413764200955, N0 := 30662272124472670949899075831027197445, pe := [(5, 1), (7, 1), (257, 1), (3408812909891347520833693811120311, 1)], hprime := hprime_4821, heq := rfl },
  { C := 125067215, D := 65691648, P := 199349833993, Q := 189766604160, lo := 746986, hi := 1493968, k := 33377051271865, N0 := 621611866105741999193832436909854891335, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (53, 1), (355356030164521670069333369678039, 1)], hprime := hprime_4822, heq := rfl },
  { C := 125067215, D := 65691648, P := 199343014709, Q := 189760112640, lo := 747149, hi := 1494295, k := 33368615796005, N0 := 621569338922340333517006480472652530395, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (2728395140453176189087665344567533, 1)], hprime := hprime_4823, heq := rfl },
  { C := 125067215, D := 65691648, P := 199339605067, Q := 189756866880, lo := 747231, hi := 1494458, k := 33364398058075, N0 := 621548075876183863376935810197100156325, pe := [(5, 2), (7, 1), (17, 1), (19, 1), (23, 1), (293, 1), (1096038152537971, 1), (1488720014050417, 1)], hprime := hprime_4824, heq := rfl },
  { C := 125067215, D := 65691648, P := 10740958313, Q := 10224614400, lo := 747314, hi := 1494625, k := 1797563054105, N0 := 1804569452255206516349642781449553895, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (208741405697536901833388407339451, 1)], hprime := hprime_4825, heq := rfl },
  { C := 125067215, D := 65691648, P := 199332785783, Q := 189750375360, lo := 747394, hi := 1494785, k := 33355962582215, N0 := 621505550874959648493479085532093020985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (59388968072141390204823610657629529, 1)], hprime := hprime_4826, heq := rfl },
  { C := 125067215, D := 65691648, P := 68224152643, Q := 64944452160, lo := 747499, hi := 1494994, k := 11414900220115, N0 := 72805441505163067570779091544548663085, pe := [(5, 1), (7, 1), (5657, 1), (367713535721422599413010891914183, 1)], hprime := hprime_4827, heq := rfl },
  { C := 125067215, D := 65691648, P := 89951558573, Q := 85627368960, lo := 747701, hi := 1495399, k := 15046138407965, N0 := 126562464870778825069675385608821003235, pe := [(5, 1), (7, 1), (769, 1), (773, 1), (1179535411, 1), (5157272304995838855103, 1)], hprime := hprime_4828, heq := rfl },
  { C := 125067215, D := 65691648, P := 133555195841, Q := 127134873600, lo := 747774, hi := 1495546, k := 22337497932785, N0 := 279003156024952044732502987622372531215, pe := [(5, 1), (7, 1), (23, 1), (346587771459567757431680729965680163, 1)], hprime := hprime_4829, heq := rfl },
  { C := 125067215, D := 65691648, P := 199312327931, Q := 189730900800, lo := 747885, hi := 1495766, k := 33330656154635, N0 := 621377984599996807016585838625852517365, pe := [(5, 1), (7, 1), (23, 1), (771898117515523983871535203261928593, 1)], hprime := hprime_4830, heq := rfl },
  { C := 125067215, D := 65691648, P := 199298689363, Q := 189717917760, lo := 748212, hi := 1496421, k := 33313785202915, N0 := 621292947690613082009887779929009600285, pe := [(5, 1), (7, 1), (23, 1), (80629999, 1), (9572026431542508943954671863, 1)], hprime := hprime_4831, heq := rfl },
  { C := 125067215, D := 65691648, P := 51961482553, Q := 49463568000, lo := 748216, hi := 1496428, k := 8685585328105, N0 := 42232871025015413226949249134001231895, pe := [(5, 1), (7, 1), (424519, 1), (45064049747, 1), (63074702615955272729, 1)], hprime := hprime_4832, heq := rfl },
  { C := 125067215, D := 65691648, P := 133538077111, Q := 127118577600, lo := 748694, hi := 1497386, k := 22307191753735, N0 := 278931636468191296980182946108752950265, pe := [(5, 1), (7, 1), (61, 1), (130647136519059155494230888107144239, 1)], hprime := hprime_4833, heq := rfl },
  { C := 125067215, D := 65691648, P := 20670598499, Q := 19676912640, lo := 749101, hi := 1498200, k := 3451094151155, N0 := 6683341312690061585514925065953759245, pe := [(5, 1), (7, 1), (151, 1), (5303, 1), (244313, 1), (2203661, 1), (442930574549391283, 1)], hprime := hprime_4834, heq := rfl },
  { C := 125067215, D := 65691648, P := 199261183301, Q := 189682214400, lo := 749115, hi := 1498226, k := 33267390085685, N0 := 621059126194747786650295055380375930315, pe := [(5, 1), (7, 1), (23, 1), (7071948487, 1), (109093274864192193578021209, 1)], hprime := hprime_4835, heq := rfl },
  { C := 125067215, D := 65691648, P := 28434963331, Q := 27068025600, lo := 749149, hi := 1498295, k := 4747105084435, N0 := 12647156215741974694047591263694019565, pe := [(5, 1), (7, 1), (17, 1), (2465549069, 1), (8621091747713844938815483, 1)], hprime := hprime_4836, heq := rfl },
  { C := 125067215, D := 65691648, P := 133524382127, Q := 127105540800, lo := 749432, hi := 1498861, k := 22282946810495, N0 := 278874427423614738636345496110577413505, pe := [(5, 1), (7, 1), (17729, 1), (157669, 1), (14255421149, 1), (199953974866558907, 1)], hprime := hprime_4837, heq := rfl },
  { C := 125067215, D := 65691648, P := 14739097831, Q := 14030553600, lo := 749544, hi := 1499085, k := 2459336954935, N0 := 3398046679608376156666283796561669065, pe := [(5, 1), (7, 1), (106853, 1), (1580873242349, 1), (574748077955568547, 1)], hprime := hprime_4838, heq := rfl },
  { C := 125067215, D := 65691648, P := 199237315807, Q := 189659494080, lo := 749690, hi := 1499378, k := 33237865920175, N0 := 620910353610242195660931164275658918225, pe := [(5, 2), (7, 1), (23, 2), (97, 1), (1471, 1), (552793, 1), (85033144422961676690873, 1)], hprime := hprime_4839, heq := rfl },
  { C := 125067215, D := 65691648, P := 68210288411, Q := 64931254080, lo := 750395, hi := 1500787, k := 11368533302315, N0 := 72775853690625692508479937989256700885, pe := [(5, 1), (7, 1), (76032953393, 1), (27347485697403946395523927, 1)], hprime := hprime_4840, heq := rfl },
  { C := 125067215, D := 65691648, P := 199206629029, Q := 189630282240, lo := 750432, hi := 1500861, k := 33199906278805, N0 := 620719100759150131052179799835936895595, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (101, 1), (1839809, 1), (543959957, 1), (85713292728292847, 1)], hprime := hprime_4841, heq := rfl },
  { C := 125067215, D := 65691648, P := 7069413151, Q := 6729569280, lo := 750436, hi := 1500869, k := 1178186802415, N0 := 781725472744177286474429896425216785, pe := [(5, 1), (7, 1), (22335013506976493899269425612149051, 1)], hprime := hprime_4842, heq := rfl },
  { C := 125067215, D := 65691648, P := 15262801573, Q := 14529081600, lo := 750751, hi := 1501498, k := 2542628224405, N0 := 3643812764626293646965647437632127595, pe := [(5, 1), (23, 1), (2356691, 1), (13444837862942034982489716883, 1)], hprime := hprime_4843, heq := rfl },
  { C := 125067215, D := 65691648, P := 133496992159, Q := 127079467200, lo := 750912, hi := 1501822, k := 22234456924015, N0 := 278760026936680394903386818014813347985, pe := [(5, 1), (7, 1), (41, 1), (113, 1), (409, 1), (4203168931182469773191393486443, 1)], hprime := hprime_4844, heq := rfl },
  { C := 125067215, D := 65691648, P := 199179351893, Q := 189604316160, lo := 751092, hi := 1502182, k := 33166164375365, N0 := 620549122956190515947029880418840987835, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (1322245375813, 1), (4450378340302855748849, 1)], hprime := hprime_4845, heq := rfl },
  { C := 125067215, D := 65691648, P := 122085646741, Q := 116216553600, lo := 7512906, hi := 15025809, k := 2032357969285, N0 := 233139699484991022670820616235429294715, pe := [(5, 1), (7, 1), (29399, 1), (163290583483441, 1), (1387568681272973711, 1)], hprime := hprime_4846, heq := rfl },
  { C := 125067215, D := 65691648, P := 199169122967, Q := 189594578880, lo := 751341, hi := 1502678, k := 33153511161575, N0 := 620485387281068649964364048010966892825, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (4057, 1), (3707063, 1), (103700324137, 1), (1864982304683, 1)], hprime := hprime_4847, heq := rfl },
  { C := 125067215, D := 65691648, P := 133486720921, Q := 127069689600, lo := 751469, hi := 1502935, k := 22216273216585, N0 := 278717132804842719206711015007228607415, pe := [(5, 1), (7, 1), (19, 1), (41893, 1), (505075854049231, 1), (19808151627703597, 1)], hprime := hprime_4848, heq := rfl },
  { C := 125067215, D := 65691648, P := 13143430009, Q := 12511593360, lo := 751604, hi := 1503206, k := 2187075459625, N0 := 2702122100524906765653955095951893975, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (1631143, 1), (1166665543, 1), (20751608023116143, 1)], hprime := hprime_4849, heq := rfl },
  { C := 125067215, D := 65691648, P := 199155484399, Q := 189581595840, lo := 751672, hi := 1503340, k := 33136640209855, N0 := 620400411472653547172004478935590292545, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (313, 1), (1871, 1), (2341, 1), (167191, 1), (14924238877, 1), (17330385313, 1)], hprime := hprime_4850, heq := rfl },
  { C := 125067215, D := 65691648, P := 133473025937, Q := 127056652800, lo := 752213, hi := 1504423, k := 22192028273345, N0 := 278659945763039627056268842384786830655, pe := [(5, 1), (7, 1), (2470771679, 1), (3044331949, 1), (1058478116963535223, 1)], hprime := hprime_4851, heq := rfl },
  { C := 125067215, D := 65691648, P := 44264436113, Q := 42136536960, lo := 752217, hi := 1504431, k := 7359632284865, N0 := 30647666116080188503961045179834262335, pe := [(5, 1), (7, 1), (31, 1), (73, 1), (4686142271073869, 1), (82571341368638623, 1)], hprime := hprime_4852, heq := rfl },
  { C := 125067215, D := 65691648, P := 89913664651, Q := 85591296000, lo := 752240, hi := 1504477, k := 14949047099035, N0 := 126455852290581242929409730211718340965, pe := [(5, 1), (7, 1), (47, 1), (76872858535307746461647252408339417, 1)], hprime := hprime_4853, heq := rfl },
  { C := 125067215, D := 65691648, P := 199128207263, Q := 189555629760, lo := 752335, hi := 1504666, k := 33102898306415, N0 := 620230477313242947934239194962398896785, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (35677, 1), (300953, 1), (188483924557, 1), (247697734253, 1)], hprime := hprime_4854, heq := rfl },
  { C := 125067215, D := 65691648, P := 199117978337, Q := 189545892480, lo := 752584, hi := 1505164, k := 33090245092625, N0 := 620166758004451962901842600845988993775, pe := [(5, 2), (7, 1), (23, 1), (359, 1), (251057, 1), (1709526413586394390640264657, 1)], hprime := hprime_4855, heq := rfl },
  { C := 125067215, D := 65691648, P := 6800832743, Q := 6473900160, lo := 752612, hi := 1505221, k := 1130147906615, N0 := 723455334658882865763646082024176585, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (4129, 1), (6287, 1), (93241, 1), (23913283, 1), (1194367621301, 1)], hprime := hprime_4856, heq := rfl },
  { C := 125067215, D := 65691648, P := 199107749411, Q := 189536155200, lo := 752833, hi := 1505663, k := 33077591878835, N0 := 620103041968927154059499854387871929165, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (571, 1), (653, 1), (2585662950917853987032108969, 1)], hprime := hprime_4857, heq := rfl },
  { C := 125067215, D := 65691648, P := 199104339769, Q := 189532909440, lo := 752916, hi := 1505829, k := 33073374140905, N0 := 620081804017811368043175349492564649495, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (587033, 1), (1876669913, 1), (16260513050187533297, 1)], hprime := hprime_4858, heq := rfl },
  { C := 125067215, D := 65691648, P := 7984825187, Q := 7600975200, lo := 753015, hi := 1506028, k := 1326190314995, N0 := 997282871198758660420367690297621005, pe := [(5, 1), (7, 1), (13, 1), (243004187917, 1), (9019723095882425499383, 1)], hprime := hprime_4859, heq := rfl },
  { C := 125067215, D := 65691648, P := 174711760901, Q := 166312742400, lo := 7535570, hi := 15071136, k := 2899676989685, N0 := 477453737859702506235060930683236546315, pe := [(5, 1), (7, 1), (23, 1), (593110233366090069857218547432591983, 1)], hprime := hprime_4860, heq := rfl },
  { C := 125067215, D := 65691648, P := 133442212223, Q := 127027320000, lo := 753893, hi := 1507782, k := 22137477151055, N0 := 278531296371686799256334349425633248945, pe := [(5, 1), (7, 1), (17159, 1), (119927435143, 1), (3867189343203889362571, 1)], hprime := hprime_4861, heq := rfl },
  { C := 125067215, D := 65691648, P := 7194490949, Q := 6848634240, lo := 754094, hi := 1508185, k := 1193215518005, N0 := 809632019097745535208994617122888395, pe := [(5, 1), (7, 1), (31, 1), (11182148802829, 1), (66731773924145552003, 1)], hprime := hprime_4862, heq := rfl },
  { C := 125067215, D := 65691648, P := 199032737287, Q := 189464748480, lo := 754666, hi := 1509330, k := 32984801644375, N0 := 619635891058211717245076169920627962025, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (127759284061, 1), (25637776269467578563563, 1)], hprime := hprime_4863, heq := rfl },
  { C := 125067215, D := 65691648, P := 89892995239, Q := 85571619840, lo := 754741, hi := 1509479, k := 14896088203255, N0 := 126397718908432349911029811291496923145, pe := [(5, 1), (7, 1), (5519, 1), (6679, 1), (17491, 1), (1070987, 1), (5229985868696010091, 1)], hprime := hprime_4864, heq := rfl },
  { C := 125067215, D := 65691648, P := 9453429901, Q := 8998980480, lo := 754902, hi := 1509800, k := 1566186266365, N0 := 1397868600815294791843793309341720835, pe := [(5, 1), (7, 1), (39939102880436994052679808838334881, 1)], hprime := hprime_4865, heq := rfl },
  { C := 125067215, D := 65691648, P := 199022508361, Q := 189455011200, lo := 754917, hi := 1509831, k := 32972148430585, N0 := 619572202299905043319848820614951217415, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (16931, 1), (1310524823, 1), (2668239632557181048987, 1)], hprime := hprime_4866, heq := rfl },
  { C := 125067215, D := 65691648, P := 18654925339, Q := 17758137600, lo := 754927, hi := 1509852, k := 3090527868715, N0 := 5443454083340804095918030964541827285, pe := [(5, 1), (7, 1), (19207, 1), (205820063, 1), (1538843263, 1), (25566123872897, 1)], hprime := hprime_4867, heq := rfl },
  { C := 125067215, D := 65691648, P := 7984136929, Q := 7600320000, lo := 755128, hi := 1510253, k := 1322366037265, N0 := 997110951812492034472780563893162735, pe := [(5, 1), (7, 2), (13, 1), (359, 1), (5443, 1), (22271, 1), (40327967, 1), (178383721401059, 1)], hprime := hprime_4868, heq := rfl },
  { C := 125067215, D := 65691648, P := 199005460151, Q := 189438782400, lo := 755336, hi := 1510668, k := 32951059740935, N0 := 619466061643318756089034011012807395065, pe := [(5, 1), (7, 1), (23, 1), (1283, 1), (16198477, 1), (15556156433, 1), (2380227649590211, 1)], hprime := hprime_4869, heq := rfl },
  { C := 125067215, D := 65691648, P := 133411398509, Q := 126997987200, lo := 755580, hi := 1511158, k := 22082926028765, N0 := 278402676684078150817483480923720243235, pe := [(5, 1), (7, 1), (2861, 1), (3310609, 1), (259098978461, 1), (3241260317553689, 1)], hprime := hprime_4870, heq := rfl },
  { C := 125067215, D := 65691648, P := 198985002299, Q := 189419307840, lo := 755838, hi := 1511674, k := 32925753313355, N0 := 619338704857391190775587014237308549045, pe := [(5, 1), (7, 1), (23, 1), (311, 1), (823, 1), (3005883309648737144533435737473, 1)], hprime := hprime_4871, heq := rfl },
  { C := 125067215, D := 65691648, P := 133404551017, Q := 126991468800, lo := 755957, hi := 1511910, k := 22070803557145, N0 := 278374098565118031077639088775512986855, pe := [(5, 1), (7, 1), (17, 1), (10853, 1), (341421589, 1), (126261538152959285181877, 1)], hprime := hprime_4872, heq := rfl },
  { C := 125067215, D := 65691648, P := 89882660533, Q := 85561781760, lo := 755998, hi := 1511993, k := 14869608755365, N0 := 126368657229384451601718818190588415835, pe := [(5, 1), (7, 1), (13, 1), (167, 1), (97883, 1), (91081362409, 1), (186541177247586313, 1)], hprime := hprime_4873, heq := rfl },
  { C := 125067215, D := 65691648, P := 68182559947, Q := 64904857920, lo := 756259, hi := 1512514, k := 11275799466715, N0 := 72716696101755423730378809149525486885, pe := [(5, 1), (7, 1), (2749, 1), (142097, 1), (5318711639589177529851604787, 1)], hprime := hprime_4874, heq := rfl },
  { C := 125067215, D := 65691648, P := 198964544447, Q := 189399833280, lo := 756342, hi := 1512681, k := 32900446885775, N0 := 619211361164528330222355408094981056625, pe := [(5, 3), (7, 1), (23, 1), (97, 1), (59359, 1), (5343732586650977020004554651, 1)], hprime := hprime_4875, heq := rfl },
  { C := 125067215, D := 65691648, P := 89879215631, Q := 85558502400, lo := 756418, hi := 1512833, k := 14860782272735, N0 := 126358970745557603750449074765722943265, pe := [(5, 1), (7, 1), (29, 1), (5717, 1), (21775685988044920688612404757003, 1)], hprime := hprime_4876, heq := rfl },
  { C := 125067215, D := 65691648, P := 14795904889, Q := 14084611200, lo := 75645994, hi := 151291986, k := 24462401065, N0 := 3424285964314080745674358479829950935, pe := [(5, 1), (23, 1), (36821, 1), (250301, 1), (215511843011, 1), (14991423767599, 1)], hprime := hprime_4877, heq := rfl },
  { C := 125067215, D := 65691648, P := 68179093889, Q := 64901558400, lo := 756998, hi := 1513994, k := 11264207737265, N0 := 72709303094415810259350278507451526735, pe := [(5, 1), (7, 1), (443, 1), (169137173, 1), (97346182741, 1), (284813268617879, 1)], hprime := hprime_4878, heq := rfl },
  { C := 125067215, D := 65691648, P := 198933857669, Q := 189370621440, lo := 757099, hi := 1514195, k := 32862487244405, N0 := 619020370174730360817911856318686105995, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (23, 1), (1531, 1), (39043, 1), (510002394509, 1), (8779764109939, 1)], hprime := hprime_4879, heq := rfl },
  { C := 125067215, D := 65691648, P := 198930448027, Q := 189367375680, lo := 757183, hi := 1514363, k := 32858269506475, N0 := 618999150772122906545225821487038243925, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (41, 1), (37561, 1), (29513128943, 1), (116678251544862671, 1)], hprime := hprime_4880, heq := rfl },
  { C := 125067215, D := 65691648, P := 89872325827, Q := 85551943680, lo := 757260, hi := 1514516, k := 14843129307475, N0 := 126339598891687585425660469329148042925, pe := [(5, 2), (7, 2), (22027, 1), (200671, 1), (1180937, 1), (16568011, 1), (1192521820507, 1)], hprime := hprime_4881, heq := rfl },
  { C := 125067215, D := 65691648, P := 198920219101, Q := 189357638400, lo := 757436, hi := 1514869, k := 32845616292685, N0 := 618935494746477994520536948764289883315, pe := [(5, 1), (7, 1), (23, 1), (621851641, 1), (1236410612976359759392382063, 1)], hprime := hprime_4882, heq := rfl },
  { C := 125067215, D := 65691648, P := 198889532323, Q := 189328426560, lo := 758195, hi := 1516387, k := 32807656651315, N0 := 618744546309140315586793416545801831885, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (199, 1), (1031, 1), (673426093, 1), (427927769284285236817, 1)], hprime := hprime_4883, heq := rfl },
  { C := 125067215, D := 65691648, P := 10733052037, Q := 10217088000, lo := 758288, hi := 1516574, k := 1770244381045, N0 := 1801913756160212051651146968479458955, pe := [(5, 1), (7, 1), (51483250176006058618604199099413113, 1)], hprime := hprime_4884, heq := rfl },
  { C := 125067215, D := 65691648, P := 198879303397, Q := 189318689280, lo := 758449, hi := 1516895, k := 32795003437525, N0 := 618680903376560108322319934456224824875, pe := [(5, 3), (7, 1), (23, 1), (79, 1), (101, 1), (167, 1), (12073, 1), (38847406319, 1), (49191340442149, 1)], hprime := hprime_4885, heq := rfl },
  { C := 125067215, D := 65691648, P := 133353194827, Q := 126942580800, lo := 758791, hi := 1517580, k := 21979885019995, N0 := 278159809428810748689771112087392804005, pe := [(5, 1), (7, 1), (249949451, 1), (3792534209, 1), (8383872050326885477, 1)], hprime := hprime_4886, heq := rfl },
  { C := 125067215, D := 65691648, P := 198848616619, Q := 189289477440, lo := 759211, hi := 1518418, k := 32757043796155, N0 := 618489994218416543669222574137250834245, pe := [(5, 1), (7, 1), (23, 1), (125445025361, 1), (6124679313612562138751569, 1)], hprime := hprime_4887, heq := rfl },
  { C := 125067215, D := 65691648, P := 10616643197, Q := 10106275200, lo := 759278, hi := 1518553, k := 1748761572845, N0 := 1763039221254356329907235787375643155, pe := [(5, 1), (7, 1), (9721, 1), (69289032343, 1), (74785687453323567311, 1)], hprime := hprime_4888, heq := rfl },
  { C := 125067215, D := 65691648, P := 133342923589, Q := 126932803200, lo := 759361, hi := 1518719, k := 21961701312565, N0 := 278116961502797351999225391568848959435, pe := [(5, 1), (7, 1), (109, 1), (72900907340182792136101020070471549, 1)], hprime := hprime_4889, heq := rfl },
  { C := 125067215, D := 65691648, P := 7982760413, Q := 7599009600, lo := 759390, hi := 1518777, k := 1314717481805, N0 := 996767157498994517325604738891990195, pe := [(5, 1), (7, 1), (13, 1), (2190697049448339598517812612949429, 1)], hprime := hprime_4890, heq := rfl },
  { C := 125067215, D := 65691648, P := 51930034159, Q := 49433630400, lo := 759792, hi := 1519580, k := 8548076801215, N0 := 42181764847832688350353403876520702785, pe := [(5, 1), (7, 1), (53, 1), (257, 1), (1373563, 1), (64416796823942477448268237, 1)], hprime := hprime_4891, heq := rfl },
  { C := 125067215, D := 65691648, P := 89848211513, Q := 85528988160, lo := 760221, hi := 1520439, k := 14781343929065, N0 := 126271809097871133755284605139274362135, pe := [(5, 1), (7, 3), (1116461195546089, 1), (65947546872853485701, 1)], hprime := hprime_4892, heq := rfl },
  { C := 125067215, D := 65691648, P := 198770194853, Q := 189214824960, lo := 761165, hi := 1522327, k := 32660035823765, N0 := 618002249098933304882397757572291139435, pe := [(5, 1), (7, 1), (23, 1), (767704657265755658239003425555641167, 1)], hprime := hprime_4893, heq := rfl },
  { C := 125067215, D := 65691648, P := 198746327359, Q := 189192104640, lo := 761762, hi := 1523522, k := 32630511658255, N0 := 617853843120239447179064804196372028145, pe := [(5, 1), (7, 1), (23, 1), (7869023, 1), (97536924471147156408149899843, 1)], hprime := hprime_4894, heq := rfl },
  { C := 125067215, D := 65691648, P := 133298414891, Q := 126890433600, lo := 761841, hi := 1523679, k := 21882905247035, N0 := 277931325294879974408745750106430816965, pe := [(5, 1), (7, 1), (211, 1), (37634573499645223345801726486991309, 1)], hprime := hprime_4895, heq := rfl },
  { C := 125067215, D := 65691648, P := 133291567399, Q := 126883915200, lo := 762224, hi := 1524445, k := 21870782775415, N0 := 277902771378970667481636163071530696585, pe := [(5, 1), (7, 1), (19, 1), (29, 1), (89, 1), (10607, 1), (24133, 1), (10865711, 1), (58213162898025769, 1)], hprime := hprime_4896, heq := rfl },
  { C := 125067215, D := 65691648, P := 89830987003, Q := 85512591360, lo := 762351, hi := 1524700, k := 14737211515915, N0 := 126223398954410442053953516278067895285, pe := [(5, 1), (7, 1), (41, 1), (36263, 1), (2425628237119249932888727181497, 1)], hprime := hprime_4897, heq := rfl },
  { C := 125067215, D := 65691648, P := 13136667743, Q := 12505155936, lo := 762446, hi := 1524888, k := 2154868299311, N0 := 2699342292907265673119070581413587409, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (71, 1), (1068517060619576468497813788659, 1)], hprime := hprime_4898, heq := rfl },
  { C := 125067215, D := 65691648, P := 15255147529, Q := 14521795200, lo := 762758, hi := 1525513, k := 2501346817465, N0 := 3640158980302794816244324927044094535, pe := [(5, 1), (23, 1), (29, 1), (8805781, 1), (123952883125219535379151741, 1)], hprime := hprime_4899, heq := rfl },
  { C := 125067215, D := 65691648, P := 28424163193, Q := 27057744000, lo := 762897, hi := 1525790, k := 4659790206505, N0 := 12637550476999161279619454564908673495, pe := [(5, 1), (7, 1), (17, 2), (1531, 1), (3253, 1), (6298790677453, 1), (39827274389047, 1)], hprime := hprime_4900, heq := rfl },
  { C := 125067215, D := 65691648, P := 198695182729, Q := 189143418240, lo := 763046, hi := 1526089, k := 32567245589305, N0 := 617535890318632506061005206411914065095, pe := [(5, 1), (7, 1), (23, 1), (8870535239, 1), (86480162574140624702665261, 1)], hprime := hprime_4901, heq := rfl },
  { C := 125067215, D := 65691648, P := 44243343581, Q := 42116457600, lo := 763084, hi := 1526165, k := 7251368452685, N0 := 30618464538164853545341297413121531315, pe := [(5, 1), (7, 1), (2357, 1), (371155397759438190742969845604237, 1)], hprime := hprime_4902, heq := rfl },
  { C := 125067215, D := 65691648, P := 8482774991, Q := 8074987200, lo := 763307, hi := 1526612, k := 1389897791135, N0 := 1125546447958775010794959738623936865, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (2351, 1), (225051383, 1), (61456068025538219647, 1)], hprime := hprime_4903, heq := rfl },
  { C := 125067215, D := 65691648, P := 198678134519, Q := 189127189440, lo := 763475, hi := 1526947, k := 32546156899655, N0 := 617429924236242282299728938585388290745, pe := [(5, 1), (7, 1), (23, 1), (1875674280209489, 1), (408916250969620964981, 1)], hprime := hprime_4904, heq := rfl },
  { C := 125067215, D := 65691648, P := 198674724877, Q := 189123943680, lo := 763561, hi := 1527118, k := 32541939161725, N0 := 617408732110852962944158300906180748675, pe := [(5, 2), (7, 1), (23, 1), (7487, 1), (20487975666670359901482513405221, 1)], hprime := hprime_4905, heq := rfl },
  { C := 125067215, D := 65691648, P := 133267601177, Q := 126861100800, lo := 763568, hi := 1527134, k := 21828354124745, N0 := 277802844224744162988285129071640499255, pe := [(5, 1), (7, 1), (37, 1), (214519570829918272577826354495475289, 1)], hprime := hprime_4906, heq := rfl },
  { C := 125067215, D := 65691648, P := 89820652297, Q := 85502753280, lo := 763636, hi := 1527268, k := 14710732068025, N0 := 126194357323468736544158388613968194375, pe := [(5, 4), (7, 1), (181, 1), (62673311993, 1), (2542732407623052938581, 1)], hprime := hprime_4907, heq := rfl },
  { C := 125067215, D := 65691648, P := 68147899367, Q := 64871862720, lo := 763725, hi := 1527448, k := 11159882172215, N0 := 72642782941050990282434607357710301385, pe := [(5, 1), (7, 1), (26396563777, 1), (28849506667, 1), (2725452659421929, 1)], hprime := hprime_4908, heq := rfl },
  { C := 125067215, D := 65691648, P := 198667905593, Q := 189117452160, lo := 763732, hi := 1527462, k := 32533503685865, N0 := 617366348951163049629701641433863277335, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (227, 1), (11504900983, 1), (22588894568114422275659, 1)], hprime := hprime_4909, heq := rfl },
  { C := 125067215, D := 65691648, P := 51919551361, Q := 49423651200, lo := 763734, hi := 1527464, k := 8502240625585, N0 := 42164736331132869505357465526868622415, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (149, 1), (1187047, 1), (916846862219171149031387, 1)], hprime := hprime_4910, heq := rfl },
  { C := 125067215, D := 65691648, P := 198664495951, Q := 189114206400, lo := 763818, hi := 1527634, k := 32529285947935, N0 := 617345157916862455670815619640753348065, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (71, 1), (17351, 1), (14477075912765310929468205911, 1)], hprime := hprime_4911, heq := rfl },
  { C := 125067215, D := 65691648, P := 10729098899, Q := 10213324800, lo := 763903, hi := 1527804, k := 1756585044515, N0 := 1800586641450667913803584401875883485, pe := [(5, 1), (7, 1), (23, 1), (521, 1), (4293193074595362272275209885137, 1)], hprime := hprime_4912, heq := rfl },
  { C := 125067215, D := 65691648, P := 174677664481, Q := 166280284800, lo := 7645304, hi := 15290605, k := 2857499610385, N0 := 477267397180976237950174003449693221615, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (811, 1), (1069, 1), (5220306862571129301737126767, 1)], hprime := hprime_4913, heq := rfl },
  { C := 125067215, D := 65691648, P := 133250482447, Q := 126844804800, lo := 764532, hi := 1529060, k := 21798047945695, N0 := 277731478687397678589732029188157238305, pe := [(5, 1), (7, 1), (31, 1), (255973713075942560912195418606596533, 1)], hprime := hprime_4914, heq := rfl },
  { C := 125067215, D := 65691648, P := 24954558037, Q := 23754931200, lo := 764565, hi := 1529126, k := 4082065778245, N0 := 9740635483793567367997018313105037755, pe := [(5, 1), (7, 1), (13, 1), (151, 1), (1540709, 1), (14473159, 1), (6357919058854326281, 1)], hprime := hprime_4915, heq := rfl },
  { C := 125067215, D := 65691648, P := 198623580247, Q := 189075257280, lo := 764851, hi := 1529699, k := 32478673092775, N0 := 617090893873562188477983371161972129625, pe := [(5, 3), (7, 1), (13, 1), (23, 1), (51968110485287, 1), (45387155955390289207, 1)], hprime := hprime_4916, heq := rfl },
  { C := 125067215, D := 65691648, P := 44239828159, Q := 42113111040, lo := 764927, hi := 1529850, k := 7233324480655, N0 := 30613598961699101599141602317738149745, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1269483680767120116074708783650763, 1)], hprime := hprime_4917, heq := rfl },
  { C := 125067215, D := 65691648, P := 22807206407, Q := 21710808000, lo := 765425, hi := 1530847, k := 3726609521495, N0 := 8136389140573092104179493884818318505, pe := [(5, 1), (7, 1), (740222759, 1), (314051761220207501045718277, 1)], hprime := hprime_4918, heq := rfl },
  { C := 125067215, D := 65691648, P := 32126896891, Q := 30582478080, lo := 765448, hi := 1530894, k := 5249248623115, N0 := 16144518032800289649512448032114116085, pe := [(5, 1), (7, 1), (23, 1), (1061, 2), (17815517258805457742234993657, 1)], hprime := hprime_4919, heq := rfl },
  { C := 125067215, D := 65691648, P := 10727969431, Q := 10212249600, lo := 765524, hi := 1531044, k := 1752682376935, N0 := 1800207555615853641092242281607287065, pe := [(5, 1), (7, 1), (2850980532467, 1), (18040986602078715633377, 1)], hprime := hprime_4920, heq := rfl },
  { C := 125067215, D := 65691648, P := 198596303111, Q := 189049291200, lo := 765541, hi := 1531080, k := 32444931189335, N0 := 616921413607061354261018295805387658665, pe := [(5, 1), (7, 1), (23, 1), (32917, 1), (9938030129, 1), (2342682364080284308721, 1)], hprime := hprime_4921, heq := rfl },
  { C := 125067215, D := 65691648, P := 198582664543, Q := 189036308160, lo := 765887, hi := 1531771, k := 32428060237615, N0 := 616836682202520740326012685215876325585, pe := [(5, 1), (7, 1), (23, 1), (2971, 1), (6199, 1), (209821, 1), (198290118126856683325733, 1)], hprime := hprime_4922, heq := rfl },
  { C := 125067215, D := 65691648, P := 68137501193, Q := 64861964160, lo := 765996, hi := 1531988, k := 11125106983865, N0 := 72620616321672730795065825492699659335, pe := [(5, 1), (7, 1), (9502651, 1), (218346938348866259365986623831, 1)], hprime := hprime_4923, heq := rfl },
  { C := 125067215, D := 65691648, P := 10727404697, Q := 10211712000, lo := 766337, hi := 1532670, k := 1750731043145, N0 := 1800018027664527180134564799837916855, pe := [(5, 1), (7, 1), (63743, 1), (70977107, 1), (11367318206291268349553, 1)], hprime := hprime_4924, heq := rfl },
  { C := 125067215, D := 65691648, P := 198562206691, Q := 189016833600, lo := 766406, hi := 1532809, k := 32402753810035, N0 := 616709596006597073390350428192585453965, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (227, 1), (177625522148580723996454580674801, 1)], hprime := hprime_4925, heq := rfl },
  { C := 125067215, D := 65691648, P := 1177148417, Q := 1120560000, lo := 766747, hi := 1533490, k := 192009911345, N0 := 21674544053811800119418511042888655, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (88817, 1), (18405559981, 1), (531309108411233, 1)], hprime := hprime_4926, heq := rfl },
  { C := 125067215, D := 65691648, P := 198545158481, Q := 189000604800, lo := 766839, hi := 1533676, k := 32381665120385, N0 := 616603700844974000413574192962404511615, pe := [(5, 1), (7, 1), (23, 1), (39983, 1), (19157325119230766256204669374621, 1)], hprime := hprime_4927, heq := rfl },
  { C := 125067215, D := 65691648, P := 133205973749, Q := 126802435200, lo := 767049, hi := 1534095, k := 21719251880165, N0 := 277545971195705078230614760373781591835, pe := [(5, 1), (7, 1), (19114662934025377, 1), (414858735342391756553, 1)], hprime := hprime_4928, heq := rfl },
  { C := 125067215, D := 65691648, P := 13133769629, Q := 12502397040, lo := 767192, hi := 1534380, k := 2141065230605, N0 := 2698151384723964841820880767931991795, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (4051, 1), (4644301517, 1), (10479458949356076721, 1)], hprime := hprime_4929, heq := rfl },
  { C := 125067215, D := 65691648, P := 198521290987, Q := 188977884480, lo := 767447, hi := 1534891, k := 32352140954875, N0 := 616455462893943853799672086045517771525, pe := [(5, 2), (7, 1), (23, 1), (13537, 1), (11313927513026296986812258026573, 1)], hprime := hprime_4930, heq := rfl },
  { C := 125067215, D := 65691648, P := 68130569077, Q := 64855365120, lo := 767517, hi := 1535031, k := 11101923524965, N0 := 72605840454608524610413426985906388635, pe := [(5, 1), (7, 1), (13, 1), (3313, 1), (48165794061096993601903541483869, 1)], hprime := hprime_4931, heq := rfl },
  { C := 125067215, D := 65691648, P := 20663200951, Q := 19669870080, lo := 767519, hi := 1535035, k := 3367075262215, N0 := 6678558315964524508294894127789428985, pe := [(5, 1), (7, 1), (19, 1), (181, 1), (1201, 1), (18248266747, 1), (2531732835440747287, 1)], hprime := hprime_4932, heq := rfl },
  { C := 125067215, D := 65691648, P := 198514471703, Q := 188971392960, lo := 767621, hi := 1535239, k := 32343705479015, N0 := 616413112466915702385753903156128684185, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (9783862376069, 1), (1102319028454036386583, 1)], hprime := hprime_4933, heq := rfl },
  { C := 125067215, D := 65691648, P := 50161935563, Q := 47750472000, lo := 7678450, hi := 15356897, k := 817041844955, N0 := 39358232475382611396155437542469195045, pe := [(5, 1), (7, 1), (101, 1), (211, 1), (577, 1), (240479, 1), (4635496487, 1), (82037890868977, 1)], hprime := hprime_4934, heq := rfl },
  { C := 125067215, D := 65691648, P := 12993748987, Q := 12369107520, lo := 767879, hi := 1535755, k := 2116342824715, N0 := 2640927441908235061289828042327408885, pe := [(5, 1), (7, 1), (17, 1), (59, 1), (617, 1), (2243, 1), (54359199717279915908338927, 1)], hprime := hprime_4935, heq := rfl },
  { C := 125067215, D := 65691648, P := 198504242777, Q := 188961655680, lo := 767882, hi := 1535760, k := 32331052265225, N0 := 616349589554095288756588168537289085175, pe := [(5, 2), (7, 1), (23, 1), (153130332808470879194183395909885487, 1)], hprime := hprime_4936, heq := rfl },
  { C := 125067215, D := 65691648, P := 89786203277, Q := 85469959680, lo := 767951, hi := 1535898, k := 14622467241725, N0 := 126097576018976061362777060352016828675, pe := [(5, 2), (7, 1), (601, 1), (70841, 1), (8683637, 1), (354849809, 1), (5492414412857, 1)], hprime := hprime_4937, heq := rfl },
  { C := 125067215, D := 65691648, P := 10726275229, Q := 10210636800, lo := 767968, hi := 1535933, k := 1746828375565, N0 := 1799639001694035609015196993029032435, pe := [(5, 1), (7, 2), (13, 1), (337, 1), (43651, 1), (5654921, 1), (6792432315658013513, 1)], hprime := hprime_4938, heq := rfl },
  { C := 125067215, D := 65691648, P := 7980007381, Q := 7596388800, lo := 768065, hi := 1536127, k := 1299420370885, N0 := 996079746708142422023246800120621115, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (241, 1), (409, 1), (1306451948859599645357183861, 1)], hprime := hprime_4939, heq := rfl },
  { C := 125067215, D := 65691648, P := 133185431273, Q := 126782880000, lo := 768217, hi := 1536431, k := 21682884465305, N0 := 277460373256020209410132303658709134695, pe := [(5, 1), (7, 1), (179, 1), (337, 1), (5503, 1), (614874108593, 1), (38838663006424481, 1)], hprime := hprime_4940, heq := rfl },
  { C := 125067215, D := 65691648, P := 198480375283, Q := 188938935360, lo := 768491, hi := 1536979, k := 32301528099715, N0 := 616201382153549453249855306431135503485, pe := [(5, 1), (7, 1), (23, 1), (7351, 1), (252899, 1), (15787787, 1), (26080264668913700879, 1)], hprime := hprime_4941, heq := rfl },
  { C := 125067215, D := 65691648, P := 133178583781, Q := 126776361600, lo := 768607, hi := 1537212, k := 21670761993685, N0 := 277431843543161715295757521737116150315, pe := [(5, 1), (7, 1), (18367, 1), (27611, 1), (16482659, 1), (1829128013, 1), (518437641971, 1)], hprime := hprime_4942, heq := rfl },
  { C := 125067215, D := 65691648, P := 15251320507, Q := 14518152000, lo := 768912, hi := 1537820, k := 2480706113995, N0 := 3638332775445025158214136906214846005, pe := [(5, 1), (23, 1), (31637676308217610071427277445346487, 1)], hprime := hprime_4943, heq := rfl },
  { C := 125067215, D := 65691648, P := 198459917431, Q := 188919460800, lo := 769014, hi := 1538026, k := 32276221672135, N0 := 616074361422949310115270002573701399865, pe := [(5, 1), (7, 1), (23, 1), (41444308283392697, 1), (18465979948553377069, 1)], hprime := hprime_4944, heq := rfl },
  { C := 125067215, D := 65691648, P := 32123325053, Q := 30579077760, lo := 769087, hi := 1538172, k := 5223830659565, N0 := 16140928268105244001387198916714159635, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (441180919, 1), (2673418719617467151611409, 1)], hprime := hprime_4945, heq := rfl },
  { C := 125067215, D := 65691648, P := 89775868571, Q := 85460121600, lo := 769255, hi := 1538507, k := 14595987793835, N0 := 126068548867222161763743391058945710165, pe := [(5, 1), (7, 2), (83, 1), (197, 1), (17739899, 1), (1773965657689185516088333, 1)], hprime := hprime_4946, heq := rfl },
  { C := 125067215, D := 65691648, P := 7454685067, Q := 7096320000, lo := 769867, hi := 1539730, k := 1211038941595, N0 := 869252851322196763158858112762658405, pe := [(5, 1), (7, 1), (25047650274601, 1), (991541940253251555583, 1)], hprime := hprime_4947, heq := rfl },
  { C := 125067215, D := 65691648, P := 133154617559, Q := 126753547200, lo := 769977, hi := 1539950, k := 21628333343015, N0 := 277332001099613055646978305633800928985, pe := [(5, 1), (7, 1), (16383803, 1), (15007849697597, 1), (32225432295728381, 1)], hprime := hprime_4948, heq := rfl },
  { C := 125067215, D := 65691648, P := 198419001727, Q := 188880511680, lo := 770063, hi := 1540124, k := 32225608816975, N0 := 615820359240943138126745566758347253425, pe := [(5, 2), (7, 1), (23, 1), (233, 1), (1637, 1), (9719, 1), (41272613970436231435824683, 1)], hprime := hprime_4949, heq := rfl },
  { C := 125067215, D := 65691648, P := 174660616271, Q := 166264056000, lo := 7701395, hi := 15402787, k := 2836410920735, N0 := 477174240480222171266288238409141719265, pe := [(5, 1), (7, 1), (23, 1), (1553, 1), (4567665499, 1), (83563257755738808741959, 1)], hprime := hprime_4950, heq := rfl },
  { C := 125067215, D := 65691648, P := 198408772801, Q := 188870774400, lo := 770326, hi := 1540649, k := 32212955603185, N0 := 615756866878607035604749076950240812815, pe := [(5, 1), (7, 1), (23, 1), (12391, 1), (1511126975399, 1), (40851317549817821587, 1)], hprime := hprime_4951, heq := rfl },
  { C := 125067215, D := 65691648, P := 44229281893, Q := 42103071360, lo := 770511, hi := 1541018, k := 7179192564565, N0 := 30599004552050652412377253372848702635, pe := [(5, 1), (7, 1), (23, 2), (1385569, 1), (1192766474465345529809808361, 1)], hprime := hprime_4952, heq := rfl },
  { C := 125067215, D := 65691648, P := 198391724591, Q := 188854545600, lo := 770765, hi := 1541526, k := 32191866913535, N0 := 615651053548638367379319033177380830465, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (29071250005621, 1), (559728193335597348599, 1)], hprime := hprime_4953, heq := rfl },
  { C := 125067215, D := 65691648, P := 133137498829, Q := 126737251200, lo := 770958, hi := 1541913, k := 21598027163965, N0 := 277260696069893603280262218533585508035, pe := [(5, 1), (7, 1), (163, 1), (871144776289, 1), (55788196725479838165643, 1)], hprime := hprime_4954, heq := rfl },
  { C := 125067215, D := 65691648, P := 15250044833, Q := 14516937600, lo := 770986, hi := 1541968, k := 2473825879505, N0 := 3637724142315247088104885082155432495, pe := [(5, 1), (23, 1), (3955013, 1), (376328203, 1), (3962172517, 1), (5363939351, 1)], hprime := hprime_4955, heq := rfl },
  { C := 125067215, D := 65691648, P := 198371266739, Q := 188835071040, lo := 771291, hi := 1542580, k := 32166560485955, N0 := 615524089554651944872333755397022592445, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (43, 1), (3613, 1), (574451167, 1), (208966074371023624913, 1)], hprime := hprime_4956, heq := rfl },
  { C := 125067215, D := 65691648, P := 198357628171, Q := 188822088000, lo := 771643, hi := 1543283, k := 32149689534235, N0 := 615439454165919165845574342784101185765, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (307, 1), (6024541387, 1), (2445909487153321227113, 1)], hprime := hprime_4957, heq := rfl },
  { C := 125067215, D := 65691648, P := 198340579961, Q := 188805859200, lo := 772083, hi := 1544163, k := 32128600844585, N0 := 615333668113168632537259696163681523415, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (79, 1), (293, 1), (383171, 1), (1460748477032580959550641, 1)], hprime := hprime_4958, heq := rfl },
  { C := 125067215, D := 65691648, P := 68109772729, Q := 64835568000, lo := 772120, hi := 1544237, k := 11032373148265, N0 := 72561521873518146729704820600952931735, pe := [(5, 1), (7, 1), (225637, 1), (763223, 1), (189959857, 1), (63374528049801503, 1)], hprime := hprime_4959, heq := rfl },
  { C := 125067215, D := 65691648, P := 133116956353, Q := 126717696000, lo := 772139, hi := 1544275, k := 21561659749105, N0 := 277175142135755666846570316569980570895, pe := [(5, 1), (7, 1), (47, 1), (211, 1), (160247261, 1), (4983280186211790255469981, 1)], hprime := hprime_4960, heq := rfl },
  { C := 125067215, D := 65691648, P := 28416963101, Q := 27050889600, lo := 772351, hi := 1544700, k := 4601580287885, N0 := 12631148678531820935228887294899456115, pe := [(5, 1), (7, 1), (17, 1), (21228821308456841907947709739326817, 1)], hprime := hprime_4961, heq := rfl },
  { C := 125067215, D := 65691648, P := 198320122109, Q := 188786384640, lo := 772612, hi := 1545221, k := 32103294417005, N0 := 615206736851843971930812894966251669395, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (1201, 1), (195617197, 1), (206656144397, 1), (425427066083, 1)], hprime := hprime_4962, heq := rfl },
  { C := 125067215, D := 65691648, P := 6734376157, Q := 6410638080, lo := 772924, hi := 1545845, k := 1089695118925, N0 := 709385425620596120195452105324759475, pe := [(5, 2), (7, 1), (17093674792461989, 1), (237142162394118073, 1)], hprime := hprime_4963, heq := rfl },
  { C := 125067215, D := 65691648, P := 89744864453, Q := 85430607360, lo := 773198, hi := 1546392, k := 14516549450165, N0 := 125981487460066655766158248616541161035, pe := [(5, 1), (7, 1), (70111728619, 1), (3472547972837, 1), (14784265677967, 1)], hprime := hprime_4964, heq := rfl },
  { C := 125067215, D := 65691648, P := 24369196199, Q := 23197708800, lo := 773278, hi := 1546553, k := 3941394689015, N0 := 9289020660112804594380306156558078985, pe := [(5, 1), (7, 1), (43, 1), (119131, 1), (12547194643, 1), (4129162802632431209, 1)], hprime := hprime_4965, heq := rfl },
  { C := 125067215, D := 65691648, P := 133092990131, Q := 126694881600, lo := 773522, hi := 1547041, k := 21519231098435, N0 := 277075345898031286203921182955706245565, pe := [(5, 1), (7, 1), (29, 1), (272980636352740183452139096508084971, 1)], hprime := hprime_4966, heq := rfl },
  { C := 125067215, D := 65691648, P := 133086142639, Q := 126688363200, lo := 773918, hi := 1547834, k := 21507108626815, N0 := 277046835987668911663602150672273645185, pe := [(5, 1), (7, 1), (197, 1), (1093, 1), (24121, 1), (215809981, 1), (7062068520350122871, 1)], hprime := hprime_4967, heq := rfl },
  { C := 125067215, D := 65691648, P := 6707310581, Q := 6384873600, lo := 774143, hi := 1548284, k := 1083605683685, N0 := 703694817577478104995397497617740315, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (13127, 1), (3917184845295404393560670137, 1)], hprime := hprime_4968, heq := rfl },
  { C := 125067215, D := 65691648, P := 198258748553, Q := 188727960960, lo := 774204, hi := 1548405, k := 32027375134265, N0 := 614826021626258218672764835172990228935, pe := [(5, 1), (7, 1), (23, 1), (31139, 1), (24527410420247829604454992737353, 1)], hprime := hprime_4969, heq := rfl },
  { C := 125067215, D := 65691648, P := 65125496791, Q := 61994681280, lo := 7743238, hi := 15486473, k := 1051894091815, N0 := 66342084425826701083843928047915495385, pe := [(5, 1), (7, 1), (1895488126452191459538397944226157011, 1)], hprime := hprime_4970, heq := rfl },
  { C := 125067215, D := 65691648, P := 198234881059, Q := 188705240640, lo := 774825, hi := 1549647, k := 31997850968755, N0 := 614677997528618249809047441931235597645, pe := [(5, 1), (7, 1), (23, 1), (472160033, 1), (4206276127, 1), (384472060971532279, 1)], hprime := hprime_4971, heq := rfl },
  { C := 125067215, D := 65691648, P := 198224652133, Q := 188695503360, lo := 775091, hi := 1550180, k := 31985197754965, N0 := 614614564085073318708020209972400248235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (233, 1), (36899, 1), (181517480087, 1), (16513164908369, 1)], hprime := hprime_4972, heq := rfl },
  { C := 125067215, D := 65691648, P := 133065600163, Q := 126668808000, lo := 775110, hi := 1550216, k := 21470741211955, N0 := 276961315057691174520003164772269348045, pe := [(5, 1), (7, 1), (55889, 1), (141587439929498610521366670554783, 1)], hprime := hprime_4973, heq := rfl },
  { C := 125067215, D := 65691648, P := 84611960473, Q := 80544360960, lo := 7752003, hi := 15504003, k := 1365090331465, N0 := 111982595661198437338919960622502679735, pe := [(5, 1), (7, 1), (229, 1), (3121, 1), (4476650963087212011718653950569, 1)], hprime := hprime_4974, heq := rfl },
  { C := 125067215, D := 65691648, P := 68095908497, Q := 64822369920, lo := 775221, hi := 1550439, k := 10986006230465, N0 := 72531983669543095370272907290505923135, pe := [(5, 1), (7, 2), (19, 1), (15581521733521610176213299095704817, 1)], hprime := hprime_4975, heq := rfl },
  { C := 125067215, D := 65691648, P := 198217832849, Q := 188689011840, lo := 775269, hi := 1550535, k := 31976762279105, N0 := 614572276941191240301809748476672703295, pe := [(5, 1), (7, 1), (23, 2), (347, 1), (95657664739655943782914507121599, 1)], hprime := hprime_4976, heq := rfl },
  { C := 125067215, D := 65691648, P := 198197374997, Q := 188669537280, lo := 775803, hi := 1551603, k := 31951455851525, N0 := 614445424238254808256655291078270970875, pe := [(5, 3), (7, 1), (23, 1), (30531449651590301031386598314448247, 1)], hprime := hprime_4977, heq := rfl },
  { C := 125067215, D := 65691648, P := 133051905179, Q := 126655771200, lo := 775906, hi := 1551809, k := 21446496268715, N0 := 276904308438630505155402266630844403285, pe := [(5, 1), (7, 1), (40357, 1), (6556354099, 1), (29900633711332844796857, 1)], hprime := hprime_4978, heq := rfl },
  { C := 125067215, D := 65691648, P := 10720627889, Q := 10205260800, lo := 776235, hi := 1552466, k := 1727315037665, N0 := 1797744470484804769338101093581730335, pe := [(5, 1), (7, 1), (41, 1), (878159, 1), (1426602247571680630532676899, 1)], hprime := hprime_4979, heq := rfl },
  { C := 125067215, D := 65691648, P := 133045057687, Q := 126649252800, lo := 776305, hi := 1552607, k := 21434373797095, N0 := 276875807329377517092441345297705306905, pe := [(5, 1), (7, 1), (307, 1), (1901, 1), (953664604279, 1), (14213492652293242211, 1)], hprime := hprime_4980, heq := rfl },
  { C := 125067215, D := 65691648, P := 198173507503, Q := 188646816960, lo := 776427, hi := 1552851, k := 31921931686015, N0 := 614297445966341306053691765052616077185, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (101, 1), (757, 1), (342187, 1), (407238511, 1), (3769637837135707, 1)], hprime := hprime_4981, heq := rfl },
  { C := 125067215, D := 65691648, P := 198166688219, Q := 188640325440, lo := 776606, hi := 1553208, k := 31913496210155, N0 := 614255169733346481614327462417864660245, pe := [(5, 1), (7, 1), (23, 1), (4729, 1), (1102411, 1), (146365960777891336835787211, 1)], hprime := hprime_4982, heq := rfl },
  { C := 125067215, D := 65691648, P := 20287544437, Q := 19312272000, lo := 776724, hi := 1553445, k := 3266684179045, N0 := 6437933486717463353616872768428780955, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (72921541061, 1), (6451279316495419621763, 1)], hprime := hprime_4983, heq := rfl },
  { C := 125067215, D := 65691648, P := 13127973401, Q := 12496879248, lo := 776870, hi := 1553736, k := 2113459093193, N0 := 2695770356646744811414670387917193527, pe := [(7, 1), (17, 1), (23, 1), (29, 1), (1183821497, 1), (28689559228976312361067, 1)], hprime := hprime_4984, heq := rfl },
  { C := 125067215, D := 65691648, P := 133034786449, Q := 126639475200, lo := 776904, hi := 1553805, k := 21416190089665, N0 := 276833058415844718272174372969963382335, pe := [(5, 1), (7, 1), (5576783, 1), (1418293656887567711001508386107, 1)], hprime := hprime_4985, heq := rfl },
  { C := 125067215, D := 65691648, P := 6795199657, Q := 6468537600, lo := 777036, hi := 1554069, k := 1093717984345, N0 := 722257334038361704860203580076063655, pe := [(5, 1), (7, 1), (20635923829667477281720102287887533, 1)], hprime := hprime_4986, heq := rfl },
  { C := 125067215, D := 65691648, P := 20659502177, Q := 19666348800, lo := 777077, hi := 1554151, k := 3325065817745, N0 := 6676167459643465961685937323214246255, pe := [(5, 1), (7, 1), (97, 1), (400849, 1), (1618931, 1), (3030248879545064601751, 1)], hprime := hprime_4987, heq := rfl },
  { C := 125067215, D := 65691648, P := 133031362703, Q := 126636216000, lo := 777104, hi := 1554205, k := 21410128853855, N0 := 276818809511426234205198558106573866145, pe := [(5, 1), (7, 1), (19, 1), (416268886483347720609321140009885513, 1)], hprime := hprime_4988, heq := rfl },
  { C := 125067215, D := 65691648, P := 15063038503, Q := 14338920960, lo := 777891, hi := 1555778, k := 2421800305015, N0 := 3549054666245625553979425914713538185, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (233, 1), (1079900338584352961001996344009, 1)], hprime := hprime_4989, heq := rfl },
  { C := 125067215, D := 65691648, P := 10719498421, Q := 10204185600, lo := 777910, hi := 1555818, k := 1723412370085, N0 := 1797365683971604004586630540611693915, pe := [(5, 1), (7, 1), (19, 2), (37, 1), (30109, 1), (45827008049, 1), (2786388312015137, 1)], hprime := hprime_4990, heq := rfl },
  { C := 125067215, D := 65691648, P := 89706970531, Q := 85394534400, lo := 778075, hi := 1556147, k := 14419458141235, N0 := 125875119912278096731086504113768354765, pe := [(5, 1), (7, 1), (101, 1), (1613, 1), (42491, 1), (610152746963, 1), (851492033028751, 1)], hprime := hprime_4991, heq := rfl },
  { C := 125067215, D := 65691648, P := 174636748777, Q := 166241335680, lo := 7781339, hi := 15562674, k := 2806886755225, N0 := 477043836374408633462432789757736195175, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (359, 1), (4178985501036075333635992473767, 1)], hprime := hprime_4992, heq := rfl },
  { C := 125067215, D := 65691648, P := 7221260341, Q := 6874116480, lo := 778176, hi := 1556349, k := 1160591497765, N0 := 815668181473726448892791427824297435, pe := [(5, 1), (7, 1), (47, 1), (75503, 1), (482827, 1), (407980513, 1), (33338990324251, 1)], hprime := hprime_4993, heq := rfl },
  { C := 125067215, D := 65691648, P := 133010820227, Q := 126616660800, lo := 778306, hi := 1556609, k := 21373761438995, N0 := 276733323785886042971032016007743585005, pe := [(5, 1), (7, 1), (379, 1), (1039, 1), (2897, 1), (53093, 1), (130542791877786680280743, 1)], hprime := hprime_4994, heq := rfl },
  { C := 125067215, D := 65691648, P := 198101905021, Q := 188578656000, lo := 778306, hi := 1556609, k := 31833359189485, N0 := 613853618077295888319893543813217450515, pe := [(5, 1), (7, 1), (23, 1), (255313, 1), (11333081, 1), (263540895953451566072191, 1)], hprime := hprime_4995, heq := rfl },
  { C := 125067215, D := 65691648, P := 198084856811, Q := 188562427200, lo := 778755, hi := 1557507, k := 31812270499835, N0 := 613747968410636029597155882954999388165, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (10691, 1), (559883, 1), (909494977, 1), (2642423373110621, 1)], hprime := hprime_4996, heq := rfl },
  { C := 125067215, D := 65691648, P := 198081447169, Q := 188559181440, lo := 778845, hi := 1557687, k := 31808052761905, N0 := 613726839568392783249292966669453388495, pe := [(5, 1), (7, 1), (23, 1), (1049, 1), (921009132019, 1), (789114114385158538489, 1)], hprime := hprime_4997, heq := rfl },
  { C := 125067215, D := 65691648, P := 122044561789, Q := 116177443200, lo := 7789139, hi := 15578274, k := 1959623139565, N0 := 232982809808929003975465052507375132435, pe := [(5, 1), (7, 1), (13, 1), (21067, 1), (83582671, 1), (5982149947, 1), (48611189298883, 1)], hprime := hprime_4998, heq := rfl },
  { C := 125067215, D := 65691648, P := 132993701497, Q := 126600364800, lo := 779311, hi := 1558618, k := 21343455259945, N0 := 276662095765873722281199399722596324055, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (74013689254107073, 1), (283288024264706213, 1)], hprime := hprime_4999, heq := rfl },
  { C := 125067215, D := 65691648, P := 198060989317, Q := 188539706880, lo := 779385, hi := 1558766, k := 31782746334325, N0 := 613600074152554382938907780158860680075, pe := [(5, 2), (7, 1), (23, 2), (2227333, 1), (182628847, 1), (16294354247008901951, 1)], hprime := hprime_5000, heq := rfl },
  { C := 125067215, D := 65691648, P := 132990277751, Q := 126597105600, lo := 779512, hi := 1559021, k := 21337394024135, N0 := 276647851262009931452902640334353559865, pe := [(5, 1), (7, 1), (811, 1), (997, 1), (2879, 1), (58699807, 1), (57844877580906046789, 1)], hprime := hprime_5001, heq := rfl },
  { C := 125067215, D := 65691648, P := 2261821867, Q := 2153088000, lo := 7795784, hi := 15591564, k := 36286257595, N0 := 80020969862082413884473506943182405, pe := [(5, 1), (7, 1), (181, 1), (521, 1), (593, 1), (40885072751968157916364531, 1)], hprime := hprime_5002, heq := rfl },
  { C := 125067215, D := 65691648, P := 198043941107, Q := 188523478080, lo := 779835, hi := 1559667, k := 31761657644675, N0 := 613494446307669032149862437022594873725, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (53, 1), (1607, 1), (694580251, 1), (135605396449817161991, 1)], hprime := hprime_5003, heq := rfl },
  { C := 125067215, D := 65691648, P := 44211704783, Q := 42086338560, lo := 780007, hi := 1560010, k := 7088972704415, N0 := 30574688268465925940552459602235282785, pe := [(5, 1), (7, 2), (124794645993738473226744733070348093, 1)], hprime := hprime_5004, heq := rfl },
  { C := 125067215, D := 65691648, P := 132980006513, Q := 126587328000, lo := 780117, hi := 1560230, k := 21319210316705, N0 := 276605119950695905587351889907198643295, pe := [(5, 1), (7, 1), (47, 1), (59, 1), (971, 1), (47522671447, 1), (61762124235023190037, 1)], hprime := hprime_5005, heq := rfl },
  { C := 125067215, D := 65691648, P := 198030302539, Q := 188510495040, lo := 780196, hi := 1560388, k := 31744786692955, N0 := 613409950578293103898733857830167905445, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (43579, 1), (11477269, 1), (44204383, 1), (485417504874943, 1)], hprime := hprime_5006, heq := rfl },
  { C := 125067215, D := 65691648, P := 84608515571, Q := 80541081600, lo := 7802135, hi := 15604267, k := 1356263848835, N0 := 111973477207047052140599737907220055165, pe := [(5, 1), (7, 1), (38239, 1), (2277662407411277, 1), (36732563693850373, 1)], hprime := hprime_5007, heq := rfl },
  { C := 125067215, D := 65691648, P := 32112609539, Q := 30568876800, lo := 780220, hi := 1560437, k := 5147576768915, N0 := 16130161368859653439097761674180159085, pe := [(5, 1), (7, 1), (23, 1), (149, 1), (89087, 1), (51777016619, 1), (29154473719735601, 1)], hprime := hprime_5008, heq := rfl },
  { C := 125067215, D := 65691648, P := 10717804219, Q := 10202572800, lo := 780438, hi := 1560874, k := 1717558368715, N0 := 1796797579032206234449392602981279285, pe := [(5, 1), (7, 1), (47, 1), (433, 1), (2522582363846221996040057846201, 1)], hprime := hprime_5009, heq := rfl },
  { C := 125067215, D := 65691648, P := 174629929493, Q := 166234844160, lo := 7804489, hi := 15608976, k := 2798451279365, N0 := 477006581331728084565670794944198883835, pe := [(5, 1), (7, 1), (23, 1), (6963128736581, 1), (85098923463139786288787, 1)], hprime := hprime_5010, heq := rfl },
  { C := 125067215, D := 65691648, P := 89686301119, Q := 85374858240, lo := 780763, hi := 1561524, k := 14366499245455, N0 := 125817120184170489042812354772272312945, pe := [(5, 1), (7, 1), (3594774862404871115508924422064923227, 1)], hprime := hprime_5011, heq := rfl },
  { C := 125067215, D := 65691648, P := 197999615761, Q := 188481283200, lo := 781009, hi := 1562014, k := 31706827051585, N0 := 613219856463427410569044564426110676415, pe := [(5, 1), (7, 1), (23, 1), (4078717, 1), (1590001951, 1), (117462461775582365009, 1)], hprime := hprime_5012, heq := rfl },
  { C := 125067215, D := 65691648, P := 89682856217, Q := 85371578880, lo := 781213, hi := 1562424, k := 14357672762825, N0 := 125807454862233511368809358197371691575, pe := [(5, 2), (7, 1), (8917423, 1), (80617431972208313909785280983, 1)], hprime := hprime_5013, heq := rfl },
  { C := 125067215, D := 65691648, P := 197982567551, Q := 188465054400, lo := 781461, hi := 1562919, k := 31685738361935, N0 := 613114261351203821680537697872773254065, pe := [(5, 1), (7, 1), (23, 2), (491, 1), (4413119, 1), (15282365113353452913835199, 1)], hprime := hprime_5014, heq := rfl },
  { C := 125067215, D := 65691648, P := 15243666463, Q := 14510865600, lo := 781531, hi := 1563059, k := 2439424707055, N0 := 3634681740337445356814707333485884945, pe := [(5, 1), (7, 2), (23, 1), (479, 1), (41759, 1), (1201077940087, 1), (26848230941501, 1)], hprime := hprime_5015, heq := rfl },
  { C := 125067215, D := 65691648, P := 197951880773, Q := 188435842560, lo := 782277, hi := 1564552, k := 31647778720565, N0 := 612924213062064595011602271684815762635, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (691, 1), (2203, 1), (12199288345419174974028094199, 1)], hprime := hprime_5016, heq := rfl },
  { C := 125067215, D := 65691648, P := 132942345307, Q := 126551476800, lo := 782342, hi := 1564682, k := 21252536722795, N0 := 276448466712770425695189744306488941205, pe := [(5, 1), (7, 1), (43, 1), (201304447, 1), (912482022047404819692905803, 1)], hprime := hprime_5017, heq := rfl },
  { C := 125067215, D := 65691648, P := 197941651847, Q := 188426105280, lo := 782550, hi := 1565096, k := 31635125506775, N0 := 612860870178883871835398158272082275625, pe := [(5, 4), (7, 1), (23, 1), (29, 1), (37, 1), (1303, 1), (6089, 1), (715427925988023676441991, 1)], hprime := hprime_5018, heq := rfl },
  { C := 125067215, D := 65691648, P := 197931422921, Q := 188416368000, lo := 782822, hi := 1565642, k := 31622472292985, N0 := 612797530568969324849247892517641627015, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (4397, 1), (29453, 1), (56681, 1), (23433047153, 1), (102920146897, 1)], hprime := hprime_5019, heq := rfl },
  { C := 125067215, D := 65691648, P := 197928013279, Q := 188413122240, lo := 782913, hi := 1565824, k := 31618254555055, N0 := 612776418093056959451654214523559819345, pe := [(5, 1), (7, 1), (23, 1), (14633, 1), (5943043, 1), (8753140875446942907914791, 1)], hprime := hprime_5020, heq := rfl },
  { C := 125067215, D := 65691648, P := 10716110017, Q := 10200960000, lo := 782984, hi := 1565964, k := 1711704367345, N0 := 1796229563889292516700116135540432655, pe := [(5, 1), (7, 1), (23, 1), (257, 1), (44987, 1), (192994887079302428990813369, 1)], hprime := hprime_5021, heq := rfl },
  { C := 125067215, D := 65691648, P := 197910965069, Q := 188396893440, lo := 783368, hi := 1566734, k := 31597165865405, N0 := 612670861168938759447108903983638844995, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (29989, 1), (148457, 1), (3637230489740194379916589, 1)], hprime := hprime_5022, heq := rfl },
  { C := 125067215, D := 65691648, P := 89665631707, Q := 85355182080, lo := 783472, hi := 1566940, k := 14313540349675, N0 := 125759133821467009887548782388648808725, pe := [(5, 2), (7, 1), (810547, 1), (75149233, 1), (11797737630524567793257, 1)], hprime := hprime_5023, heq := rfl },
  { C := 125067215, D := 65691648, P := 132921802831, Q := 126531921600, lo := 783562, hi := 1567122, k := 21216169307935, N0 := 276363038194441246563850923384566436065, pe := [(5, 1), (7, 1), (131, 1), (1752353, 1), (914776657, 1), (1574042539, 1), (23888423131, 1)], hprime := hprime_5024, heq := rfl },
  { C := 125067215, D := 65691648, P := 24943652119, Q := 23744548800, lo := 783647, hi := 1567291, k := 3980924666215, N0 := 9732123112939772060471434322503941785, pe := [(5, 1), (7, 3), (9109, 1), (90389845417393, 1), (6892124659933927, 1)], hprime := hprime_5025, heq := rfl },
  { C := 125067215, D := 65691648, P := 132911531593, Q := 126522144000, lo := 784174, hi := 1568345, k := 21197985600505, N0 := 276320328885900686891695450333145279495, pe := [(5, 1), (7, 1), (61, 1), (117370696637, 1), (1102694670314674316808101, 1)], hprime := hprime_5026, heq := rfl },
  { C := 125067215, D := 65691648, P := 89655297001, Q := 85345344000, lo := 784833, hi := 1569663, k := 14287060901785, N0 := 125730145652141818509795962556039258215, pe := [(5, 1), (7, 2), (89, 1), (151, 1), (151499, 1), (397289596219, 1), (634438342414573, 1)], hprime := hprime_5027, heq := rfl },
  { C := 125067215, D := 65691648, P := 197839362587, Q := 188328732480, lo := 785286, hi := 1570570, k := 31508593368875, N0 := 612227621376716330526318645350853517525, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (131, 1), (4889, 1), (13523, 1), (59344627, 1), (5015904250882541, 1)], hprime := hprime_5028, heq := rfl },
  { C := 125067215, D := 65691648, P := 9412387261, Q := 8959910400, lo := 785322, hi := 1570641, k := 1498981930285, N0 := 1385757015502907255829520146979285715, pe := [(5, 1), (7, 3), (41, 1), (3907, 1), (6379, 1), (7369, 1), (107308601490889085873, 1)], hprime := hprime_5029, heq := rfl },
  { C := 125067215, D := 65691648, P := 197829133661, Q := 188318995200, lo := 785561, hi := 1571119, k := 31495940155085, N0 := 612164314499463545440706856179341252915, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (967, 1), (99581, 1), (8129413, 1), (9618084985275416653, 1)], hprime := hprime_5030, heq := rfl },
  { C := 125067215, D := 65691648, P := 44201158517, Q := 42076298880, lo := 785821, hi := 1571639, k := 7034840788325, N0 := 30560103137812703361127056022388626075, pe := [(5, 2), (7, 1), (174629160787501162063583177270792149, 1)], hprime := hprime_5031, heq := rfl },
  { C := 125067215, D := 65691648, P := 7974501317, Q := 7591147200, lo := 786042, hi := 1572081, k := 1268826149045, N0 := 994705636471009987386505767501786955, pe := [(5, 1), (7, 2), (13, 1), (312309462000317107499687839090043, 1)], hprime := hprime_5032, heq := rfl },
  { C := 125067215, D := 65691648, P := 122034290551, Q := 116167665600, lo := 7861431, hi := 15722859, k := 1941439432135, N0 := 232943595640953549124149390591261751865, pe := [(5, 1), (7, 1), (383, 1), (54167, 1), (490543, 1), (225518609, 1), (2899944634282277, 1)], hprime := hprime_5033, heq := rfl },
  { C := 125067215, D := 65691648, P := 197805266167, Q := 188296274880, lo := 786203, hi := 1572404, k := 31466415989575, N0 := 612016611181908843202266533450284784825, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (24979, 1), (90854715837548478992830148041, 1)], hprime := hprime_5034, heq := rfl },
  { C := 125067215, D := 65691648, P := 132877294133, Q := 126489552000, lo := 786220, hi := 1572437, k := 21137373242405, N0 := 276177988360436743027355423985452997595, pe := [(5, 1), (7, 1), (127, 1), (62327, 1), (996875845877268569261963861473, 1)], hprime := hprime_5035, heq := rfl },
  { C := 125067215, D := 65691648, P := 42963729973, Q := 40898309760, lo := 7863109, hi := 15726216, k := 683362633765, N0 := 28872937458741188480934136315111913435, pe := [(5, 1), (7, 1), (824941070249748242312403894717483241, 1)], hprime := hprime_5036, heq := rfl },
  { C := 125067215, D := 65691648, P := 132870446641, Q := 126483033600, lo := 786631, hi := 1573258, k := 21125250770785, N0 := 276149524655898647493166474191061293215, pe := [(5, 1), (7, 1), (1493, 1), (323545487, 1), (16333569376078864222419439, 1)], hprime := hprime_5037, heq := rfl },
  { C := 125067215, D := 65691648, P := 51860148839, Q := 49367102400, lo := 786899, hi := 1573795, k := 8242502297015, N0 := 42068306340281222310998354424194406985, pe := [(5, 1), (7, 1), (17, 1), (127, 1), (556716817842668197062110162432269, 1)], hprime := hprime_5038, heq := rfl },
  { C := 125067215, D := 65691648, P := 172389794699, Q := 164102379840, lo := 786945654, hi := 1573891304, k := 27397459355, N0 := 464847033319136759439580147443980563045, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (59, 1), (653, 1), (15467, 1), (51002246255872177151457839, 1)], hprime := hprime_5039, heq := rfl },
  { C := 125067215, D := 65691648, P := 197774579389, Q := 188267063040, lo := 787031, hi := 1574059, k := 31428456348205, N0 := 611826733102610778416131185493554890195, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (293, 1), (933967, 1), (1543453829, 1), (105849997716659953, 1)], hprime := hprime_5040, heq := rfl },
  { C := 125067215, D := 65691648, P := 132860175403, Q := 126473256000, lo := 787247, hi := 1574492, k := 21107067063355, N0 := 276106831849438187466057459171440456645, pe := [(5, 1), (7, 1), (13, 1), (606828201866897115310016393783385619, 1)], hprime := hprime_5041, heq := rfl },
  { C := 125067215, D := 65691648, P := 32105465863, Q := 30562076160, lo := 787827, hi := 1575651, k := 5096740841815, N0 := 16122985431728881715976728598879049385, pe := [(5, 1), (7, 1), (23, 1), (559571, 1), (132552836443, 1), (270025859320246069, 1)], hprime := hprime_5042, heq := rfl },
  { C := 125067215, D := 65691648, P := 15239839441, Q := 14507222400, lo := 788003, hi := 1576002, k := 2418784003585, N0 := 3632856910087635213445465781586172415, pe := [(5, 1), (23, 1), (853299413, 1), (37021073267418932436836017, 1)], hprime := hprime_5043, heq := rfl },
  { C := 125067215, D := 65691648, P := 197737073327, Q := 188231359680, lo := 788045, hi := 1576087, k := 31382061230975, N0 := 611594699901166408222623898258908599425, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (59, 1), (577, 1), (343341777625728877149186452023, 1)], hprime := hprime_5044, heq := rfl },
  { C := 125067215, D := 65691648, P := 197726844401, Q := 188221622400, lo := 788322, hi := 1576641, k := 31369408017185, N0 := 611531425756575385037550585670324718815, pe := [(5, 1), (7, 1), (23, 1), (58367, 1), (578050666763, 1), (22515916078356758023, 1)], hprime := hprime_5045, heq := rfl },
  { C := 125067215, D := 65691648, P := 197723434759, Q := 188218376640, lo := 788414, hi := 1576826, k := 31365190279255, N0 := 611510335102437527573649225398195167145, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (173, 1), (4102129243, 1), (20196523027566254007167, 1)], hprime := hprime_5046, heq := rfl },
  { C := 125067215, D := 65691648, P := 858720851, Q := 817440000, lo := 788617, hi := 1577232, k := 136185240035, N0 := 11534307504523542929296491936359965, pe := [(5, 1), (13, 1), (131, 1), (179, 1), (1747099, 1), (214711097, 1), (20173527110263, 1)], hprime := hprime_5047, heq := rfl },
  { C := 125067215, D := 65691648, P := 197696157623, Q := 188192410560, lo := 789155, hi := 1578306, k := 31331448375815, N0 := 611341622962399372622653733854330107385, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (10696205458182125319266096296987667, 1)], hprime := hprime_5048, heq := rfl },
  { C := 125067215, D := 65691648, P := 132825937943, Q := 126440664000, lo := 789311, hi := 1578619, k := 21046454705255, N0 := 275964546330907909085205626263082574745, pe := [(5, 1), (7, 1), (31, 1), (367, 1), (419, 1), (10909, 1), (1470861647, 1), (103082917127719643, 1)], hprime := hprime_5049, heq := rfl },
  { C := 125067215, D := 65691648, P := 132819090451, Q := 126434145600, lo := 789725, hi := 1579448, k := 21034332233635, N0 := 275936093627756546647714315156557750365, pe := [(5, 1), (7, 1), (47, 1), (739, 1), (11119, 1), (20414203552963433693419449557, 1)], hprime := hprime_5050, heq := rfl },
  { C := 125067215, D := 65691648, P := 24940016813, Q := 23741088000, lo := 790225, hi := 1580447, k := 3947210962205, N0 := 9729286482903942101339106399377197795, pe := [(5, 1), (7, 1), (277979613797255488609688754267919937, 1)], hprime := hprime_5051, heq := rfl },
  { C := 125067215, D := 65691648, P := 89613958177, Q := 85305991680, lo := 790330, hi := 1580658, k := 14181143110225, N0 := 125614226388351374331311125620282400175, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (10337, 1), (17629433, 1), (13173365148178812508219, 1)], hprime := hprime_5052, heq := rfl },
  { C := 125067215, D := 65691648, P := 84601625767, Q := 80534522880, lo := 7904382, hi := 15808761, k := 1338610883575, N0 := 111955241412527959121710173889810850825, pe := [(5, 2), (7, 1), (29, 1), (1447, 1), (316184484080557, 1), (48216901540739209, 1)], hprime := hprime_5053, heq := rfl },
  { C := 125067215, D := 65691648, P := 197645012993, Q := 188143724160, lo := 790547, hi := 1581090, k := 31268182306865, N0 := 611025350437429542398902600660195856335, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (349, 1), (10391, 1), (2086457, 1), (3459179830327659991061, 1)], hprime := hprime_5054, heq := rfl },
  { C := 125067215, D := 65691648, P := 197641603351, Q := 188140478400, lo := 790640, hi := 1581276, k := 31263964568935, N0 := 611004268512001488108478167476847207065, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (1939591850549641, 1), (4034282245283040029, 1)], hprime := hprime_5055, heq := rfl },
  { C := 125067215, D := 65691648, P := 18643702081, Q := 17747452800, lo := 790975, hi := 1581946, k := 2947908054385, N0 := 5436905895956422686517673626861097615, pe := [(5, 1), (7, 2), (4815593, 1), (11236549, 1), (410112500707693346111, 1)], hprime := hprime_5056, heq := rfl },
  { C := 125067215, D := 65691648, P := 132795124229, Q := 126411331200, lo := 791179, hi := 1582354, k := 20991903582965, N0 := 275836520718182847868027246905981089035, pe := [(5, 1), (7, 1), (29, 1), (41, 1), (43, 1), (47, 1), (29127345881, 1), (112599027785898372809, 1)], hprime := hprime_5057, heq := rfl },
  { C := 125067215, D := 65691648, P := 132788276737, Q := 126404812800, lo := 791595, hi := 1583187, k := 20979781111345, N0 := 275808074615863525288554519012176392655, pe := [(5, 1), (7, 1), (182608407064051, 1), (43153712526205586995783, 1)], hprime := hprime_5058, heq := rfl },
  { C := 125067215, D := 65691648, P := 89603623471, Q := 85296153600, lo := 791718, hi := 1583432, k := 14154663662335, N0 := 125585254925781343619821526985013521665, pe := [(5, 1), (7, 1), (17, 1), (20454307957, 1), (10318982963450237659675151, 1)], hprime := hprime_5059, heq := rfl },
  { C := 125067215, D := 65691648, P := 68023121279, Q := 64753080000, lo := 791940, hi := 1583877, k := 10742579912015, N0 := 72377006756042333096911806079384887985, pe := [(5, 1), (7, 3), (252104579, 1), (167400118110902379087831001, 1)], hprime := hprime_5060, heq := rfl },
  { C := 125067215, D := 65691648, P := 197593868363, Q := 188095037760, lo := 791944, hi := 1583886, k := 31204916237915, N0 := 610709159744114116926497658923382565285, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (659, 1), (14503, 1), (14759, 1), (443658883, 1), (153448301771287, 1)], hprime := hprime_5061, heq := rfl },
  { C := 125067215, D := 65691648, P := 197590458721, Q := 188091792000, lo := 792038, hi := 1584073, k := 31200698499985, N0 := 610688083274129689619496305170521980015, pe := [(5, 1), (7, 1), (19, 1), (23, 2), (47, 1), (36935524464993257161697005162457, 1)], hprime := hprime_5062, heq := rfl },
  { C := 125067215, D := 65691648, P := 29234395681, Q := 27829025280, lo := 792134, hi := 1584265, k := 4615723024465, N0 := 13368286604862291086427781457042210735, pe := [(5, 1), (7, 1), (107, 1), (1889, 1), (14221, 1), (132880676823732212497215787, 1)], hprime := hprime_5063, heq := rfl },
  { C := 125067215, D := 65691648, P := 132778005499, Q := 126395035200, lo := 792220, hi := 1584438, k := 20961597403915, N0 := 275765408212731224693519836843436068085, pe := [(5, 1), (7, 1), (59, 1), (10133, 1), (47221, 1), (279091435307178609068930413, 1)], hprime := hprime_5064, heq := rfl },
  { C := 125067215, D := 65691648, P := 197573410511, Q := 188075563200, lo := 792505, hi := 1585007, k := 31179609810335, N0 := 610582706379651180067912615836707117665, pe := [(5, 1), (7, 1), (23, 1), (27239, 1), (24548401, 1), (4116919501, 1), (275525548333127, 1)], hprime := hprime_5065, heq := rfl },
  { C := 125067215, D := 65691648, P := 132767734261, Q := 126385257600, lo := 792847, hi := 1585691, k := 20943413696485, N0 := 275722745110014944027494446281055807515, pe := [(5, 1), (7, 1), (23, 1), (719, 1), (1097, 1), (5701, 1), (76171087198662763685327861, 1)], hprime := hprime_5066, heq := rfl },
  { C := 125067215, D := 65691648, P := 197559771943, Q := 188062580160, lo := 792880, hi := 1585756, k := 31162738858615, N0 := 610498411410600724806753359686240904585, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (251, 1), (5849, 1), (1028941, 1), (11538437, 1), (3346975295028643, 1)], hprime := hprime_5067, heq := rfl },
  { C := 125067215, D := 65691648, P := 7972436543, Q := 7589181600, lo := 793009, hi := 1586015, k := 1257353315855, N0 := 994190589656781865511719233212316145, pe := [(5, 1), (7, 1), (13, 1), (307, 1), (1019, 1), (56022604837319, 1), (124675866124097, 1)], hprime := hprime_5068, heq := rfl },
  { C := 125067215, D := 65691648, P := 197552952659, Q := 188056088640, lo := 793067, hi := 1586131, k := 31154303382755, N0 := 610456266108252947969542963383203023645, pe := [(5, 1), (7, 1), (23, 1), (1831, 1), (54331, 1), (7622942303502075819105433549, 1)], hprime := hprime_5069, heq := rfl },
  { C := 125067215, D := 65691648, P := 197549543017, Q := 188052842880, lo := 793161, hi := 1586318, k := 31150085644825, N0 := 610435194002623422249280073174732889575, pe := [(5, 2), (7, 1), (23, 1), (10459, 1), (14500518000251165236140174040717, 1)], hprime := hprime_5070, heq := rfl },
  { C := 125067215, D := 65691648, P := 197542723733, Q := 188046351360, lo := 793348, hi := 1586693, k := 31141650168965, N0 := 610393050882453096205438908643890234235, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (53, 1), (89, 1), (72547, 1), (130340518620658549931203769, 1)], hprime := hprime_5071, heq := rfl },
  { C := 125067215, D := 65691648, P := 132757463023, Q := 126375480000, lo := 793475, hi := 1586946, k := 20925229989055, N0 := 275680085307714683290478347325035610945, pe := [(5, 1), (7, 1), (113, 1), (719041, 1), (96940499225839623886338505019, 1)], hprime := hprime_5072, heq := rfl },
  { C := 125067215, D := 65691648, P := 132754039277, Q := 126372220800, lo := 793684, hi := 1587365, k := 20919168753245, N0 := 275665866107040378584586156918886670755, pe := [(5, 1), (7, 1), (61, 1), (149, 1), (1033, 1), (21521, 1), (2150185392779, 1), (18128428985371, 1)], hprime := hprime_5073, heq := rfl },
  { C := 125067215, D := 65691648, P := 197522265881, Q := 188026876800, lo := 793911, hi := 1587819, k := 31116343741385, N0 := 610266630250651921247392342140143170615, pe := [(5, 1), (7, 1), (23, 1), (2125057663, 1), (356740998636116867197560661, 1)], hprime := hprime_5074, heq := rfl },
  { C := 125067215, D := 65691648, P := 197518856239, Q := 188023631040, lo := 794005, hi := 1588007, k := 31112126003455, N0 := 610245561418288571717183299589965874945, pe := [(5, 1), (7, 1), (23, 1), (758069020395389530083457515018591149, 1)], hprime := hprime_5075, heq := rfl },
  { C := 125067215, D := 65691648, P := 197508627313, Q := 188013893760, lo := 794287, hi := 1588571, k := 31099472789665, N0 := 610182357103375973919925403711629213535, pe := [(5, 1), (7, 1), (23, 1), (727, 1), (1578631, 1), (660463357704855116331749651, 1)], hprime := hprime_5076, heq := rfl },
  { C := 125067215, D := 65691648, P := 132743768039, Q := 126362443200, lo := 794313, hi := 1588623, k := 20900985045815, N0 := 275623210705294811086249113438013226185, pe := [(5, 1), (7, 1), (133303, 1), (11686453, 1), (122528507, 1), (41256080067489907, 1)], hprime := hprime_5077, heq := rfl },
  { C := 125067215, D := 65691648, P := 197501808029, Q := 188007402240, lo := 794475, hi := 1588947, k := 31091037313805, N0 := 610140222711915451049561166269567460595, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (101, 1), (547, 1), (28111, 1), (9208161146265860421943579, 1)], hprime := hprime_5078, heq := rfl },
  { C := 125067215, D := 65691648, P := 89582954059, Q := 85276477440, lo := 794508, hi := 1589012, k := 14101704766555, N0 := 125527322024694378596600262432880167845, pe := [(5, 1), (7, 2), (347, 1), (607, 1), (751, 1), (221197, 1), (14643161222140474982687, 1)], hprime := hprime_5079, heq := rfl },
  { C := 125067215, D := 65691648, P := 15236012419, Q := 14503579200, lo := 794585, hi := 1589167, k := 2398143300115, N0 := 3631032538040478241629873052662971885, pe := [(5, 1), (23, 1), (73, 1), (16547, 1), (26139072499141656569786598829, 1)], hprime := hprime_5080, heq := rfl },
  { C := 125067215, D := 65691648, P := 174589013789, Q := 166195895040, lo := 7946379, hi := 15892755, k := 2747838424205, N0 := 476783081626129102292268070873708174195, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (3203, 1), (5743, 1), (98177686333, 1), (410458854168593, 1)], hprime := hprime_5081, heq := rfl },
  { C := 125067215, D := 65691648, P := 197481350177, Q := 187987927680, lo := 795040, hi := 1590076, k := 31065730886225, N0 := 610013828266243685611945381032163104175, pe := [(5, 2), (7, 1), (23, 1), (2017, 1), (930211, 1), (1503899, 1), (53711558701326977719, 1)], hprime := hprime_5082, heq := rfl },
  { C := 125067215, D := 65691648, P := 197471121251, Q := 187978190400, lo := 795322, hi := 1590642, k := 31053077672435, N0 := 609950635953307067178218259900900183565, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (9721, 1), (25208657, 1), (237845425789641907309253, 1)], hprime := hprime_5083, heq := rfl },
  { C := 125067215, D := 65691648, P := 51839183243, Q := 49347144000, lo := 795428, hi := 1590852, k := 8150829945755, N0 := 42034298582691614548181216556364934245, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (15229213, 1), (60991990691, 1), (1307341957888661, 1)], hprime := hprime_5084, heq := rfl },
  { C := 125067215, D := 65691648, P := 1628856487, Q := 1550553280, lo := 795501, hi := 1591000, k := 256086237175, N0 := 41500482657264010997823047521673225, pe := [(5, 2), (23, 1), (3017593, 1), (23917987762900984758568111, 1)], hprime := hprime_5085, heq := rfl },
  { C := 125067215, D := 65691648, P := 197457482683, Q := 187965207360, lo := 795700, hi := 1591397, k := 31036206720715, N0 := 609866384627805627784443639194338482485, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (2909, 1), (1988033959694621373431148123863, 1)], hprime := hprime_5086, heq := rfl },
  { C := 125067215, D := 65691648, P := 174585604147, Q := 166192649280, lo := 7958440, hi := 15916876, k := 2743620686275, N0 := 476764459014688092128967844954378776125, pe := [(5, 3), (7, 1), (23, 1), (233, 1), (137897731, 1), (411256679, 1), (1792841838194357, 1)], hprime := hprime_5087, heq := rfl },
  { C := 125067215, D := 65691648, P := 132716378071, Q := 126336369600, lo := 795996, hi := 1591989, k := 20852495159335, N0 := 275509479102673839632506867564555464665, pe := [(5, 1), (7, 1), (1559, 1), (53201, 1), (94907949493364723381707112341, 1)], hprime := hprime_5088, heq := rfl },
  { C := 125067215, D := 65691648, P := 68005790989, Q := 64736582400, lo := 796033, hi := 1592063, k := 10684621264765, N0 := 72340131920366672474255044223278639235, pe := [(5, 1), (7, 1), (281, 1), (7355376911069310876894259707501641, 1)], hprime := hprime_5089, heq := rfl },
  { C := 125067215, D := 65691648, P := 197437024831, Q := 187945732800, lo := 796267, hi := 1592530, k := 31010900293135, N0 := 609740018550440722660627866995472058865, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (59, 1), (21089, 1), (594010500119, 1), (27697780856351581, 1)], hprime := hprime_5090, heq := rfl },
  { C := 125067215, D := 65691648, P := 197430205547, Q := 187939241280, lo := 796456, hi := 1592909, k := 31002464817275, N0 := 609697899434222355343848251958776885125, pe := [(5, 3), (7, 1), (23, 1), (47, 1), (233, 1), (307, 1), (55247283982789, 1), (163108172869777, 1)], hprime := hprime_5091, heq := rfl },
  { C := 125067215, D := 65691648, P := 132706106833, Q := 126326592000, lo := 796629, hi := 1593255, k := 20834311451905, N0 := 275466835802453678540537226640335588095, pe := [(5, 1), (7, 1), (17, 1), (19, 3), (75539, 1), (698729, 1), (1278826278720996585869, 1)], hprime := hprime_5092, heq := rfl },
  { C := 125067215, D := 65691648, P := 68002324931, Q := 64733282880, lo := 796857, hi := 1593711, k := 10673029535315, N0 := 72332758080744320433879765493985683885, pe := [(5, 1), (7, 1), (23, 2), (13844053, 1), (282194181970437159909728003, 1)], hprime := hprime_5093, heq := rfl },
  { C := 125067215, D := 65691648, P := 51835688977, Q := 49343817600, lo := 796868, hi := 1593732, k := 8135551220545, N0 := 42028631960033928795038139980797707455, pe := [(5, 1), (7, 1), (29, 2), (641, 1), (809, 1), (9704667659779, 1), (283722641928343, 1)], hprime := hprime_5094, heq := rfl },
  { C := 125067215, D := 65691648, P := 17547948217, Q := 16704374400, lo := 796956, hi := 1593908, k := 2753825616745, N0 := 4816595675386351362912010818811055255, pe := [(5, 1), (7, 1), (19, 1), (101266757, 1), (71523975193740760139708771, 1)], hprime := hprime_5095, heq := rfl },
  { C := 125067215, D := 65691648, P := 15231665927, Q := 14499441600, lo := 796976, hi := 1593949, k := 2390267230295, N0 := 3628961115852876032636706904173217705, pe := [(5, 1), (7, 1), (37, 2), (53, 1), (659, 1), (33289, 1), (65140155196137547410509, 1)], hprime := hprime_5096, heq := rfl },
  { C := 125067215, D := 65691648, P := 9087600349, Q := 8650736640, lo := 797080, hi := 1594157, k := 1425908707405, N0 := 1291772224306016445292531438633602995, pe := [(5, 1), (7, 1), (13, 1), (26694067, 1), (106355462194636605319845367, 1)], hprime := hprime_5097, heq := rfl },
  { C := 125067215, D := 65691648, P := 8164468867, Q := 7771982400, lo := 797109, hi := 1594215, k := 1281016094995, N0 := 1042661595978219831711292037218017005, pe := [(5, 1), (7, 1), (13, 1), (89, 1), (158854249, 1), (162085116899554515678251, 1)], hprime := hprime_5098, heq := rfl },
  { C := 125067215, D := 65691648, P := 197406338053, Q := 187916520960, lo := 797119, hi := 1594234, k := 30972940651765, N0 := 609550493983889686400308066134368711435, pe := [(5, 1), (7, 1), (23, 1), (356453, 1), (3235382768603, 1), (656577301753475513, 1)], hprime := hprime_5099, heq := rfl },
  { C := 125067215, D := 65691648, P := 7373213311, Q := 7018764480, lo := 797140, hi := 1594276, k := 1156822427215, N0 := 850356625572282387365858819800471985, pe := [(5, 1), (7, 1), (13, 1), (6803, 1), (274719338615084937435765675389, 1)], hprime := hprime_5100, heq := rfl },
  { C := 125067215, D := 65691648, P := 7099317157, Q := 6758035200, lo := 797152, hi := 1594301, k := 1113832311445, N0 := 788352882268794339856747668456584555, pe := [(5, 1), (7, 1), (37, 1), (389, 1), (1667, 1), (1789, 1), (524753506900561008044647, 1)], hprime := hprime_5101, heq := rfl },
  { C := 125067215, D := 65691648, P := 7075647119, Q := 6735503040, lo := 797153, hi := 1594303, k := 1110117116255, N0 := 783104705780744901153794375900010145, pe := [(5, 1), (7, 1), (19, 1), (44171, 1), (19707601, 1), (1352780068787581121803, 1)], hprime := hprime_5102, heq := rfl },
  { C := 125067215, D := 65691648, P := 6754410889, Q := 6429709440, lo := 797169, hi := 1594334, k := 1059696610105, N0 := 713612511495088984985968257840772295, pe := [(5, 1), (7, 1), (19, 1), (127, 1), (769, 1), (10987800098760498796513132321, 1)], hprime := hprime_5103, heq := rfl },
  { C := 125067215, D := 65691648, P := 6710452247, Q := 6387864000, lo := 797171, hi := 1594339, k := 1052796961895, N0 := 704354158954578142825165560584158105, pe := [(5, 1), (7, 1), (13963357500880243, 1), (1441229628353405921, 1)], hprime := hprime_5104, heq := rfl },
  { C := 125067215, D := 65691648, P := 132692411849, Q := 126313555200, lo := 797475, hi := 1594946, k := 20810066508665, N0 := 275409983202807272529703270129046963335, pe := [(5, 1), (7, 1), (4567, 1), (27816552817, 1), (61940871851130689873579, 1)], hprime := hprime_5105, heq := rfl },
  { C := 125067215, D := 65691648, P := 34390835711, Q := 32737582080, lo := 797571, hi := 1595138, k := 5392843620815, N0 := 18500052532691140201964157586829262385, pe := [(5, 1), (7, 1), (101, 1), (317, 1), (7393, 1), (39465389, 1), (112009211, 1), (505165227989, 1)], hprime := hprime_5106, heq := rfl },
  { C := 125067215, D := 65691648, P := 197389289843, Q := 187900292160, lo := 797593, hi := 1595183, k := 30951851962115, N0 := 609445215287396462550339806549339001085, pe := [(5, 1), (7, 1), (23, 1), (1493, 1), (14314843, 1), (35423575470990094399633103, 1)], hprime := hprime_5107, heq := rfl },
  { C := 125067215, D := 65691648, P := 197385880201, Q := 187897046400, lo := 797688, hi := 1595373, k := 30947634224185, N0 := 609424160639186543177030770518430671815, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (641, 1), (13270147535570360037601559921267, 1)], hprime := hprime_5108, heq := rfl },
  { C := 125067215, D := 65691648, P := 121044827957, Q := 115225756800, lo := 79785800, hi := 159571597, k := 189742283045, N0 := 229181437209711941182746185867510580955, pe := [(5, 1), (7, 1), (31, 1), (259681, 1), (5826311, 1), (16012133227, 1), (8718999798739, 1)], hprime := hprime_5109, heq := rfl },
  { C := 125067215, D := 65691648, P := 197379060917, Q := 187890554880, lo := 797878, hi := 1595752, k := 30939198748325, N0 := 609382052433855429827097314342711626075, pe := [(5, 2), (7, 1), (23, 1), (283, 1), (733, 1), (814709537, 1), (895840235120190948541, 1)], hprime := hprime_5110, heq := rfl },
  { C := 125067215, D := 65691648, P := 132685564357, Q := 126307036800, lo := 797898, hi := 1595794, k := 20797944037045, N0 := 275381559103261416143625819610976026955, pe := [(5, 1), (7, 1), (31, 1), (2012743, 1), (126100494983430316202814147361, 1)], hprime := hprime_5111, heq := rfl },
  { C := 125067215, D := 65691648, P := 12726101593, Q := 12114312336, lo := 7980695, hi := 15961386, k := 199433565961, N0 := 2533248442876605930076521823266752759, pe := [(7, 1), (17, 1), (23, 1), (139, 1), (5443, 1), (115679, 1), (372613, 1), (10778333, 1), (2633211401, 1)], hprime := hprime_5112, heq := rfl },
  { C := 125067215, D := 65691648, P := 197368831991, Q := 187880817600, lo := 798163, hi := 1596322, k := 30926545534535, N0 := 609318892853580573293908669794377089465, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (853, 1), (5297, 1), (9854187883681696751225518129, 1)], hprime := hprime_5113, heq := rfl },
  { C := 125067215, D := 65691648, P := 197365422349, Q := 187877571840, lo := 798258, hi := 1596513, k := 30922327796605, N0 := 609297840387548104713968865535663985795, pe := [(5, 1), (7, 1), (23, 1), (756891727189500751197476851597098119, 1)], hprime := hprime_5114, heq := rfl },
  { C := 125067215, D := 65691648, P := 197355193423, Q := 187867834560, lo := 798543, hi := 1597083, k := 30909674582815, N0 := 609234685171628149767518684531719900385, pe := [(5, 1), (7, 1), (23, 2), (1987, 1), (16560103137899129917445265262057, 1)], hprime := hprime_5115, heq := rfl },
  { C := 125067215, D := 65691648, P := 89551949941, Q := 85246963200, lo := 798732, hi := 1597461, k := 14022266422885, N0 := 125440447733196672061163197400691145115, pe := [(5, 1), (7, 1), (709, 1), (132011111, 1), (38292421423762557382373411, 1)], hprime := hprime_5116, heq := rfl },
  { C := 125067215, D := 65691648, P := 887906281, Q := 845222400, lo := 798797, hi := 1597590, k := 139019352985, N0 := 12331666134069492784972912049063015, pe := [(5, 1), (23, 1), (1515721, 1), (1134736854319, 1), (62346128436539, 1)], hprime := hprime_5117, heq := rfl },
  { C := 125067215, D := 65691648, P := 197344964497, Q := 187858097280, lo := 798829, hi := 1597655, k := 30897021369025, N0 := 609171533228974371011122351186068653375, pe := [(5, 3), (7, 1), (23, 1), (43, 1), (47, 1), (5009, 1), (14877986887, 1), (200975072768018249, 1)], hprime := hprime_5118, heq := rfl },
  { C := 125067215, D := 65691648, P := 197334735571, Q := 187848360000, lo := 799115, hi := 1598226, k := 30884368155235, N0 := 609108384559586768444779865498710244765, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (35407, 1), (108987768000961, 1), (3323378424989461, 1)], hprime := hprime_5119, heq := rfl },
  { C := 125067215, D := 65691648, P := 7768023917, Q := 7394587200, lo := 7993275, hi := 15986548, k := 121542830045, N0 := 943861171728858807684505283553105955, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (73, 1), (128173, 1), (872537647, 1), (13373329311812933, 1)], hprime := hprime_5120, heq := rfl },
  { C := 125067215, D := 65691648, P := 67991926757, Q := 64723384320, lo := 799339, hi := 1598676, k := 10638254346965, N0 := 72310638816902824481066076589963406635, pe := [(5, 1), (7, 1), (521, 1), (3965486088121898792490599209759441, 1)], hprime := hprime_5121, heq := rfl },
  { C := 125067215, D := 65691648, P := 32094750349, Q := 30551875200, lo := 799526, hi := 1599048, k := 5020486951165, N0 := 16112224519582157108903066615509720835, pe := [(5, 1), (7, 1), (23, 1), (5107, 1), (35281, 1), (5370517, 1), (21302707, 1), (970961457539, 1)], hprime := hprime_5122, heq := rfl },
  { C := 125067215, D := 65691648, P := 197317687361, Q := 187832131200, lo := 799592, hi := 1599180, k := 30863279465585, N0 := 609003144051198933478773161927096982415, pe := [(5, 1), (7, 1), (23, 1), (18838009, 1), (40159533036856392520616076667, 1)], hprime := hprime_5123, heq := rfl },
  { C := 125067215, D := 65691648, P := 132654750643, Q := 126277704000, lo := 799811, hi := 1599619, k := 20743392914755, N0 := 275253668807593172015828396114637165245, pe := [(5, 1), (7, 1), (41, 1), (59, 1), (173, 1), (18792436891372503601636261519961, 1)], hprime := hprime_5124, heq := rfl },
  { C := 125067215, D := 65691648, P := 197304048793, Q := 187819148160, lo := 799974, hi := 1599944, k := 30846408513865, N0 := 608918958191021017886075494386392049335, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (48514331, 1), (1364547477983, 1), (160933541530009, 1)], hprime := hprime_5125, heq := rfl },
  { C := 125067215, D := 65691648, P := 132651326897, Q := 126274444800, lo := 800024, hi := 1600045, k := 20737331678945, N0 := 275239460608305600406633844396355105055, pe := [(5, 1), (7, 1), (25657, 1), (767360469307, 1), (399426943337403740327, 1)], hprime := hprime_5126, heq := rfl },
  { C := 125067215, D := 65691648, P := 197293819867, Q := 187809410880, lo := 800260, hi := 1600518, k := 30833755300075, N0 := 608855822614698120079948399332204994325, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (683, 1), (4999, 1), (30485071, 1), (2231363383, 1), (50100709181, 1)], hprime := hprime_5127, heq := rfl },
  { C := 125067215, D := 65691648, P := 65115098617, Q := 61984782720, lo := 8006700, hi := 16013396, k := 1017118903465, N0 := 66320900997592674980571361944377570135, pe := [(5, 1), (7, 1), (739, 1), (9871391759, 1), (259752386949657988630961, 1)], hprime := hprime_5128, heq := rfl },
  { C := 125067215, D := 65691648, P := 67984994641, Q := 64716785280, lo := 801004, hi := 1602004, k := 10615070888065, N0 := 72295894520196460652783740057162379135, pe := [(5, 1), (7, 1), (7489, 1), (509408802031099, 1), (541446207222958351, 1)], hprime := hprime_5129, heq := rfl },
  { C := 125067215, D := 65691648, P := 132634208167, Q := 126258148800, lo := 801091, hi := 1602180, k := 20707025499895, N0 := 275168425112561108909009905148878244105, pe := [(5, 1), (7, 1), (37, 1), (47, 1), (383, 1), (86993, 1), (194119, 1), (149333633, 1), (4680822942529, 1)], hprime := hprime_5130, heq := rfl },
  { C := 125067215, D := 65691648, P := 51825206179, Q := 49333838400, lo := 801221, hi := 1602438, k := 8089715044915, N0 := 42011634383959012462454246943932059085, pe := [(5, 1), (7, 1), (1283, 1), (935566961005656663232474043957957, 1)], hprime := hprime_5131, heq := rfl },
  { C := 125067215, D := 65691648, P := 132630784421, Q := 126254889600, lo := 801305, hi := 1602608, k := 20700964264085, N0 := 275154219113550883919154881168169559915, pe := [(5, 1), (7, 1), (7861549117530025254832996604804844569, 1)], hprime := hprime_5132, heq := rfl },
  { C := 125067215, D := 65691648, P := 67981528583, Q := 64713485760, lo := 801838, hi := 1603674, k := 10603479158615, N0 := 72288522935599668780720608611726012585, pe := [(5, 1), (7, 1), (29543981, 1), (63178302422303, 1), (1106532919701617, 1)], hprime := hprime_5133, heq := rfl },
  { C := 125067215, D := 65691648, P := 197235855953, Q := 187754232960, lo := 801890, hi := 1603777, k := 30762053755265, N0 := 608498116177229471657356427570676407935, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (42239, 1), (4184881, 1), (1267133099, 1), (57199518090293, 1)], hprime := hprime_5134, heq := rfl },
  { C := 125067215, D := 65691648, P := 174568555937, Q := 166176420480, lo := 8019302, hi := 16038602, k := 2722531996625, N0 := 476671351412926668295889794788219849775, pe := [(5, 2), (7, 1), (23, 1), (227, 1), (25933, 1), (137339, 1), (54112681867, 1), (2706958575257, 1)], hprime := hprime_5135, heq := rfl },
  { C := 125067215, D := 65691648, P := 132620513183, Q := 126245112000, lo := 801948, hi := 1603892, k := 20682780556655, N0 := 275111603316797555568929336963616883345, pe := [(5, 1), (7, 1), (197, 1), (3652447, 1), (10924226968095486925698086113, 1)], hprime := hprime_5136, heq := rfl },
  { C := 125067215, D := 65691648, P := 89527835627, Q := 85224007680, lo := 802051, hi := 1604099, k := 13960481044475, N0 := 125372899630438211362728599865679185925, pe := [(5, 2), (7, 1), (137, 1), (280973879, 1), (18611402749684586779102117, 1)], hprime := hprime_5137, heq := rfl },
  { C := 125067215, D := 65691648, P := 8407868647, Q := 8003681280, lo := 802139, hi := 1604274, k := 1310933790775, N0 := 1105756080140095356161696823714631625, pe := [(5, 3), (7, 1), (4139, 1), (544897, 1), (19595353, 1), (28594884607902521, 1)], hprime := hprime_5138, heq := rfl },
  { C := 125067215, D := 65691648, P := 10703685869, Q := 10189132800, lo := 802195, hi := 1604387, k := 1668775023965, N0 := 1792066863289382409504244741211024035, pe := [(5, 1), (7, 1), (991, 1), (443093079683, 1), (116605099384530587317, 1)], hprime := hprime_5139, heq := rfl },
  { C := 125067215, D := 65691648, P := 7969683511, Q := 7586560800, lo := 802498, hi := 1604994, k := 1242056204935, N0 := 993504068046644465169329850595827065, pe := [(5, 1), (7, 2), (13, 1), (934014506334863, 1), (333969334900779623, 1)], hprime := hprime_5140, heq := rfl },
  { C := 125067215, D := 65691648, P := 197211988459, Q := 187731512640, lo := 802563, hi := 1605124, k := 30732529589755, N0 := 608350855841697280472870154597250736645, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (1913, 1), (1707067909425353, 1), (3259373468043031, 1)], hprime := hprime_5141, heq := rfl },
  { C := 125067215, D := 65691648, P := 89520945823, Q := 85217448960, lo := 803005, hi := 1606006, k := 13942828079215, N0 := 125353603513858254724999930523715331985, pe := [(5, 1), (7, 1), (8533516279, 1), (419701728088468641735225949, 1)], hprime := hprime_5142, heq := rfl },
  { C := 125067215, D := 65691648, P := 197184711323, Q := 187705546560, lo := 803334, hi := 1606666, k := 30698787686315, N0 := 608182580137149284195721017492430796885, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (47, 1), (33289, 1), (76603963, 1), (554097367, 1), (307468366727, 1)], hprime := hprime_5143, heq := rfl },
  { C := 125067215, D := 65691648, P := 89517500921, Q := 85214169600, lo := 803482, hi := 1606962, k := 13934001596585, N0 := 125343956012460115095011036559311427415, pe := [(5, 1), (7, 1), (281, 1), (2797, 1), (15311073896893, 1), (297598620867514669, 1)], hprime := hprime_5144, heq := rfl },
  { C := 125067215, D := 65691648, P := 15230909723, Q := 14498721600, lo := 803540, hi := 1607078, k := 2370622362155, N0 := 3628600754737284990514758694284389845, pe := [(5, 1), (23, 1), (10973, 1), (2204863, 1), (1304170455163527558257597, 1)], hprime := hprime_5145, heq := rfl },
  { C := 125067215, D := 65691648, P := 197174482397, Q := 187695809280, lo := 803624, hi := 1607245, k := 30686134472525, N0 := 608119482748931775273555478451660189875, pe := [(5, 3), (7, 1), (23, 1), (183125589054713, 1), (165007617511053366983, 1)], hprime := hprime_5146, heq := rfl },
  { C := 125067215, D := 65691648, P := 2010768289, Q := 1914105600, lo := 804215, hi := 1608427, k := 312704512465, N0 := 63242867520641366762769576395263535, pe := [(5, 1), (19, 1), (233, 1), (3813292772743, 1), (749258841703919087, 1)], hprime := hprime_5147, heq := rfl },
  { C := 125067215, D := 65691648, P := 132579428231, Q := 126206001600, lo := 804529, hi := 1609054, k := 20610045726935, N0 := 274941173133944441458120076209006817065, pe := [(5, 1), (7, 1), (31, 1), (163, 1), (50221, 1), (2863735447, 1), (10809464697163535069, 1)], hprime := hprime_5148, heq := rfl },
  { C := 125067215, D := 65691648, P := 197140385977, Q := 187663351680, lo := 804591, hi := 1609179, k := 30643957093225, N0 := 607909181761795795794503692514539777175, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (101, 1), (28214708963884919505031888661239, 1)], hprime := hprime_5149, heq := rfl },
  { C := 125067215, D := 65691648, P := 197130157051, Q := 187653614400, lo := 804881, hi := 1609760, k := 30631303879435, N0 := 607846098557731717029238159993038136565, pe := [(5, 1), (7, 1), (23, 1), (1439, 2), (10941810549053, 1), (33326290397455141, 1)], hprime := hprime_5150, heq := rfl },
  { C := 125067215, D := 65691648, P := 197099470273, Q := 187624402560, lo := 805755, hi := 1611506, k := 30593344238065, N0 := 607656868585136537873764648378290245135, pe := [(5, 1), (7, 1), (23, 1), (4554193910891, 1), (165749036529959335598377, 1)], hprime := hprime_5151, heq := rfl },
  { C := 125067215, D := 65691648, P := 44166004297, Q := 42042833280, lo := 805866, hi := 1611729, k := 6854401068025, N0 := 30511511166247366824585354453223994375, pe := [(5, 4), (7, 1), (17, 1), (59, 1), (67, 1), (401, 1), (258800762826429531674858113, 1)], hprime := hprime_5152, heq := rfl },
  { C := 125067215, D := 65691648, P := 67964198293, Q := 64696988160, lo := 806040, hi := 1612077, k := 10545520511365, N0 := 72251670650179609841185319594185651835, pe := [(5, 1), (7, 1), (19, 1), (43, 1), (24989, 1), (8428909, 1), (11996030202409565430593, 1)], hprime := hprime_5153, heq := rfl },
  { C := 125067215, D := 65691648, P := 197082422063, Q := 187608173760, lo := 806241, hi := 1612478, k := 30572255548415, N0 := 607551753551952123526488771707902454785, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (430589, 1), (48753684139, 1), (403949450209814923, 1)], hprime := hprime_5154, heq := rfl },
  { C := 125067215, D := 65691648, P := 132552038263, Q := 126179928000, lo := 806259, hi := 1612516, k := 20561555840455, N0 := 274827582349073653642107605540245119545, pe := [(5, 1), (7, 1), (317, 1), (5119, 1), (4838913750865034594710031146769, 1)], hprime := hprime_5155, heq := rfl },
  { C := 125067215, D := 65691648, P := 197079012421, Q := 187604928000, lo := 806338, hi := 1612673, k := 30568037810485, N0 := 607530731636403966053718212259922509515, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (44393915355235949291466438601382719, 1)], hprime := hprime_5156, heq := rfl },
  { C := 125067215, D := 65691648, P := 197072193137, Q := 187598436480, lo := 806533, hi := 1613062, k := 30559602334625, N0 := 607488688896396376504861709250060231775, pe := [(5, 2), (7, 1), (13, 1), (19, 1), (23, 1), (479, 1), (1051, 1), (6619, 1), (10159, 1), (2381791, 1), (7578620099527, 1)], hprime := hprime_5157, heq := rfl },
  { C := 125067215, D := 65691648, P := 29223616699, Q := 27818763840, lo := 806617, hi := 1613232, k := 4531173393355, N0 := 13358430106815695677885506959978069045, pe := [(5, 1), (7, 2), (402859, 1), (12693488040283, 1), (10662407821031353, 1)], hprime := hprime_5158, heq := rfl },
  { C := 125067215, D := 65691648, P := 10700862199, Q := 10186444800, lo := 806700, hi := 1613396, k := 1659018355015, N0 := 1791121468444851414414894087103372985, pe := [(5, 1), (7, 1), (421, 1), (11933, 1), (230203, 1), (328429, 1), (134732628201925181, 1)], hprime := hprime_5159, heq := rfl },
  { C := 125067215, D := 65691648, P := 197058554569, Q := 187585453440, lo := 806922, hi := 1613842, k := 30542731382905, N0 := 607404607780736098993887166774726127495, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (2186719511, 1), (9325827923619935022556537, 1)], hprime := hprime_5160, heq := rfl },
  { C := 125067215, D := 65691648, P := 28391762779, Q := 27026899200, lo := 807415, hi := 1614826, k := 4397845572715, N0 := 12608755156271701900799502183707579285, pe := [(5, 1), (7, 1), (17, 1), (21191185136591095631595801989424503, 1)], hprime := hprime_5161, heq := rfl },
  { C := 125067215, D := 65691648, P := 13110584717, Q := 12480325872, lo := 807483, hi := 1614963, k := 2030640680957, N0 := 2688633578730137777717393223459942403, pe := [(7, 1), (17, 1), (23, 1), (982328673266400357222284699839219, 1)], hprime := hprime_5162, heq := rfl },
  { C := 125067215, D := 65691648, P := 132531495787, Q := 126160372800, lo := 807563, hi := 1615122, k := 20525188425595, N0 := 274742404662361989115474946701687478405, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (32789, 1), (612283733289414061731416999117, 1)], hprime := hprime_5163, heq := rfl },
  { C := 125067215, D := 65691648, P := 132528072041, Q := 126157113600, lo := 807780, hi := 1615558, k := 20519127189785, N0 := 274728209664738497222317561408845674215, pe := [(5, 1), (7, 1), (1153, 1), (14197, 1), (479522866776731197566580680089, 1)], hprime := hprime_5164, heq := rfl },
  { C := 125067215, D := 65691648, P := 197027867791, Q := 187556241600, lo := 807801, hi := 1615598, k := 30504771741535, N0 := 607215446546730619829544455984127842465, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (27947, 1), (36287046843961, 1), (57215903168771803, 1)], hprime := hprime_5165, heq := rfl },
  { C := 125067215, D := 65691648, P := 197010819581, Q := 187540012800, lo := 808289, hi := 1616576, k := 30483683051885, N0 := 607110369701651594366230135327156500115, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (31019, 1), (776497, 1), (239019261319161767729671, 1)], hprime := hprime_5166, heq := rfl },
  { C := 125067215, D := 65691648, P := 196997181013, Q := 187527029760, lo := 808681, hi := 1617359, k := 30466812100165, N0 := 607026314772120726375686374118165103035, pe := [(5, 1), (7, 1), (23, 1), (184740282799, 1), (371793173077, 1), (10978641984269, 1)], hprime := hprime_5167, heq := rfl },
  { C := 125067215, D := 65691648, P := 89479606999, Q := 85178096640, lo := 808778, hi := 1617553, k := 13836910287655, N0 := 125237858000321481475652594040301462745, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (37, 1), (42961, 1), (5971042063295017658320512863, 1)], hprime := hprime_5168, heq := rfl },
  { C := 125067215, D := 65691648, P := 196986952087, Q := 187517292480, lo := 808975, hi := 1617947, k := 30454158886375, N0 := 606963277393783114271174708812763200025, pe := [(5, 2), (7, 1), (23, 1), (485186803819, 1), (310804681001857905341539, 1)], hprime := hprime_5169, heq := rfl },
  { C := 125067215, D := 65691648, P := 3682360183, Q := 3505339840, lo := 809299, hi := 1618595, k := 569064612295, N0 := 212099686517728662174248768606248505, pe := [(5, 1), (23, 1), (30465544777, 1), (60538720500627740334731, 1)], hprime := hprime_5170, heq := rfl },
  { C := 125067215, D := 65691648, P := 18349009579, Q := 17466926400, lo := 809371, hi := 1618739, k := 2835367561915, N0 := 5266386751090371777129082862287222085, pe := [(5, 1), (7, 1), (4733644117, 1), (31786967750261977814290843, 1)], hprime := hprime_5171, heq := rfl },
  { C := 125067215, D := 65691648, P := 67950334061, Q := 64683790080, lo := 809434, hi := 1618866, k := 10499153593565, N0 := 72222195586920243194493530231723129635, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1361, 1), (323927, 1), (64090163, 1), (85990283, 1), (176091889, 1)], hprime := hprime_5172, heq := rfl },
  { C := 125067215, D := 65691648, P := 65111632559, Q := 61981483200, lo := 8098570, hi := 16197137, k := 1005527174015, N0 := 66313840606523186335584555671150457985, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (103, 1), (313, 1), (1907, 1), (2998031, 1), (511133206252239847, 1)], hprime := hprime_5173, heq := rfl },
  { C := 125067215, D := 65691648, P := 196946036383, Q := 187478343360, lo := 810153, hi := 1620304, k := 30403546031215, N0 := 606711160613094427753666524174083971985, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (15017, 1), (1159843, 1), (458637479, 1), (720216190110283, 1)], hprime := hprime_5174, heq := rfl },
  { C := 125067215, D := 65691648, P := 10698603263, Q := 10184294400, lo := 810342, hi := 1620681, k := 1651213019855, N0 := 1790365332162194723119336504196388145, pe := [(5, 1), (7, 2), (37, 1), (1848881772007, 1), (106822985265179477519, 1)], hprime := hprime_5175, heq := rfl },
  { C := 125067215, D := 65691648, P := 15227082701, Q := 14495078400, lo := 810395, hi := 1620786, k := 2349981658685, N0 := 3626777451829652085657679885639717315, pe := [(5, 1), (23, 1), (11503, 1), (1929533351, 1), (1420887381157920219977, 1)], hprime := hprime_5176, heq := rfl },
  { C := 125067215, D := 65691648, P := 196928988173, Q := 187462114560, lo := 810646, hi := 1621288, k := 30382457341565, N0 := 606606127411564418157736838961017141635, pe := [(5, 1), (7, 1), (23, 1), (3011, 1), (168353, 1), (1486549233077309614199841229, 1)], hprime := hprime_5177, heq := rfl },
  { C := 125067215, D := 65691648, P := 89465827391, Q := 85164979200, lo := 810722, hi := 1621441, k := 13801604357135, N0 := 125199288042835115755212883619494650865, pe := [(5, 1), (7, 1), (173, 2), (119520281850699145840596920921891, 1)], hprime := hprime_5178, heq := rfl },
  { C := 125067215, D := 65691648, P := 196905120679, Q := 187439394240, lo := 811336, hi := 1622669, k := 30352933176055, N0 := 606459096204664560277019902068090158345, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (43, 1), (1067371, 1), (4413578317, 1), (218767105470589537, 1)], hprime := hprime_5179, heq := rfl },
  { C := 125067215, D := 65691648, P := 132469868359, Q := 126101707200, lo := 811501, hi := 1622998, k := 20416086181015, N0 := 274486950812211473831799968738656090985, pe := [(5, 1), (7, 1), (28661, 1), (224129, 1), (5884393, 1), (207473481994360072063, 1)], hprime := hprime_5180, heq := rfl },
  { C := 125067215, D := 65691648, P := 84587846159, Q := 80521405440, lo := 8117186, hi := 16234368, k := 1303304953055, N0 := 111918774278624482594934571507616621345, pe := [(5, 1), (7, 1), (16305130778546699, 1), (196114910609050057633, 1)], hprime := hprime_5181, heq := rfl },
  { C := 125067215, D := 65691648, P := 6678093371, Q := 6357052800, lo := 81174330, hi := 162348656, k := 10289097035, N0 := 697576653753366098589585850695734965, pe := [(5, 1), (7, 1), (23, 1), (257, 1), (561703, 1), (14998493, 1), (400229010810128371, 1)], hprime := hprime_5182, heq := rfl },
  { C := 125067215, D := 65691648, P := 44155458031, Q := 42032793600, lo := 812087, hi := 1624171, k := 6800269151935, N0 := 30496941113961387482085737091571872065, pe := [(5, 1), (7, 1), (31, 1), (28107779828535840997314043402370389, 1)], hprime := hprime_5183, heq := rfl },
  { C := 125067215, D := 65691648, P := 132459597121, Q := 126091929600, lo := 812161, hi := 1624319, k := 20397902473585, N0 := 274444386721975791036053326367077750415, pe := [(5, 1), (7, 1), (13, 1), (57580537260929, 1), (10475318658086156498297, 1)], hprime := hprime_5184, heq := rfl },
  { C := 125067215, D := 65691648, P := 196857385691, Q := 187393953600, lo := 812720, hi := 1625437, k := 30293884845035, N0 := 606165087254212388953132206701019218965, pe := [(5, 1), (7, 1), (23, 1), (857, 1), (280607, 1), (3131235384541269233605807687, 1)], hprime := hprime_5185, heq := rfl },
  { C := 125067215, D := 65691648, P := 196853976049, Q := 187390707840, lo := 812819, hi := 1625635, k := 30289667107105, N0 := 606144089342616190207423196747186755295, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (199, 1), (2081, 1), (68209, 1), (919210882397188368321641, 1)], hprime := hprime_5186, heq := rfl },
  { C := 125067215, D := 65691648, P := 132445902137, Q := 126078892800, lo := 813044, hi := 1626084, k := 20373657530345, N0 := 274387639735642022753516701259311173655, pe := [(5, 1), (7, 1), (19, 1), (4857287, 1), (624002243, 1), (136132864398734696627, 1)], hprime := hprime_5187, heq := rfl },
  { C := 125067215, D := 65691648, P := 8925079957, Q := 8496028800, lo := 813121, hi := 1626239, k := 1372780615045, N0 := 1245981870648215708872226998650808955, pe := [(5, 1), (7, 1), (17, 1), (37, 1), (46309, 1), (29853979, 1), (989827633, 1), (41358600419, 1)], hprime := hprime_5188, heq := rfl },
  { C := 125067215, D := 65691648, P := 196836927839, Q := 187374479040, lo := 813315, hi := 1626627, k := 30268578417455, N0 := 606039105240078823462301226408512500945, pe := [(5, 1), (7, 1), (23, 1), (1087, 1), (1151, 1), (7643, 1), (904933, 1), (152928661, 1), (568893181903, 1)], hprime := hprime_5189, heq := rfl },
  { C := 125067215, D := 65691648, P := 89445157979, Q := 85145303040, lo := 813657, hi := 1627310, k := 13748645461355, N0 := 125141444244442340952062132119844881045, pe := [(5, 1), (7, 1), (691, 1), (51831504354716633, 1), (99830042759647429, 1)], hprime := hprime_5190, heq := rfl },
  { C := 125067215, D := 65691648, P := 67933003771, Q := 64667292480, lo := 813720, hi := 1627437, k := 10441194946315, N0 := 72185360214191885517299345843107184885, pe := [(5, 1), (7, 1), (76828583776302377, 1), (26844681522019418543, 1)], hprime := hprime_5191, heq := rfl },
  { C := 125067215, D := 65691648, P := 132428783407, Q := 126062596800, lo := 814150, hi := 1628296, k := 20343351351295, N0 := 274316714253764862222869148890503112705, pe := [(5, 1), (7, 1), (1433, 1), (3735443, 1), (1464184893070451714997109777, 1)], hprime := hprime_5192, heq := rfl },
  { C := 125067215, D := 65691648, P := 7318919963, Q := 6967080960, lo := 814780, hi := 1629556, k := 1123443331115, N0 := 837879349697341228929506351042736085, pe := [(5, 1), (7, 1), (2564648055280303, 1), (9334384085201955977, 1)], hprime := hprime_5193, heq := rfl },
  { C := 125067215, D := 65691648, P := 196785783209, Q := 187325792640, lo := 814807, hi := 1629611, k := 30205312348505, N0 := 605724207486902993061166109697370377895, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (2229264649, 1), (4272581242918910320312909, 1)], hprime := hprime_5194, heq := rfl },
  { C := 125067215, D := 65691648, P := 10695779593, Q := 10181606400, lo := 814943, hi := 1629884, k := 1641456350905, N0 := 1789420386300083989969793201036577095, pe := [(5, 1), (7, 1), (6849499, 1), (7464238881038010392000070583, 1)], hprime := hprime_5195, heq := rfl },
  { C := 125067215, D := 65691648, P := 15224531353, Q := 14492649600, lo := 815031, hi := 1630059, k := 2336221189705, N0 := 3625562171114926355504987803752442295, pe := [(5, 1), (13, 1), (17, 2), (23, 2), (53, 1), (1710732201403, 1), (4023931559894417, 1)], hprime := hprime_5196, heq := rfl },
  { C := 125067215, D := 65691648, P := 132415088423, Q := 126049560000, lo := 815037, hi := 1630070, k := 20319106408055, N0 := 274259980469095173656369690208176791945, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (1283, 1), (28229, 1), (8381954969, 1), (116797796450460089, 1)], hprime := hprime_5197, heq := rfl },
  { C := 125067215, D := 65691648, P := 196772144641, Q := 187312809600, lo := 815206, hi := 1630408, k := 30188441396785, N0 := 605640248573179959978868546464968907215, pe := [(5, 1), (7, 1), (23, 1), (1621, 1), (30859, 1), (15040212950702293389465062117, 1)], hprime := hprime_5198, heq := rfl },
  { C := 125067215, D := 65691648, P := 132408240931, Q := 126043041600, lo := 815481, hi := 1630959, k := 20306983936435, N0 := 274231615777037675992459488604587007565, pe := [(5, 1), (7, 1), (571, 1), (13721872192996631273077782767304829, 1)], hprime := hprime_5199, heq := rfl }]
