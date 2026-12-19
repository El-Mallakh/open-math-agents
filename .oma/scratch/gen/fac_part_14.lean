-- fac_part_14.lean (t387): gap-table entries 5600..5999 (400 entries).
-- hprime_5600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_5600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (677, 1), (1057393, 1), (53909013611785284490864939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP677
  · exact FacP6.primeP1057393
  · exact FacP26.primeP53909013611785284490864939

private theorem hprime_5601 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (97, 1), (2032561, 1), (707962341721, 1), (1047888976389863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP6.primeP2032561
  · exact FacP15.primeP707962341721
  · exact FacP18.primeP1047888976389863

private theorem hprime_5602 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (28057, 1), (29803, 1), (146810597, 1), (7943139411176737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP28057
  · exact FacP2.primeP29803
  · exact FacP10.primeP146810597
  · exact FacP19.primeP7943139411176737

private theorem hprime_5603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (52783, 1), (88993, 1), (6208220423, 1), (533444185507823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP2.primeP52783
  · exact FacP3.primeP88993
  · exact FacP12.primeP6208220423
  · exact FacP18.primeP533444185507823

private theorem hprime_5604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149, 1), (133613460700686688773808965330043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP29.primeP133613460700686688773808965330043

private theorem hprime_5605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (7433, 1), (2287392882935467238164405080431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP7433
  · exact FacP28.primeP2287392882935467238164405080431

private theorem hprime_5606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (43, 1), (173, 1), (2389, 1), (697821953, 1), (1701396417258240163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP173
  · exact FacP0.primeP2389
  · exact FacP11.primeP697821953
  · exact FacP21.primeP1701396417258240163

private theorem hprime_5607 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (337795259, 1), (33295932247100334616150589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP10.primeP337795259
  · exact FacP26.primeP33295932247100334616150589

private theorem hprime_5608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (35281, 1), (1304493831390289662416559093277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP2.primeP35281
  · exact FacP28.primeP1304493831390289662416559093277

private theorem hprime_5609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19463, 1), (7078009927, 1), (367608870037645890977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP19463
  · exact FacP12.primeP7078009927
  · exact FacP23.primeP367608870037645890977

private theorem hprime_5610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (33151, 1), (210541440497, 1), (64769551217425983289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP33151
  · exact FacP14.primeP210541440497
  · exact FacP22.primeP64769551217425983289

private theorem hprime_5611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (431, 1), (2687, 1), (5851, 1), (52307161, 1), (2062052634549165829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP431
  · exact FacP0.primeP2687
  · exact FacP0.primeP5851
  · exact FacP9.primeP52307161
  · exact FacP21.primeP2062052634549165829

private theorem hprime_5612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19403, 1), (46187, 1), (25625527, 1), (40930753, 1), (2307366847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP19403
  · exact FacP2.primeP46187
  · exact FacP8.primeP25625527
  · exact FacP9.primeP40930753
  · exact FacP12.primeP2307366847

private theorem hprime_5613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2657, 1), (4547, 1), (6133, 1), (82171, 1), (120036303856041399917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2657
  · exact FacP0.primeP4547
  · exact FacP0.primeP6133
  · exact FacP3.primeP82171
  · exact FacP23.primeP120036303856041399917

private theorem hprime_5614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6679, 1), (7583, 1), (11670518322620516208481803749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6679
  · exact FacP0.primeP7583
  · exact FacP27.primeP11670518322620516208481803749

private theorem hprime_5615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (854386963559579, 1), (12764825634523935803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP18.primeP854386963559579
  · exact FacP22.primeP12764825634523935803

private theorem hprime_5616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (35111, 1), (1361441, 1), (2512007, 1), (29378511561631837747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP35111
  · exact FacP6.primeP1361441
  · exact FacP6.primeP2512007
  · exact FacP22.primeP29378511561631837747

private theorem hprime_5617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (24229, 1), (38231, 1), (10801789654280415051349183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP1.primeP24229
  · exact FacP2.primeP38231
  · exact FacP26.primeP10801789654280415051349183

private theorem hprime_5618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (23, 1), (14401, 1), (175515853289428388258437357597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP14401
  · exact FacP28.primeP175515853289428388258437357597

private theorem hprime_5619 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (73, 1), (541, 1), (4383174702554119804386609963719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP73
  · exact FacP0.primeP541
  · exact FacP29.primeP4383174702554119804386609963719

private theorem hprime_5620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (106441, 1), (1937339, 1), (5160577969, 1), (1922648267531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP106441
  · exact FacP6.primeP1937339
  · exact FacP12.primeP5160577969
  · exact FacP16.primeP1922648267531

private theorem hprime_5621 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1583, 1), (18869, 1), (20269, 1), (1165180402094877383169797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1583
  · exact FacP1.primeP18869
  · exact FacP1.primeP20269
  · exact FacP25.primeP1165180402094877383169797

private theorem hprime_5622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (105899, 1), (884899, 1), (174134089, 1), (72905160358743443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP105899
  · exact FacP5.primeP884899
  · exact FacP10.primeP174134089
  · exact FacP20.primeP72905160358743443

private theorem hprime_5623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4168471137343, 1), (175214056324343450263739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP4168471137343
  · exact FacP25.primeP175214056324343450263739

private theorem hprime_5624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21788021, 1), (214208053, 1), (10761906791, 1), (14540267143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21788021
  · exact FacP10.primeP214208053
  · exact FacP13.primeP10761906791
  · exact FacP13.primeP14540267143

private theorem hprime_5625 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (34127, 1), (4279882026103251746775737502977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP34127
  · exact FacP29.primeP4279882026103251746775737502977

private theorem hprime_5626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (79, 1), (25673, 1), (3565881661171656752720567711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP1.primeP25673
  · exact FacP27.primeP3565881661171656752720567711

private theorem hprime_5627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (109, 1), (175625035969, 1), (12942174114302186412853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP109
  · exact FacP14.primeP175625035969
  · exact FacP24.primeP12942174114302186412853

private theorem hprime_5628 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (293, 1), (4677282466517, 1), (55440186156310951789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP293
  · exact FacP16.primeP4677282466517
  · exact FacP22.primeP55440186156310951789

private theorem hprime_5629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (103, 1), (13367, 1), (2634515402839, 1), (5487412822192523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP103
  · exact FacP1.primeP13367
  · exact FacP16.primeP2634515402839
  · exact FacP19.primeP5487412822192523

private theorem hprime_5630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16920263246927, 1), (2991682311015762514039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP16920263246927
  · exact FacP24.primeP2991682311015762514039

private theorem hprime_5631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (347, 1), (2103345915405322701967935505628951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP30.primeP2103345915405322701967935505628951

private theorem hprime_5632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1523, 1), (4801, 1), (17622221, 1), (15838428777318372879167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1523
  · exact FacP0.primeP4801
  · exact FacP8.primeP17622221
  · exact FacP24.primeP15838428777318372879167

private theorem hprime_5633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (523, 1), (11317, 1), (6583827398253408678040986311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP523
  · exact FacP1.primeP11317
  · exact FacP27.primeP6583827398253408678040986311

private theorem hprime_5634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (283145339, 1), (74500819308119075427496753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP10.primeP283145339
  · exact FacP26.primeP74500819308119075427496753

private theorem hprime_5635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (71, 1), (4793, 1), (4623941007791892050816348393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP71
  · exact FacP0.primeP4793
  · exact FacP27.primeP4623941007791892050816348393

private theorem hprime_5636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (37, 1), (341743, 1), (4950567854143827544122394391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP4.primeP341743
  · exact FacP27.primeP4950567854143827544122394391

private theorem hprime_5637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3622499, 1), (145009586454424897648681570429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3622499
  · exact FacP28.primeP145009586454424897648681570429

private theorem hprime_5638 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2663, 1), (4643, 1), (105319, 1), (14856534618853311719551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2663
  · exact FacP0.primeP4643
  · exact FacP3.primeP105319
  · exact FacP24.primeP14856534618853311719551

private theorem hprime_5639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (397, 1), (22174951402892513, 1), (400438947440305801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP397
  · exact FacP20.primeP22174951402892513
  · exact FacP21.primeP400438947440305801

private theorem hprime_5640 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (2791, 1), (160098454325533, 1), (65306215610502173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2791
  · exact FacP18.primeP160098454325533
  · exact FacP20.primeP65306215610502173

private theorem hprime_5641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1051, 1), (63467, 1), (12971477343883321496084376043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1051
  · exact FacP2.primeP63467
  · exact FacP27.primeP12971477343883321496084376043

private theorem hprime_5642 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (23, 2), (53, 1), (708116414716517745589411008071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP28.primeP708116414716517745589411008071

private theorem hprime_5643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (2786740702087, 1), (45138490926474923813713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP16.primeP2786740702087
  · exact FacP24.primeP45138490926474923813713

private theorem hprime_5644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (437134669, 1), (877255979, 1), (118398436557298669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP11.primeP437134669
  · exact FacP11.primeP877255979
  · exact FacP20.primeP118398436557298669

private theorem hprime_5645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (178435918172566513625452163555565299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP178435918172566513625452163555565299

private theorem hprime_5646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (2047583861, 1), (6718372196148582492078769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP12.primeP2047583861
  · exact FacP26.primeP6718372196148582492078769

private theorem hprime_5647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 2), (277, 1), (1716619, 1), (132978581, 1), (126254415537311183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP277
  · exact FacP6.primeP1716619
  · exact FacP10.primeP132978581
  · exact FacP20.primeP126254415537311183

private theorem hprime_5648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (56152613447519, 1), (52565331910856741491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP17.primeP56152613447519
  · exact FacP22.primeP52565331910856741491

private theorem hprime_5649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (53569, 1), (25705310473, 1), (3189099790055777921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP2.primeP53569
  · exact FacP13.primeP25705310473
  · exact FacP21.primeP3189099790055777921

private theorem hprime_5650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (1063, 1), (339091, 1), (457829, 1), (207299032894064000719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP1063
  · exact FacP4.primeP339091
  · exact FacP5.primeP457829
  · exact FacP23.primeP207299032894064000719

private theorem hprime_5651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (233, 1), (61829137, 1), (1367055475105571360219389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP233
  · exact FacP9.primeP61829137
  · exact FacP25.primeP1367055475105571360219389

private theorem hprime_5652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (307, 1), (311, 1), (1031, 1), (4099, 1), (1462721263496962206234403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP0.primeP311
  · exact FacP0.primeP1031
  · exact FacP0.primeP4099
  · exact FacP25.primeP1462721263496962206234403

private theorem hprime_5653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (673, 1), (76039, 1), (11526732860554694751179888953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP673
  · exact FacP3.primeP76039
  · exact FacP27.primeP11526732860554694751179888953

private theorem hprime_5654 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (79, 1), (2789, 1), (24547, 1), (304743007895122732862831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP2789
  · exact FacP1.primeP24547
  · exact FacP25.primeP304743007895122732862831

private theorem hprime_5655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (194847699201119016673646503730983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP194847699201119016673646503730983

private theorem hprime_5656 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (11743, 1), (53509440581, 1), (231832304949819227543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11743
  · exact FacP14.primeP53509440581
  · exact FacP23.primeP231832304949819227543

private theorem hprime_5657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109097, 1), (70274443894516336097370270533251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP109097
  · exact FacP29.primeP70274443894516336097370270533251

private theorem hprime_5658 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (173, 1), (4547531, 1), (118916783213, 1), (311366589673889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP7.primeP4547531
  · exact FacP14.primeP118916783213
  · exact FacP18.primeP311366589673889

private theorem hprime_5659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (229, 1), (1123, 1), (1295748919, 1), (830083498812797057863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP229
  · exact FacP0.primeP1123
  · exact FacP11.primeP1295748919
  · exact FacP23.primeP830083498812797057863

private theorem hprime_5660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (43671568192007647, 1), (4281364174128634577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP20.primeP43671568192007647
  · exact FacP22.primeP4281364174128634577

private theorem hprime_5661 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (557, 1), (1508693969526079830676026237889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP28.primeP1508693969526079830676026237889

private theorem hprime_5662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (81199, 1), (25112918203443183037976360720119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP81199
  · exact FacP29.primeP25112918203443183037976360720119

private theorem hprime_5663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (29, 1), (191, 1), (1877, 1), (166183, 1), (136758071, 1), (5299699683823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP191
  · exact FacP0.primeP1877
  · exact FacP4.primeP166183
  · exact FacP10.primeP136758071
  · exact FacP16.primeP5299699683823

private theorem hprime_5664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3521965616815703714494158280659714797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3521965616815703714494158280659714797

private theorem hprime_5665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (53, 1), (10292681226829470444525182665741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP29.primeP10292681226829470444525182665741

private theorem hprime_5666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11503, 1), (63288985012508825027397739056403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11503
  · exact FacP29.primeP63288985012508825027397739056403

private theorem hprime_5667 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (16357372677731, 1), (8901032714908224324017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP16357372677731
  · exact FacP24.primeP8901032714908224324017

private theorem hprime_5668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 2), (1709, 1), (151883, 1), (695311151, 1), (10565201512254251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP1709
  · exact FacP3.primeP151883
  · exact FacP11.primeP695311151
  · exact FacP19.primeP10565201512254251

private theorem hprime_5669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (771348411395503, 1), (200661035341848963601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP771348411395503
  · exact FacP23.primeP200661035341848963601

private theorem hprime_5670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (2502637, 1), (80775110651999, 1), (224307465772003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP6.primeP2502637
  · exact FacP17.primeP80775110651999
  · exact FacP18.primeP224307465772003

private theorem hprime_5671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (139, 1), (378209206549006572539630125140877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP139
  · exact FacP29.primeP378209206549006572539630125140877

private theorem hprime_5672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6361, 1), (70657, 1), (846779, 1), (5693780830214975629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6361
  · exact FacP3.primeP70657
  · exact FacP5.primeP846779
  · exact FacP22.primeP5693780830214975629

private theorem hprime_5673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (2571306737778752249171304425511029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP30.primeP2571306737778752249171304425511029

private theorem hprime_5674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1277, 1), (15406143064445681, 1), (389451067236110447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1277
  · exact FacP20.primeP15406143064445681
  · exact FacP21.primeP389451067236110447

private theorem hprime_5675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1303, 1), (3529, 1), (7039, 1), (10870061, 1), (43995840303419633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1303
  · exact FacP0.primeP3529
  · exact FacP0.primeP7039
  · exact FacP8.primeP10870061
  · exact FacP20.primeP43995840303419633

private theorem hprime_5676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (11761151, 1), (64291680769, 1), (3174307427499203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP11761151
  · exact FacP14.primeP64291680769
  · exact FacP19.primeP3174307427499203

private theorem hprime_5677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (229, 1), (396947351904894417121983899617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP229
  · exact FacP28.primeP396947351904894417121983899617

private theorem hprime_5678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3331, 1), (19688993, 1), (151081002067, 1), (773146134311917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3331
  · exact FacP8.primeP19688993
  · exact FacP14.primeP151081002067
  · exact FacP18.primeP773146134311917

private theorem hprime_5679 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (79, 1), (7687, 1), (269183, 1), (30691511729528049864161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP79
  · exact FacP0.primeP7687
  · exact FacP4.primeP269183
  · exact FacP24.primeP30691511729528049864161

private theorem hprime_5680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (269, 1), (4567, 1), (359339193885527, 1), (659672260324393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP269
  · exact FacP0.primeP4567
  · exact FacP18.primeP359339193885527
  · exact FacP18.primeP659672260324393

private theorem hprime_5681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (1301, 1), (1053421, 1), (439853399, 1), (656584039289879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP0.primeP1301
  · exact FacP6.primeP1053421
  · exact FacP11.primeP439853399
  · exact FacP18.primeP656584039289879

private theorem hprime_5682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (189886231277317, 1), (351964465859802559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP18.primeP189886231277317
  · exact FacP21.primeP351964465859802559

private theorem hprime_5683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (3333971, 1), (5321217163127419410233887469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP7.primeP3333971
  · exact FacP27.primeP5321217163127419410233887469

private theorem hprime_5684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (137382127, 1), (13775175346195396621646280043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP137382127
  · exact FacP27.primeP13775175346195396621646280043

private theorem hprime_5685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (51421, 1), (5135910998978152131955457481563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP2.primeP51421
  · exact FacP29.primeP5135910998978152131955457481563

private theorem hprime_5686 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (89, 1), (1019, 1), (54311, 1), (25694117413, 1), (1149033167131033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP1019
  · exact FacP2.primeP54311
  · exact FacP13.primeP25694117413
  · exact FacP19.primeP1149033167131033

private theorem hprime_5687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (19, 1), (23, 1), (157091863542281, 1), (43874934966968797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP18.primeP157091863542281
  · exact FacP20.primeP43874934966968797

private theorem hprime_5688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3848161, 1), (201804514361, 1), (9860093238015702211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3848161
  · exact FacP14.primeP201804514361
  · exact FacP22.primeP9860093238015702211

private theorem hprime_5689 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (708648511697332067719360799640691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP708648511697332067719360799640691

private theorem hprime_5690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (197569, 1), (10757683882606245954360577739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP4.primeP197569
  · exact FacP27.primeP10757683882606245954360577739

private theorem hprime_5691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (60917, 1), (138227550293933, 1), (18172753945526473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP60917
  · exact FacP18.primeP138227550293933
  · exact FacP20.primeP18172753945526473

private theorem hprime_5692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (726910741721325835199191611754787987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP726910741721325835199191611754787987

private theorem hprime_5693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50544869648419419227929561180336069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP50544869648419419227929561180336069

private theorem hprime_5694 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (418927, 1), (3364736021, 1), (5449240427, 1), (18921835343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP418927
  · exact FacP12.primeP3364736021
  · exact FacP12.primeP5449240427
  · exact FacP13.primeP18921835343

private theorem hprime_5695 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (733, 1), (444449, 1), (193261751, 1), (107896227365785301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP733
  · exact FacP5.primeP444449
  · exact FacP10.primeP193261751
  · exact FacP20.primeP107896227365785301

private theorem hprime_5696 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (15791, 1), (271071601, 1), (27569652979813731694069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15791
  · exact FacP10.primeP271071601
  · exact FacP24.primeP27569652979813731694069

private theorem hprime_5697 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (89, 1), (10826593, 1), (488175389111, 1), (1496189350653017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP8.primeP10826593
  · exact FacP15.primeP488175389111
  · exact FacP19.primeP1496189350653017

private theorem hprime_5698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (6037, 1), (306661, 1), (24278801, 1), (706654867664489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP6037
  · exact FacP4.primeP306661
  · exact FacP8.primeP24278801
  · exact FacP18.primeP706654867664489

private theorem hprime_5699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1553, 1), (132511, 1), (1402477, 1), (132583632316616759851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1553
  · exact FacP3.primeP132511
  · exact FacP6.primeP1402477
  · exact FacP23.primeP132583632316616759851

private theorem hprime_5700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (10139, 1), (19458377317379033477640745079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP1.primeP10139
  · exact FacP27.primeP19458377317379033477640745079

private theorem hprime_5701 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (28837, 1), (173687, 1), (1261218104197586545195807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP28837
  · exact FacP4.primeP173687
  · exact FacP25.primeP1261218104197586545195807

private theorem hprime_5702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (208895234087, 1), (92936893524703886621123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP208895234087
  · exact FacP24.primeP92936893524703886621123

private theorem hprime_5703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1393863896306677464295767115395839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP1393863896306677464295767115395839

private theorem hprime_5704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (67922108357, 1), (8666837890119519526198877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP14.primeP67922108357
  · exact FacP26.primeP8666837890119519526198877

private theorem hprime_5705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (479, 1), (2767, 1), (25633, 1), (5287739, 1), (896367907, 1), (2357405483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP479
  · exact FacP0.primeP2767
  · exact FacP1.primeP25633
  · exact FacP7.primeP5287739
  · exact FacP11.primeP896367907
  · exact FacP12.primeP2357405483

private theorem hprime_5706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (5475193, 1), (393733121, 1), (1193889421, 1), (80407893829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP7.primeP5475193
  · exact FacP10.primeP393733121
  · exact FacP11.primeP1193889421
  · exact FacP14.primeP80407893829

private theorem hprime_5707 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13337, 1), (157810170433, 1), (24471799780632023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13337
  · exact FacP14.primeP157810170433
  · exact FacP20.primeP24471799780632023

private theorem hprime_5708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (975127682593, 1), (48586621370563045633189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP15.primeP975127682593
  · exact FacP24.primeP48586621370563045633189

private theorem hprime_5709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (150656651, 1), (1589527078681265173931891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP10.primeP150656651
  · exact FacP25.primeP1589527078681265173931891

private theorem hprime_5710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (37, 1), (47, 1), (709, 1), (24954910142393764750795493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP0.primeP709
  · exact FacP26.primeP24954910142393764750795493

private theorem hprime_5711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7873, 1), (1049707, 1), (65609767, 1), (1338961726287520381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7873
  · exact FacP6.primeP1049707
  · exact FacP9.primeP65609767
  · exact FacP21.primeP1338961726287520381

private theorem hprime_5712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (89, 1), (4457, 1), (17744953, 1), (4453999003, 1), (798498444061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP89
  · exact FacP0.primeP4457
  · exact FacP8.primeP17744953
  · exact FacP12.primeP4453999003
  · exact FacP15.primeP798498444061

private theorem hprime_5713 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (92927, 1), (255006293, 1), (211810812562803913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP3.primeP92927
  · exact FacP10.primeP255006293
  · exact FacP20.primeP211810812562803913

private theorem hprime_5714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (61857799, 1), (510188624379187679172608069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP61857799
  · exact FacP27.primeP510188624379187679172608069

private theorem hprime_5715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8144057, 1), (939225385600727792796027905243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP8144057
  · exact FacP28.primeP939225385600727792796027905243

private theorem hprime_5716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (61, 1), (571, 1), (2903, 1), (1037534788649, 1), (3244560906313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP61
  · exact FacP0.primeP571
  · exact FacP0.primeP2903
  · exact FacP15.primeP1037534788649
  · exact FacP16.primeP3244560906313

private theorem hprime_5717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3517047100362817393269657156112810001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3517047100362817393269657156112810001

private theorem hprime_5718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (113, 1), (82392913, 1), (13467586054489047885319213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP9.primeP82392913
  · exact FacP26.primeP13467586054489047885319213

private theorem hprime_5719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (15441657585594730104560023207076131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP15441657585594730104560023207076131

private theorem hprime_5720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23057, 1), (70322301493566860021807342221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP1.primeP23057
  · exact FacP28.primeP70322301493566860021807342221

private theorem hprime_5721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2341, 1), (245356981451, 1), (1263459407241447006839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2341
  · exact FacP14.primeP245356981451
  · exact FacP23.primeP1263459407241447006839

private theorem hprime_5722 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (17, 1), (23, 1), (341496980410547788539961246919231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP341496980410547788539961246919231

private theorem hprime_5723 : ∀ q e, (q, e) ∈ [(17, 1), (23, 1), (97, 1), (167, 1), (1944600074333745035424513089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP167
  · exact FacP27.primeP1944600074333745035424513089

private theorem hprime_5724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30022747, 1), (67836343878678035580212036563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP30022747
  · exact FacP28.primeP67836343878678035580212036563

private theorem hprime_5725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1014953, 1), (843560731451, 1), (847346242729114801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1014953
  · exact FacP15.primeP843560731451
  · exact FacP21.primeP847346242729114801

private theorem hprime_5726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (743, 1), (2617, 1), (15731, 1), (628253850344928262936777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP743
  · exact FacP0.primeP2617
  · exact FacP1.primeP15731
  · exact FacP25.primeP628253850344928262936777

private theorem hprime_5727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (13685332624535114779725623142154163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP30.primeP13685332624535114779725623142154163

private theorem hprime_5728 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (331, 1), (188477732987, 1), (2325186810097897417589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP14.primeP188477732987
  · exact FacP23.primeP2325186810097897417589

private theorem hprime_5729 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (9439, 1), (199621, 1), (92535859699, 1), (5581783935037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP9439
  · exact FacP4.primeP199621
  · exact FacP14.primeP92535859699
  · exact FacP16.primeP5581783935037

private theorem hprime_5730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2836267220337379, 1), (2695480156893273005909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP2836267220337379
  · exact FacP23.primeP2695480156893273005909

private theorem hprime_5731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (5233, 1), (313741007, 1), (1318949436479084416001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP5233
  · exact FacP10.primeP313741007
  · exact FacP23.primeP1318949436479084416001

private theorem hprime_5732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (121609, 1), (45853627, 1), (81788016469763492335927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP121609
  · exact FacP9.primeP45853627
  · exact FacP24.primeP81788016469763492335927

private theorem hprime_5733 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 2), (7561, 1), (13130860243, 1), (52859801080956209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP7561
  · exact FacP13.primeP13130860243
  · exact FacP20.primeP52859801080956209

private theorem hprime_5734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (114217, 1), (28583760181, 1), (1190037607323209027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP114217
  · exact FacP13.primeP28583760181
  · exact FacP21.primeP1190037607323209027

private theorem hprime_5735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (94907, 1), (133812471329775827645616957317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP3.primeP94907
  · exact FacP28.primeP133812471329775827645616957317

private theorem hprime_5736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2543, 1), (7237, 1), (95191, 1), (53436451, 1), (212381309623837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2543
  · exact FacP0.primeP7237
  · exact FacP3.primeP95191
  · exact FacP9.primeP53436451
  · exact FacP18.primeP212381309623837

private theorem hprime_5737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (75958639969, 1), (100606070860081089394098031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP75958639969
  · exact FacP26.primeP100606070860081089394098031

private theorem hprime_5738 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (702972439245327451280499585805494893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP702972439245327451280499585805494893

private theorem hprime_5739 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1481, 1), (8311, 1), (11776898163689449971603314347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1481
  · exact FacP0.primeP8311
  · exact FacP27.primeP11776898163689449971603314347

private theorem hprime_5740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (14767226591494485624489938155202657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP14767226591494485624489938155202657

private theorem hprime_5741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (661, 1), (24197, 1), (110567, 1), (671361255106350985601203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP661
  · exact FacP1.primeP24197
  · exact FacP3.primeP110567
  · exact FacP25.primeP671361255106350985601203

private theorem hprime_5742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 2), (864049, 1), (75439000919, 1), (25440883435300187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP5.primeP864049
  · exact FacP14.primeP75439000919
  · exact FacP20.primeP25440883435300187

private theorem hprime_5743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12047627, 1), (199253679368827, 1), (3182750044185007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP12047627
  · exact FacP18.primeP199253679368827
  · exact FacP19.primeP3182750044185007

private theorem hprime_5744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (421, 1), (1401179867939579602151361643350497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP421
  · exact FacP30.primeP1401179867939579602151361643350497

private theorem hprime_5745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (289531638481, 1), (174389238636182228179289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP289531638481
  · exact FacP25.primeP174389238636182228179289

private theorem hprime_5746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (14170867, 1), (19075120984257670262709830449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP14170867
  · exact FacP27.primeP19075120984257670262709830449

private theorem hprime_5747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (48399539, 1), (272824843, 1), (9487411419937721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP9.primeP48399539
  · exact FacP10.primeP272824843
  · exact FacP19.primeP9487411419937721

private theorem hprime_5748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (43, 1), (179, 1), (4349, 1), (8243, 1), (748167344404953636320471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP43
  · exact FacP0.primeP179
  · exact FacP0.primeP4349
  · exact FacP0.primeP8243
  · exact FacP25.primeP748167344404953636320471

private theorem hprime_5749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2097645135452791, 1), (1675102208352892941407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP2097645135452791
  · exact FacP23.primeP1675102208352892941407

private theorem hprime_5750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (163, 1), (19558289, 1), (1479088162560702384504767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP8.primeP19558289
  · exact FacP25.primeP1479088162560702384504767

private theorem hprime_5751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (6963259, 1), (21773201, 1), (462181534400160696229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP7.primeP6963259
  · exact FacP8.primeP21773201
  · exact FacP23.primeP462181534400160696229

private theorem hprime_5752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (29, 1), (1097, 1), (161732494939, 1), (575563804457353487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1097
  · exact FacP14.primeP161732494939
  · exact FacP21.primeP575563804457353487

private theorem hprime_5753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (37, 1), (349, 1), (338777, 1), (2170018419168405830119421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP0.primeP349
  · exact FacP4.primeP338777
  · exact FacP25.primeP2170018419168405830119421

private theorem hprime_5754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (23819148107, 1), (1321724916158771491158427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP23819148107
  · exact FacP25.primeP1321724916158771491158427

private theorem hprime_5755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (291817, 1), (118573748543, 1), (1331074945396499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP4.primeP291817
  · exact FacP14.primeP118573748543
  · exact FacP19.primeP1331074945396499

private theorem hprime_5756 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (313, 1), (99318911, 1), (7597928599, 1), (613066538541649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP9.primeP99318911
  · exact FacP12.primeP7597928599
  · exact FacP18.primeP613066538541649

private theorem hprime_5757 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (41, 1), (1606457, 1), (1863893, 1), (6461821, 1), (104895432209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP6.primeP1606457
  · exact FacP6.primeP1863893
  · exact FacP7.primeP6461821
  · exact FacP14.primeP104895432209

private theorem hprime_5758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2699, 1), (164513, 1), (246523, 1), (5183183, 1), (6191772545020537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2699
  · exact FacP4.primeP164513
  · exact FacP4.primeP246523
  · exact FacP7.primeP5183183
  · exact FacP19.primeP6191772545020537

private theorem hprime_5759 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (37, 1), (887, 1), (95330761, 1), (360070031, 1), (34541165419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP887
  · exact FacP9.primeP95330761
  · exact FacP10.primeP360070031
  · exact FacP13.primeP34541165419

private theorem hprime_5760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (5431, 1), (3176986003, 1), (5219492021, 1), (5965305077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP5431
  · exact FacP12.primeP3176986003
  · exact FacP12.primeP5219492021
  · exact FacP12.primeP5965305077

private theorem hprime_5761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (43, 1), (199, 1), (34439, 1), (1828423, 1), (4917229137931549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP199
  · exact FacP2.primeP34439
  · exact FacP6.primeP1828423
  · exact FacP19.primeP4917229137931549

private theorem hprime_5762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (131, 1), (353866846614709, 1), (240079428105787867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP18.primeP353866846614709
  · exact FacP20.primeP240079428105787867

private theorem hprime_5763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (211, 1), (4161811, 1), (57164198557631182287307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP211
  · exact FacP7.primeP4161811
  · exact FacP24.primeP57164198557631182287307

private theorem hprime_5764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (101, 1), (30334674451, 1), (3526193921974459643071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP101
  · exact FacP13.primeP30334674451
  · exact FacP24.primeP3526193921974459643071

private theorem hprime_5765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (93042607954694143, 1), (7779096216291363193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP93042607954694143
  · exact FacP22.primeP7779096216291363193

private theorem hprime_5766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (41, 1), (2551, 1), (490927, 1), (7824130163335241962898977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP2551
  · exact FacP5.primeP490927
  · exact FacP26.primeP7824130163335241962898977

private theorem hprime_5767 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (187055112707, 1), (630645648537352460081093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP187055112707
  · exact FacP25.primeP630645648537352460081093

private theorem hprime_5768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14783, 1), (48943494961917257430331028756773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14783
  · exact FacP29.primeP48943494961917257430331028756773

private theorem hprime_5769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (881, 1), (136739, 1), (3550667, 1), (6513677, 1), (776818738429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP881
  · exact FacP3.primeP136739
  · exact FacP7.primeP3550667
  · exact FacP7.primeP6513677
  · exact FacP15.primeP776818738429

private theorem hprime_5770 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (20981367306296375970007423272930157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP20981367306296375970007423272930157

private theorem hprime_5771 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (71, 1), (23753, 1), (26852671, 1), (74295531870026510257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP71
  · exact FacP1.primeP23753
  · exact FacP8.primeP26852671
  · exact FacP22.primeP74295531870026510257

private theorem hprime_5772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5167, 1), (309313, 1), (1273005080415509772412042691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5167
  · exact FacP4.primeP309313
  · exact FacP27.primeP1273005080415509772412042691

private theorem hprime_5773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (723327147773600854748826585365107627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP723327147773600854748826585365107627

private theorem hprime_5774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7631099538710582964074350301269168321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7631099538710582964074350301269168321

private theorem hprime_5775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (210773, 1), (1679981, 1), (15228637, 1), (9358463490087559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP210773
  · exact FacP6.primeP1679981
  · exact FacP8.primeP15228637
  · exact FacP19.primeP9358463490087559

private theorem hprime_5776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (723301582525632691002862454211757613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP723301582525632691002862454211757613

private theorem hprime_5777 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (325459, 1), (444449502631720790944852975151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP325459
  · exact FacP28.primeP444449502631720790944852975151

private theorem hprime_5778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (983, 1), (3572037817827187309328087509782973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP983
  · exact FacP30.primeP3572037817827187309328087509782973

private theorem hprime_5779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (571, 1), (581957969, 1), (50257698749, 1), (1056156991073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP571
  · exact FacP11.primeP581957969
  · exact FacP14.primeP50257698749
  · exact FacP15.primeP1056156991073

private theorem hprime_5780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (723148200525551755454769979344680249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP723148200525551755454769979344680249

private theorem hprime_5781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (271, 1), (2507767948432929899557109356957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP271
  · exact FacP28.primeP2507767948432929899557109356957

private theorem hprime_5782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (28610777133937, 1), (6726829250935818443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP17.primeP28610777133937
  · exact FacP22.primeP6726829250935818443

private theorem hprime_5783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (421, 1), (10729, 1), (3648263, 1), (10429807, 1), (145060375756579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP421
  · exact FacP1.primeP10729
  · exact FacP7.primeP3648263
  · exact FacP8.primeP10429807
  · exact FacP18.primeP145060375756579

private theorem hprime_5784 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (98713, 1), (39590329420186309795320995701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP3.primeP98713
  · exact FacP28.primeP39590329420186309795320995701

private theorem hprime_5785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (353, 1), (112555381139, 1), (52297918326957480487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP353
  · exact FacP14.primeP112555381139
  · exact FacP22.primeP52297918326957480487

private theorem hprime_5786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1042043, 1), (2557757, 1), (271243640691884630120167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1042043
  · exact FacP6.primeP2557757
  · exact FacP25.primeP271243640691884630120167

private theorem hprime_5787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (30293, 1), (37084141, 1), (643401176368049343699941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP30293
  · exact FacP9.primeP37084141
  · exact FacP25.primeP643401176368049343699941

private theorem hprime_5788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (17443304563582797503634923141548939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP17443304563582797503634923141548939

private theorem hprime_5789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (305093, 1), (5181758339, 1), (6438477580700282581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP4.primeP305093
  · exact FacP12.primeP5181758339
  · exact FacP22.primeP6438477580700282581

private theorem hprime_5790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (2029, 1), (7624930722731516491306038959857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2029
  · exact FacP29.primeP7624930722731516491306038959857

private theorem hprime_5791 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (2726835817394706092680349169908363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP30.primeP2726835817394706092680349169908363

private theorem hprime_5792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1493, 1), (3449, 1), (30091, 1), (233297, 1), (14634649, 1), (717021714667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1493
  · exact FacP0.primeP3449
  · exact FacP2.primeP30091
  · exact FacP4.primeP233297
  · exact FacP8.primeP14634649
  · exact FacP15.primeP717021714667

private theorem hprime_5793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (589758208316941891661813433776795153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP589758208316941891661813433776795153

private theorem hprime_5794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (8118368934516792494638648483944337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP30.primeP8118368934516792494638648483944337

private theorem hprime_5795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (633978611235373, 1), (12027381164972429708407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP633978611235373
  · exact FacP24.primeP12027381164972429708407

private theorem hprime_5796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (47, 1), (123517, 1), (2916737, 1), (29610592232084279266427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP3.primeP123517
  · exact FacP7.primeP2916737
  · exact FacP24.primeP29610592232084279266427

private theorem hprime_5797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 2), (2657, 1), (5333, 1), (18147035044024910104016423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP0.primeP5333
  · exact FacP26.primeP18147035044024910104016423

private theorem hprime_5798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (701, 1), (2195666687593, 1), (24697432179434846177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP701
  · exact FacP16.primeP2195666687593
  · exact FacP22.primeP24697432179434846177

private theorem hprime_5799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (89, 1), (17839, 1), (7578729821709258618970536989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP89
  · exact FacP1.primeP17839
  · exact FacP27.primeP7578729821709258618970536989

private theorem hprime_5800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2504237272963, 1), (288382082117628296242519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP2504237272963
  · exact FacP25.primeP288382082117628296242519

private theorem hprime_5801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (1289, 1), (5807947765445342730290381341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP1289
  · exact FacP27.primeP5807947765445342730290381341

private theorem hprime_5802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (199, 1), (91249, 1), (3515047, 1), (240723340681214117737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP199
  · exact FacP3.primeP91249
  · exact FacP7.primeP3515047
  · exact FacP23.primeP240723340681214117737

private theorem hprime_5803 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (23, 1), (2680283, 1), (236503621217, 1), (2900616771658357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP6.primeP2680283
  · exact FacP14.primeP236503621217
  · exact FacP19.primeP2900616771658357

private theorem hprime_5804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (197, 1), (701, 1), (1427, 1), (36272783, 1), (34398183459337403879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP197
  · exact FacP0.primeP701
  · exact FacP0.primeP1427
  · exact FacP9.primeP36272783
  · exact FacP22.primeP34398183459337403879

private theorem hprime_5805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (163, 1), (7907, 1), (87254579296227280134310469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP163
  · exact FacP0.primeP7907
  · exact FacP26.primeP87254579296227280134310469

private theorem hprime_5806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2033288520999368652456076837496401121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2033288520999368652456076837496401121

private theorem hprime_5807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (7443563, 1), (9234647, 1), (89201327036435235697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP7.primeP7443563
  · exact FacP8.primeP9234647
  · exact FacP23.primeP89201327036435235697

private theorem hprime_5808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (313, 1), (1483039, 1), (1555224914144622602917191551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP6.primeP1483039
  · exact FacP27.primeP1555224914144622602917191551

private theorem hprime_5809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (1531, 1), (189433, 1), (611109025212949363467838439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP1531
  · exact FacP4.primeP189433
  · exact FacP27.primeP611109025212949363467838439

private theorem hprime_5810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1406493619, 1), (2494367204864025031987792363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1406493619
  · exact FacP27.primeP2494367204864025031987792363

private theorem hprime_5811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (2234577382152546965770637968783351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP2234577382152546965770637968783351

private theorem hprime_5812 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 1), (5051, 1), (6872897, 1), (696913978115097953528441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP5051
  · exact FacP7.primeP6872897
  · exact FacP25.primeP696913978115097953528441

private theorem hprime_5813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (419, 1), (120350449741367610388278264828523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP419
  · exact FacP29.primeP120350449741367610388278264828523

private theorem hprime_5814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (146255964903599777, 1), (4934094899903743439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP146255964903599777
  · exact FacP22.primeP4934094899903743439

private theorem hprime_5815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (710089, 1), (70026773, 1), (14512051776558250793797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP710089
  · exact FacP9.primeP70026773
  · exact FacP24.primeP14512051776558250793797

private theorem hprime_5816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (88385678508820705291816163403870347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP88385678508820705291816163403870347

private theorem hprime_5817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (219627613, 1), (30205166776052897050658980859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP219627613
  · exact FacP28.primeP30205166776052897050658980859

private theorem hprime_5818 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (144292414398664097648930869618337113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP144292414398664097648930869618337113

private theorem hprime_5819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (479, 1), (33247, 1), (44108708764332534032560427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP479
  · exact FacP2.primeP33247
  · exact FacP26.primeP44108708764332534032560427

private theorem hprime_5820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (10093346469017289571174620155515021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP10093346469017289571174620155515021

private theorem hprime_5821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (101, 1), (7225286490892913, 1), (10191056619437783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP101
  · exact FacP19.primeP7225286490892913
  · exact FacP19.primeP10191056619437783

private theorem hprime_5822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (8689, 1), (65101, 1), (167572934443360067205911753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP8689
  · exact FacP2.primeP65101
  · exact FacP26.primeP167572934443360067205911753

private theorem hprime_5823 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (397, 1), (9743, 1), (213821, 1), (597730097, 1), (17166392478461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP1.primeP9743
  · exact FacP4.primeP213821
  · exact FacP11.primeP597730097
  · exact FacP17.primeP17166392478461

private theorem hprime_5824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (61, 1), (251, 1), (122453536651, 1), (90352820786405550473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP251
  · exact FacP14.primeP122453536651
  · exact FacP23.primeP90352820786405550473

private theorem hprime_5825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (14923, 1), (880048705153, 1), (684362232553609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP1.primeP14923
  · exact FacP15.primeP880048705153
  · exact FacP18.primeP684362232553609

private theorem hprime_5826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 2), (89, 1), (4357, 1), (11684823653308799398677990269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP89
  · exact FacP0.primeP4357
  · exact FacP27.primeP11684823653308799398677990269

private theorem hprime_5827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (101, 1), (233, 1), (4637, 1), (8311, 1), (15005379934538480984551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP101
  · exact FacP0.primeP233
  · exact FacP0.primeP4637
  · exact FacP0.primeP8311
  · exact FacP24.primeP15005379934538480984551

private theorem hprime_5828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1759360420809899, 1), (333001732201992438049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP19.primeP1759360420809899
  · exact FacP23.primeP333001732201992438049

private theorem hprime_5829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12227, 1), (22595924151197635255725218265709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP12227
  · exact FacP29.primeP22595924151197635255725218265709

private theorem hprime_5830 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 1), (173, 1), (3491, 1), (103349, 1), (387458565189802536757727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP173
  · exact FacP0.primeP3491
  · exact FacP3.primeP103349
  · exact FacP25.primeP387458565189802536757727

private theorem hprime_5831 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (41, 1), (156255346543, 1), (1731612968052417440909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP14.primeP156255346543
  · exact FacP23.primeP1731612968052417440909

private theorem hprime_5832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (418843, 1), (3445671013555157, 1), (5276564466793111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP418843
  · exact FacP19.primeP3445671013555157
  · exact FacP19.primeP5276564466793111

private theorem hprime_5833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (59, 1), (111489377, 1), (89195274547, 1), (77306906285671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP10.primeP111489377
  · exact FacP14.primeP89195274547
  · exact FacP17.primeP77306906285671

private theorem hprime_5834 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 2), (41154034693, 1), (11080668695894468227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP41154034693
  · exact FacP22.primeP11080668695894468227

private theorem hprime_5835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1511, 1), (5039254475724259888716256766630363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1511
  · exact FacP30.primeP5039254475724259888716256766630363

private theorem hprime_5836 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (239, 1), (145863449490886653459091475099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP239
  · exact FacP28.primeP145863449490886653459091475099

private theorem hprime_5837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (1699, 1), (160357, 1), (44844712228185308124871897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP1699
  · exact FacP3.primeP160357
  · exact FacP26.primeP44844712228185308124871897

private theorem hprime_5838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (27691, 1), (142699, 1), (94848666387509334871391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP27691
  · exact FacP3.primeP142699
  · exact FacP24.primeP94848666387509334871391

private theorem hprime_5839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9419, 1), (18507494153, 1), (43672694209707770716213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP9419
  · exact FacP13.primeP18507494153
  · exact FacP24.primeP43672694209707770716213

private theorem hprime_5840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (997, 1), (29344223, 1), (17118997981766775602553407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP997
  · exact FacP9.primeP29344223
  · exact FacP26.primeP17118997981766775602553407

private theorem hprime_5841 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (283, 1), (509326007434827874082875915278463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP30.primeP509326007434827874082875915278463

private theorem hprime_5842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (373, 1), (278237, 1), (33778211850936825439440978277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP373
  · exact FacP4.primeP278237
  · exact FacP28.primeP33778211850936825439440978277

private theorem hprime_5843 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (30727, 1), (208621013, 1), (243958739, 1), (1176794546261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP2.primeP30727
  · exact FacP10.primeP208621013
  · exact FacP10.primeP243958739
  · exact FacP15.primeP1176794546261

private theorem hprime_5844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7669, 1), (72103, 1), (302723, 1), (4304193331138311854993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7669
  · exact FacP3.primeP72103
  · exact FacP4.primeP302723
  · exact FacP24.primeP4304193331138311854993

private theorem hprime_5845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (34271032337, 1), (222074399073275027387175251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP34271032337
  · exact FacP26.primeP222074399073275027387175251

private theorem hprime_5846 : ∀ q e, (q, e) ∈ [(5, 1), (41, 1), (1907532477389936007191288473159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP41
  · exact FacP28.primeP1907532477389936007191288473159

private theorem hprime_5847 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (167801, 1), (3344216219, 1), (55673627578883759723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP4.primeP167801
  · exact FacP12.primeP3344216219
  · exact FacP22.primeP55673627578883759723

private theorem hprime_5848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6247, 1), (14003450287, 1), (19676388229, 1), (418489950889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6247
  · exact FacP13.primeP14003450287
  · exact FacP13.primeP19676388229
  · exact FacP15.primeP418489950889

private theorem hprime_5849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (179340469958144300180698349131621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP29.primeP179340469958144300180698349131621

private theorem hprime_5850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (229, 1), (32075471, 1), (292653987047, 1), (1630407025344407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP229
  · exact FacP9.primeP32075471
  · exact FacP15.primeP292653987047
  · exact FacP19.primeP1630407025344407

private theorem hprime_5851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (772459, 1), (4372687321, 1), (9968487619786287653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP5.primeP772459
  · exact FacP12.primeP4372687321
  · exact FacP22.primeP9968487619786287653

private theorem hprime_5852 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (144037202420641781832146903403748973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP144037202420641781832146903403748973

private theorem hprime_5853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12392761, 1), (58107267979075027803889954783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP12392761
  · exact FacP28.primeP58107267979075027803889954783

private theorem hprime_5854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2031408240418986739353526073641665311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2031408240418986739353526073641665311

private theorem hprime_5855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (59, 1), (1104619, 1), (126441565501, 1), (156320866565371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP59
  · exact FacP6.primeP1104619
  · exact FacP14.primeP126441565501
  · exact FacP18.primeP156320866565371

private theorem hprime_5856 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (28277, 1), (1633147144116964685307064550417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP28277
  · exact FacP28.primeP1633147144116964685307064550417

private theorem hprime_5857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (421, 1), (32309, 1), (2152798919699, 1), (24588266608592237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP421
  · exact FacP2.primeP32309
  · exact FacP16.primeP2152798919699
  · exact FacP20.primeP24588266608592237

private theorem hprime_5858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1571, 1), (43889, 1), (25777234643, 1), (405077411451317147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1571
  · exact FacP2.primeP43889
  · exact FacP13.primeP25777234643
  · exact FacP21.primeP405077411451317147

private theorem hprime_5859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5213881756461353, 1), (1459013747320208819777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP5213881756461353
  · exact FacP23.primeP1459013747320208819777

private theorem hprime_5860 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (541974911, 1), (7483671257, 1), (239524236064147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP541974911
  · exact FacP12.primeP7483671257
  · exact FacP18.primeP239524236064147

private theorem hprime_5861 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (1423, 1), (882017, 1), (124923607, 1), (147693449, 1), (4323166747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1423
  · exact FacP5.primeP882017
  · exact FacP10.primeP124923607
  · exact FacP10.primeP147693449
  · exact FacP12.primeP4323166747

private theorem hprime_5862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (227, 1), (145679, 1), (275546422258721078905035689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP227
  · exact FacP3.primeP145679
  · exact FacP27.primeP275546422258721078905035689

private theorem hprime_5863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (61, 1), (2331997, 1), (2825951, 1), (46948820041234987679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP61
  · exact FacP6.primeP2331997
  · exact FacP6.primeP2825951
  · exact FacP22.primeP46948820041234987679

private theorem hprime_5864 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (5081, 1), (82037, 1), (345247900053335618689051699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5081
  · exact FacP3.primeP82037
  · exact FacP27.primeP345247900053335618689051699

private theorem hprime_5865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5419, 1), (218675854476195736385054434437779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5419
  · exact FacP29.primeP218675854476195736385054434437779

private theorem hprime_5866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (397, 1), (171531313, 1), (364241626739754603113821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP397
  · exact FacP10.primeP171531313
  · exact FacP25.primeP364241626739754603113821

private theorem hprime_5867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (883, 1), (17327654626792017061707779759417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP883
  · exact FacP29.primeP17327654626792017061707779759417

private theorem hprime_5868 : ∀ q e, (q, e) ∈ [(7, 1), (23, 1), (13099, 1), (18129762553769, 1), (1005903618014579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP13099
  · exact FacP17.primeP18129762553769
  · exact FacP18.primeP1005903618014579

private theorem hprime_5869 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (59, 1), (3331, 1), (38977746967, 1), (13680730311994191269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP3331
  · exact FacP13.primeP38977746967
  · exact FacP22.primeP13680730311994191269

private theorem hprime_5870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5791, 1), (490602221, 1), (1551897901, 1), (163064623007303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5791
  · exact FacP11.primeP490602221
  · exact FacP11.primeP1551897901
  · exact FacP18.primeP163064623007303

private theorem hprime_5871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (127, 1), (227, 1), (1201, 1), (2713, 1), (3049, 1), (3779, 1), (15773, 1), (2243790846677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP127
  · exact FacP0.primeP227
  · exact FacP0.primeP1201
  · exact FacP0.primeP2713
  · exact FacP0.primeP3049
  · exact FacP0.primeP3779
  · exact FacP1.primeP15773
  · exact FacP16.primeP2243790846677

private theorem hprime_5872 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (28746249246550724115895761693962881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP28746249246550724115895761693962881

private theorem hprime_5873 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (29, 1), (187948841276479, 1), (178160983975862957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP18.primeP187948841276479
  · exact FacP20.primeP178160983975862957

private theorem hprime_5874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (53, 1), (347, 1), (831297343170592011787031318377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP28.primeP831297343170592011787031318377

private theorem hprime_5875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (317, 1), (838657, 1), (10419896895307, 1), (58350638128031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP317
  · exact FacP5.primeP838657
  · exact FacP16.primeP10419896895307
  · exact FacP17.primeP58350638128031

private theorem hprime_5876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (115163, 1), (4162243, 1), (9570557, 1), (11491050340309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP3.primeP115163
  · exact FacP7.primeP4162243
  · exact FacP8.primeP9570557
  · exact FacP16.primeP11491050340309

private theorem hprime_5877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50351799510865294906086243885687853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP50351799510865294906086243885687853

private theorem hprime_5878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15661, 1), (49745321, 1), (9750641337121616607175823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP15661
  · exact FacP9.primeP49745321
  · exact FacP26.primeP9750641337121616607175823

private theorem hprime_5879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7349, 1), (3924498018131, 1), (5277300532979871313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7349
  · exact FacP16.primeP3924498018131
  · exact FacP22.primeP5277300532979871313

private theorem hprime_5880 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (229, 1), (627424826028525837538610623686613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP30.primeP627424826028525837538610623686613

private theorem hprime_5881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (69310186520087, 1), (109593559123908053514967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP69310186520087
  · exact FacP25.primeP109593559123908053514967

private theorem hprime_5882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (417643, 1), (81739201, 1), (202218851, 1), (960702441148829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP417643
  · exact FacP9.primeP81739201
  · exact FacP10.primeP202218851
  · exact FacP18.primeP960702441148829

private theorem hprime_5883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (434065831, 1), (222613562021553222739801171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP434065831
  · exact FacP26.primeP222613562021553222739801171

private theorem hprime_5884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6869, 1), (19235599, 1), (55940182703, 1), (6811545628379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP6869
  · exact FacP8.primeP19235599
  · exact FacP14.primeP55940182703
  · exact FacP16.primeP6811545628379

private theorem hprime_5885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (199, 1), (1237, 1), (3083, 1), (55249, 1), (1039784201, 1), (101434533443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP199
  · exact FacP0.primeP1237
  · exact FacP0.primeP3083
  · exact FacP2.primeP55249
  · exact FacP11.primeP1039784201
  · exact FacP14.primeP101434533443

private theorem hprime_5886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21684217, 1), (3734017867, 1), (8870004120530407567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21684217
  · exact FacP12.primeP3734017867
  · exact FacP22.primeP8870004120530407567

private theorem hprime_5887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (59, 1), (3478678574804287925386871389127273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP30.primeP3478678574804287925386871389127273

private theorem hprime_5888 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (3592088685485119, 1), (8691582677091968839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP19.primeP3592088685485119
  · exact FacP22.primeP8691582677091968839

private theorem hprime_5889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1627737427, 1), (441130591634997179997439987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1627737427
  · exact FacP27.primeP441130591634997179997439987

private theorem hprime_5890 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (118803717821, 1), (336002039551, 1), (719489011777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP118803717821
  · exact FacP15.primeP336002039551
  · exact FacP15.primeP719489011777

private theorem hprime_5891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (113, 1), (5399, 1), (11621, 1), (6121667837, 1), (79410189782593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP113
  · exact FacP0.primeP5399
  · exact FacP1.primeP11621
  · exact FacP12.primeP6121667837
  · exact FacP17.primeP79410189782593

private theorem hprime_5892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (4723, 1), (13777331, 1), (69145613124622715386781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP4723
  · exact FacP8.primeP13777331
  · exact FacP24.primeP69145613124622715386781

private theorem hprime_5893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (223, 1), (58067, 1), (4360032647, 1), (38275582272761989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP223
  · exact FacP2.primeP58067
  · exact FacP12.primeP4360032647
  · exact FacP20.primeP38275582272761989

private theorem hprime_5894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (809, 1), (201718688070239, 1), (5283447496174354777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP809
  · exact FacP18.primeP201718688070239
  · exact FacP22.primeP5283447496174354777

private theorem hprime_5895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67213, 1), (1097699, 1), (1502779259, 1), (6474125560295191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP67213
  · exact FacP6.primeP1097699
  · exact FacP11.primeP1502779259
  · exact FacP19.primeP6474125560295191

private theorem hprime_5896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1459, 1), (59915983, 1), (10192419674897818864741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1459
  · exact FacP9.primeP59915983
  · exact FacP24.primeP10192419674897818864741

private theorem hprime_5897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1527899, 1), (39378550827047, 1), (9704316729888877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP6.primeP1527899
  · exact FacP17.primeP39378550827047
  · exact FacP19.primeP9704316729888877

private theorem hprime_5898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (367, 1), (713066722573590767463280686913757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP367
  · exact FacP30.primeP713066722573590767463280686913757

private theorem hprime_5899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (127, 1), (1753, 1), (54749543, 1), (838238057226335719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP127
  · exact FacP0.primeP1753
  · exact FacP9.primeP54749543
  · exact FacP21.primeP838238057226335719

private theorem hprime_5900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (859, 1), (7549, 1), (72822149, 1), (7021301323, 1), (216303659029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP859
  · exact FacP0.primeP7549
  · exact FacP9.primeP72822149
  · exact FacP12.primeP7021301323
  · exact FacP14.primeP216303659029

private theorem hprime_5901 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (200362425310206059, 1), (715830900511128343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP200362425310206059
  · exact FacP21.primeP715830900511128343

private theorem hprime_5902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50319657073199895140963612412407017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP50319657073199895140963612412407017

private theorem hprime_5903 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (137, 1), (4658264137648798510052460468556411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP30.primeP4658264137648798510052460468556411

private theorem hprime_5904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1307, 1), (3931, 1), (3848623, 1), (8012890031, 1), (22075312691479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1307
  · exact FacP0.primeP3931
  · exact FacP7.primeP3848623
  · exact FacP12.primeP8012890031
  · exact FacP17.primeP22075312691479

private theorem hprime_5905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (2039, 1), (2932756754434404379603591286473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP2039
  · exact FacP29.primeP2932756754434404379603591286473

private theorem hprime_5906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (43, 1), (1373, 1), (5669, 1), (810389, 1), (76533469, 1), (13958498539333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP1373
  · exact FacP0.primeP5669
  · exact FacP5.primeP810389
  · exact FacP9.primeP76533469
  · exact FacP17.primeP13958498539333

private theorem hprime_5907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (4992583, 1), (114482419, 1), (32930388624717392381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP7.primeP4992583
  · exact FacP10.primeP114482419
  · exact FacP22.primeP32930388624717392381

private theorem hprime_5908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7823, 1), (1037835457, 1), (88289667219282875831687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7823
  · exact FacP11.primeP1037835457
  · exact FacP24.primeP88289667219282875831687

private theorem hprime_5909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (26258310738157, 1), (1613617235212914774281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP17.primeP26258310738157
  · exact FacP23.primeP1613617235212914774281

private theorem hprime_5910 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (15923, 1), (999931, 1), (1800655030123590529597703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15923
  · exact FacP5.primeP999931
  · exact FacP25.primeP1800655030123590529597703

private theorem hprime_5911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (119953, 1), (351396532713638430750270841117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP119953
  · exact FacP28.primeP351396532713638430750270841117

private theorem hprime_5912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (73, 1), (569, 1), (6451, 1), (3882947, 1), (5887867003041803623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP73
  · exact FacP0.primeP569
  · exact FacP0.primeP6451
  · exact FacP7.primeP3882947
  · exact FacP22.primeP5887867003041803623

private theorem hprime_5913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (263, 1), (166658385342912685144656675576293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP0.primeP263
  · exact FacP29.primeP166658385342912685144656675576293

private theorem hprime_5914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (599, 1), (25724282628409, 1), (3264591780995697689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP599
  · exact FacP17.primeP25724282628409
  · exact FacP21.primeP3264591780995697689

private theorem hprime_5915 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (16007, 1), (10221527011, 1), (11881416439, 1), (16052125073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP1.primeP16007
  · exact FacP13.primeP10221527011
  · exact FacP13.primeP11881416439
  · exact FacP13.primeP16052125073

private theorem hprime_5916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (331, 1), (2936065471, 1), (3597355485857945741352607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP331
  · exact FacP12.primeP2936065471
  · exact FacP25.primeP3597355485857945741352607

private theorem hprime_5917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (716288285014358180192404597145847763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP716288285014358180192404597145847763

private theorem hprime_5918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4517, 1), (3864097, 1), (434326923233585422321000913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4517
  · exact FacP7.primeP3864097
  · exact FacP27.primeP434326923233585422321000913

private theorem hprime_5919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (69918975470515259878656969560412439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP69918975470515259878656969560412439

private theorem hprime_5920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3709, 1), (801089677, 1), (28281912403, 1), (13359629576621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3709
  · exact FacP11.primeP801089677
  · exact FacP13.primeP28281912403
  · exact FacP17.primeP13359629576621

private theorem hprime_5921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (26141813, 1), (289972173931484530799906776831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP26141813
  · exact FacP28.primeP289972173931484530799906776831

private theorem hprime_5922 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (47, 1), (7264841, 1), (409523920014880984080200579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP7.primeP7264841
  · exact FacP27.primeP409523920014880984080200579

private theorem hprime_5923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (9049, 1), (1040183, 1), (24179656536186140377499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP9049
  · exact FacP6.primeP1040183
  · exact FacP24.primeP24179656536186140377499

private theorem hprime_5924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (499, 1), (1871, 1), (6863669, 1), (16378693, 1), (27240847397131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP499
  · exact FacP0.primeP1871
  · exact FacP7.primeP6863669
  · exact FacP8.primeP16378693
  · exact FacP17.primeP27240847397131

private theorem hprime_5925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (971, 1), (79159, 1), (4838546191, 1), (1584464498077509721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP971
  · exact FacP3.primeP79159
  · exact FacP12.primeP4838546191
  · exact FacP21.primeP1584464498077509721

private theorem hprime_5926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (320153, 1), (133343154761, 1), (16773384790030059589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP320153
  · exact FacP14.primeP133343154761
  · exact FacP22.primeP16773384790030059589

private theorem hprime_5927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (313, 1), (13223400244216249017978579656827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP313
  · exact FacP29.primeP13223400244216249017978579656827

private theorem hprime_5928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (766937, 1), (1161423541246518865337193739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP766937
  · exact FacP27.primeP1161423541246518865337193739

private theorem hprime_5929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (3952937, 1), (2574774439, 1), (7986344664443723309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP7.primeP3952937
  · exact FacP12.primeP2574774439
  · exact FacP22.primeP7986344664443723309

private theorem hprime_5930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (73191504382720127, 1), (544179514023136241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP73191504382720127
  · exact FacP21.primeP544179514023136241

private theorem hprime_5931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (27743447, 1), (1121896406581479436956955139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP27743447
  · exact FacP27.primeP1121896406581479436956955139

private theorem hprime_5932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (205585665114712316866608541228344067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP205585665114712316866608541228344067

private theorem hprime_5933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1319, 1), (42473, 1), (17966231, 1), (568718351, 1), (1250497328351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1319
  · exact FacP2.primeP42473
  · exact FacP8.primeP17966231
  · exact FacP11.primeP568718351
  · exact FacP15.primeP1250497328351

private theorem hprime_5934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181063, 1), (2197357, 1), (210849487733, 1), (79039755835987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP181063
  · exact FacP6.primeP2197357
  · exact FacP14.primeP210849487733
  · exact FacP17.primeP79039755835987

private theorem hprime_5935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (2833, 1), (7297, 1), (1624201, 1), (1096761961, 1), (195082874803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2833
  · exact FacP0.primeP7297
  · exact FacP6.primeP1624201
  · exact FacP11.primeP1096761961
  · exact FacP14.primeP195082874803

private theorem hprime_5936 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (89, 1), (1607713, 1), (1000414312072682569921425419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP6.primeP1607713
  · exact FacP27.primeP1000414312072682569921425419

private theorem hprime_5937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (3401264270265857, 1), (9403472500080071129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP19.primeP3401264270265857
  · exact FacP22.primeP9403472500080071129

private theorem hprime_5938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7355861, 1), (97293550878609659226979020407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7355861
  · exact FacP28.primeP97293550878609659226979020407

private theorem hprime_5939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (102523, 1), (188863, 1), (36960168823270225337273537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP102523
  · exact FacP4.primeP188863
  · exact FacP26.primeP36960168823270225337273537

private theorem hprime_5940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (479, 1), (347746991303, 1), (12169144856716841672333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP479
  · exact FacP15.primeP347746991303
  · exact FacP24.primeP12169144856716841672333

private theorem hprime_5941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (1373, 1), (455219, 1), (11715718108726948265534863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP1373
  · exact FacP5.primeP455219
  · exact FacP26.primeP11715718108726948265534863

private theorem hprime_5942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (914191909, 1), (13003364683, 1), (60188902429834967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP914191909
  · exact FacP13.primeP13003364683
  · exact FacP20.primeP60188902429834967

private theorem hprime_5943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37, 1), (233, 1), (2482190094766974806696569534723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP233
  · exact FacP28.primeP2482190094766974806696569534723

private theorem hprime_5944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (67, 1), (1035624330163, 1), (448209625481945579999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP15.primeP1035624330163
  · exact FacP23.primeP448209625481945579999

private theorem hprime_5945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3499823, 1), (476549149, 1), (22458604761701899277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3499823
  · exact FacP11.primeP476549149
  · exact FacP22.primeP22458604761701899277

private theorem hprime_5946 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (29, 1), (3055041623169391, 1), (352099190371888789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP19.primeP3055041623169391
  · exact FacP21.primeP352099190371888789

private theorem hprime_5947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3493322720430499439514576526424052287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3493322720430499439514576526424052287

private theorem hprime_5948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (17328213520100181400498152203600279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP17328213520100181400498152203600279

private theorem hprime_5949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50271462658805521004985694528821763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP50271462658805521004985694528821763

private theorem hprime_5950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (2113, 1), (1723912816727117416040641515091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP2113
  · exact FacP28.primeP1723912816727117416040641515091

private theorem hprime_5951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29111247547, 1), (417946361159, 1), (1661566793881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP29111247547
  · exact FacP15.primeP417946361159
  · exact FacP15.primeP1661566793881

private theorem hprime_5952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (953247697, 1), (1769422134223, 1), (4488555695007077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP953247697
  · exact FacP15.primeP1769422134223
  · exact FacP19.primeP4488555695007077

private theorem hprime_5953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (1870777391692943, 1), (60742545480840049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP19.primeP1870777391692943
  · exact FacP20.primeP60742545480840049

private theorem hprime_5954 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (23, 1), (59, 1), (661, 1), (50605031, 1), (3523077991, 1), (241907771579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP661
  · exact FacP9.primeP50605031
  · exact FacP12.primeP3523077991
  · exact FacP14.primeP241907771579

private theorem hprime_5955 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (17, 1), (23, 1), (367, 1), (191507, 1), (6903109, 1), (5831553983324117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP367
  · exact FacP4.primeP191507
  · exact FacP7.primeP6903109
  · exact FacP19.primeP5831553983324117

private theorem hprime_5956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (181, 1), (317, 1), (2579, 1), (4622714610606072632018321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP181
  · exact FacP0.primeP317
  · exact FacP0.primeP2579
  · exact FacP26.primeP4622714610606072632018321

private theorem hprime_5957 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (76907, 1), (448011290015374808352593191097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP76907
  · exact FacP28.primeP448011290015374808352593191097

private theorem hprime_5958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (313, 1), (493708439703569470514003978102399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP30.primeP493708439703569470514003978102399

private theorem hprime_5959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (714762651567463602320274819940392523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP714762651567463602320274819940392523

private theorem hprime_5960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71461078746964607863968662043330391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP71461078746964607863968662043330391

private theorem hprime_5961 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (73, 1), (27329, 1), (2031467, 1), (7695744007511038105423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP1.primeP27329
  · exact FacP6.primeP2031467
  · exact FacP24.primeP7695744007511038105423

private theorem hprime_5962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (103, 1), (531614065765164412828429016523961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP103
  · exact FacP30.primeP531614065765164412828429016523961

private theorem hprime_5963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (577, 1), (5902146441062418514866511283129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP577
  · exact FacP29.primeP5902146441062418514866511283129

private theorem hprime_5964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (23, 1), (37, 1), (53, 1), (11720627, 1), (86113607211966470755349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP53
  · exact FacP8.primeP11720627
  · exact FacP24.primeP86113607211966470755349

private theorem hprime_5965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (33541091392907486474870661948467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP33541091392907486474870661948467

private theorem hprime_5966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (91331, 1), (7420499, 1), (312399491, 1), (365989333349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP91331
  · exact FacP7.primeP7420499
  · exact FacP10.primeP312399491
  · exact FacP15.primeP365989333349

private theorem hprime_5967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (131, 1), (181614479749211, 1), (1610438609869039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP18.primeP181614479749211
  · exact FacP19.primeP1610438609869039

private theorem hprime_5968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (157, 1), (601652138699, 1), (44620671828929711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP15.primeP601652138699
  · exact FacP20.primeP44620671828929711

private theorem hprime_5969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (234547, 1), (3064121, 1), (3125537963984368766347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP234547
  · exact FacP7.primeP3064121
  · exact FacP24.primeP3125537963984368766347

private theorem hprime_5970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (19541, 1), (412834931, 1), (16377535310283697577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP19541
  · exact FacP10.primeP412834931
  · exact FacP22.primeP16377535310283697577

private theorem hprime_5971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5333, 1), (662618518697, 1), (635462320038678859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5333
  · exact FacP15.primeP662618518697
  · exact FacP21.primeP635462320038678859

private theorem hprime_5972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (863, 1), (43864567, 1), (146728999, 1), (13939732807229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP9.primeP43864567
  · exact FacP10.primeP146728999
  · exact FacP17.primeP13939732807229

private theorem hprime_5973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (128413, 1), (29485291370550534484626301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP3.primeP128413
  · exact FacP26.primeP29485291370550534484626301

private theorem hprime_5974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (16111, 1), (691907, 1), (41638863191589708091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP1.primeP16111
  · exact FacP5.primeP691907
  · exact FacP22.primeP41638863191589708091

private theorem hprime_5975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (477823, 1), (4698272781554557934037431383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP477823
  · exact FacP27.primeP4698272781554557934037431383

private theorem hprime_5976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1249, 1), (57969739966387462611724364411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1249
  · exact FacP28.primeP57969739966387462611724364411

private theorem hprime_5977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (11423, 1), (19889, 1), (159659010123646271475869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11423
  · exact FacP1.primeP19889
  · exact FacP25.primeP159659010123646271475869

private theorem hprime_5978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2244406639084245338475605194078439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2244406639084245338475605194078439

private theorem hprime_5979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (72397553522445773832213582566989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP72397553522445773832213582566989

private theorem hprime_5980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (9569701, 1), (316108646417, 1), (25581670565173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP9569701
  · exact FacP15.primeP316108646417
  · exact FacP17.primeP25581670565173

private theorem hprime_5981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (9491, 1), (160687314721, 1), (34217143944929983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP9491
  · exact FacP14.primeP160687314721
  · exact FacP20.primeP34217143944929983

private theorem hprime_5982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2243788076862774640237789692694289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2243788076862774640237789692694289

private theorem hprime_5983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (2836178230657343828389190742049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP29.primeP2836178230657343828389190742049

private theorem hprime_5984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (867259, 1), (1191853081, 1), (217081585835003663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP867259
  · exact FacP11.primeP1191853081
  · exact FacP20.primeP217081585835003663

private theorem hprime_5985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (178961320751053161818197653283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP151
  · exact FacP28.primeP178961320751053161818197653283

private theorem hprime_5986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2087, 1), (752577165493862796138635784257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2087
  · exact FacP28.primeP752577165493862796138635784257

private theorem hprime_5987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (659, 1), (2053, 1), (1657220068111022993088719657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP0.primeP2053
  · exact FacP27.primeP1657220068111022993088719657

private theorem hprime_5988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (6277, 1), (363363179495650442416229599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP6277
  · exact FacP27.primeP363363179495650442416229599

private theorem hprime_5989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (257053, 1), (5741827544150941365100387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP257053
  · exact FacP26.primeP5741827544150941365100387

private theorem hprime_5990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (1483, 1), (85784926841706886667573723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP263
  · exact FacP0.primeP1483
  · exact FacP26.primeP85784926841706886667573723

private theorem hprime_5991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (15749, 1), (1632359, 1), (129171277, 1), (7418202700847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15749
  · exact FacP6.primeP1632359
  · exact FacP10.primeP129171277
  · exact FacP16.primeP7418202700847

private theorem hprime_5992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (16901, 1), (111829, 1), (10492275941435364301507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP16901
  · exact FacP3.primeP111829
  · exact FacP24.primeP10492275941435364301507

private theorem hprime_5993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1019, 1), (314148347803399824836395675573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP28.primeP314148347803399824836395675573

private theorem hprime_5994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (111409, 1), (22319787537407019597401771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP111409
  · exact FacP26.primeP22319787537407019597401771

private theorem hprime_5995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (359, 1), (26612423, 1), (2694859738324578402157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP359
  · exact FacP8.primeP26612423
  · exact FacP23.primeP2694859738324578402157

private theorem hprime_5996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2496829, 1), (50603691435562669551653321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2496829
  · exact FacP26.primeP50603691435562669551653321

private theorem hprime_5997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (13914554652029841663639345648149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP13914554652029841663639345648149

private theorem hprime_5998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (244379, 1), (11216189, 1), (179196487, 1), (103141855577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP244379
  · exact FacP8.primeP11216189
  · exact FacP10.primeP179196487
  · exact FacP14.primeP103141855577

private theorem hprime_5999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2239707704274555560567367979875059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2239707704274555560567367979875059

def facTablePart_14 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 9292520891, Q := 8845804800, lo := 906383, hi := 1812763, k := 1282229932235, N0 := 1350686407963003480183866619771219765, pe := [(5, 1), (7, 1), (677, 1), (1057393, 1), (53909013611785284490864939, 1)], hprime := hprime_5600, heq := rfl },
  { C := 125067215, D := 65691648, P := 194003515337, Q := 184677252480, lo := 906585, hi := 1813167, k := 26763638197625, N0 := 588717080197527250947964743819047088775, pe := [(5, 2), (7, 1), (23, 1), (97, 1), (2032561, 1), (707962341721, 1), (1047888976389863, 1)], hprime := hprime_5601, heq := rfl },
  { C := 125067215, D := 65691648, P := 13062282817, Q := 12434344272, lo := 907295, hi := 1814587, k := 1800589535857, N0 := 2668858828663591377568946278199727503, pe := [(7, 1), (17, 1), (23, 1), (28057, 1), (29803, 1), (146810597, 1), (7943139411176737, 1)], hprime := hprime_5602, heq := rfl },
  { C := 125067215, D := 65691648, P := 193979647843, Q := 184654532160, lo := 907475, hi := 1814947, k := 26734114032115, N0 := 588572233350255637229848810893540931085, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (52783, 1), (88993, 1), (6208220423, 1), (533444185507823, 1)], hprime := hprime_5603, heq := rfl },
  { C := 125067215, D := 65691648, P := 32009026237, Q := 30470267520, lo := 907681, hi := 1815359, k := 4410455825965, N0 := 16026266543743864884974516346512007635, pe := [(5, 1), (7, 1), (23, 1), (149, 1), (133613460700686688773808965330043, 1)], hprime := hprime_5604, heq := rfl },
  { C := 125067215, D := 65691648, P := 193972828559, Q := 184648040640, lo := 907729, hi := 1815456, k := 26725678556255, N0 := 588530851810015638071869534858832010145, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (7433, 1), (2287392882935467238164405080431, 1)], hprime := hprime_5605, heq := rfl },
  { C := 125067215, D := 65691648, P := 28330561997, Q := 26968636800, lo := 907808, hi := 1815613, k := 3903061264445, N0 := 12554453604262737352781169075684079555, pe := [(5, 1), (7, 1), (17, 1), (43, 1), (173, 1), (2389, 1), (697821953, 1), (1701396417258240163, 1)], hprime := hprime_5606, heq := rfl },
  { C := 125067215, D := 65691648, P := 193969418917, Q := 184644794880, lo := 907857, hi := 1815710, k := 26721460818325, N0 := 588510161585440001191222204784526356075, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (337795259, 1), (33295932247100334616150589, 1)], hprime := hprime_5607, heq := rfl },
  { C := 125067215, D := 65691648, P := 131141454911, Q := 124837137600, lo := 907951, hi := 1815899, k := 18064326686735, N0 := 269009384927566331993455341907099617265, pe := [(5, 1), (7, 1), (167, 1), (35281, 1), (1304493831390289662416559093277, 1)], hprime := hprime_5608, heq := rfl },
  { C := 125067215, D := 65691648, P := 10644953533, Q := 10133222400, lo := 908244, hi := 1816485, k := 1465836309805, N0 := 1772454014112015677559712084204778195, pe := [(5, 1), (7, 1), (19463, 1), (7078009927, 1), (367608870037645890977, 1)], hprime := hprime_5609, heq := rfl },
  { C := 125067215, D := 65691648, P := 131134607419, Q := 124830619200, lo := 908513, hi := 1817024, k := 18052204215115, N0 := 268981293069899815127646579762608456885, pe := [(5, 1), (7, 1), (17, 1), (33151, 1), (210541440497, 1), (64769551217425983289, 1)], hprime := hprime_5610, heq := rfl },
  { C := 125067215, D := 65691648, P := 193942141781, Q := 184618828800, lo := 908877, hi := 1817750, k := 26687718914885, N0 := 588344652881899610906258954823252477115, pe := [(5, 1), (7, 1), (23, 1), (431, 1), (2687, 1), (5851, 1), (52307161, 1), (2062052634549165829, 1)], hprime := hprime_5611, heq := rfl },
  { C := 125067215, D := 65691648, P := 7942841449, Q := 7561008000, lo := 908942, hi := 1817880, k := 1092909373465, N0 := 986822908648292673896593942349506535, pe := [(5, 1), (7, 1), (13, 1), (19403, 1), (46187, 1), (25625527, 1), (40930753, 1), (2307366847, 1)], hprime := hprime_5612, heq := rfl },
  { C := 125067215, D := 65691648, P := 193938732139, Q := 184615583040, lo := 909004, hi := 1818006, k := 26683501176955, N0 := 588323965930590150215665472407239661445, pe := [(5, 1), (7, 1), (23, 1), (2657, 1), (4547, 1), (6133, 1), (82171, 1), (120036303856041399917, 1)], hprime := hprime_5613, heq := rfl },
  { C := 125067215, D := 65691648, P := 131124336181, Q := 124820841600, lo := 909358, hi := 1818713, k := 18034020507685, N0 := 268939158033746723103107846217838436315, pe := [(5, 1), (7, 1), (13, 1), (6679, 1), (7583, 1), (11670518322620516208481803749, 1)], hprime := hprime_5614, heq := rfl },
  { C := 125067215, D := 65691648, P := 193921683929, Q := 184599354240, lo := 909643, hi := 1819284, k := 26662412487305, N0 := 588220536629486473746121139757663647095, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (854386963559579, 1), (12764825634523935803, 1)], hprime := hprime_5615, heq := rfl },
  { C := 125067215, D := 65691648, P := 88845745031, Q := 84574694400, lo := 909838, hi := 1819674, k := 12212837483735, N0 := 123469788041847783520291315304555412265, pe := [(5, 1), (7, 1), (35111, 1), (1361441, 1), (2512007, 1), (29378511561631837747, 1)], hprime := hprime_5616, heq := rfl },
  { C := 125067215, D := 65691648, P := 174302603861, Q := 165923251200, lo := 9107626, hi := 18215250, k := 2393548438085, N0 := 475220050110183159522572753295464809915, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (24229, 1), (38231, 1), (10801789654280415051349183, 1)], hprime := hprime_5617, heq := rfl },
  { C := 125067215, D := 65691648, P := 193890997151, Q := 184570142400, lo := 910796, hi := 1821589, k := 26624452845935, N0 := 588034386800363089431318274596476690065, pe := [(5, 1), (7, 1), (17, 2), (23, 1), (14401, 1), (175515853289428388258437357597, 1)], hprime := hprime_5618, heq := rfl },
  { C := 125067215, D := 65691648, P := 44007810307, Q := 41892238080, lo := 910884, hi := 1821764, k := 6042422326675, N0 := 30293325742394724351062067777002031725, pe := [(5, 2), (7, 1), (73, 1), (541, 1), (4383174702554119804386609963719, 1)], hprime := hprime_5619, heq := rfl },
  { C := 125067215, D := 65691648, P := 10261499147, Q := 9768192000, lo := 9109677, hi := 18219351, k := 140880666395, N0 := 1647057013045613544291967933502693605, pe := [(5, 1), (7, 1), (23, 1), (106441, 1), (1937339, 1), (5160577969, 1), (1922648267531, 1)], hprime := hprime_5620, heq := rfl },
  { C := 125067215, D := 65691648, P := 88838855227, Q := 84568135680, lo := 911085, hi := 1822166, k := 12195184518475, N0 := 123450638944713240745678992499189471925, pe := [(5, 2), (7, 1), (1583, 1), (18869, 1), (20269, 1), (1165180402094877383169797, 1)], hprime := hprime_5621, heq := rfl },
  { C := 125067215, D := 65691648, P := 51594584623, Q := 49114296000, lo := 911243, hi := 1822483, k := 7081319181055, N0 := 41638557485655334883413873925661938945, pe := [(5, 1), (7, 1), (105899, 1), (884899, 1), (174134089, 1), (72905160358743443, 1)], hprime := hprime_5622, heq := rfl },
  { C := 125067215, D := 65691648, P := 193877358583, Q := 184557159360, lo := 911309, hi := 1822616, k := 26607581894215, N0 := 587951662999077205396005894426572908985, pe := [(5, 1), (7, 1), (23, 1), (4168471137343, 1), (175214056324343450263739, 1)], hprime := hprime_5623, heq := rfl },
  { C := 125067215, D := 65691648, P := 193870539299, Q := 184550667840, lo := 911566, hi := 1823130, k := 26599146418355, N0 := 587910303280611714171718936113816244045, pe := [(5, 1), (7, 1), (23, 1), (21788021, 1), (214208053, 1), (10761906791, 1), (14540267143, 1)], hprime := hprime_5624, heq := rfl },
  { C := 125067215, D := 65691648, P := 193867129657, Q := 184547422080, lo := 911695, hi := 1823387, k := 26594928680425, N0 := 587889623966923331257917764900486717975, pe := [(5, 2), (7, 1), (23, 1), (34127, 1), (4279882026103251746775737502977, 1)], hprime := hprime_5625, heq := rfl },
  { C := 125067215, D := 65691648, P := 10643259331, Q := 10131609600, lo := 911740, hi := 1823478, k := 1459982308435, N0 := 1771889860217916212492778834915355565, pe := [(5, 1), (7, 2), (79, 1), (25673, 1), (3565881661171656752720567711, 1)], hprime := hprime_5626, heq := rfl },
  { C := 125067215, D := 65691648, P := 131093522467, Q := 124791508800, lo := 911903, hi := 1823803, k := 17979469385395, N0 := 268812772727783566603547395221688758605, pe := [(5, 1), (7, 1), (31, 1), (109, 1), (175625035969, 1), (12942174114302186412853, 1)], hprime := hprime_5627, heq := rfl },
  { C := 125067215, D := 65691648, P := 29155349813, Q := 27753774720, lo := 912579, hi := 1825155, k := 3995692396325, N0 := 13296090031045509765482513774475514075, pe := [(5, 2), (7, 1), (293, 1), (4677282466517, 1), (55440186156310951789, 1)], hprime := hprime_5628, heq := rfl },
  { C := 125067215, D := 65691648, P := 32005454399, Q := 30466867200, lo := 912840, hi := 1825678, k := 4385037862415, N0 := 16022689950666324338323972801274329585, pe := [(5, 1), (7, 1), (23, 1), (103, 1), (13367, 1), (2634515402839, 1), (5487412822192523, 1)], hprime := hprime_5629, heq := rfl },
  { C := 125067215, D := 65691648, P := 10642694597, Q := 10131072000, lo := 912912, hi := 1825822, k := 1458030974645, N0 := 1771701828874657291334459189638785355, pe := [(5, 1), (7, 1), (16920263246927, 1), (2991682311015762514039, 1)], hprime := hprime_5630, heq := rfl },
  { C := 125067215, D := 65691648, P := 193809165743, Q := 184492244160, lo := 913886, hi := 1827769, k := 26523227135615, N0 := 587538131279745816954213264464863027585, pe := [(5, 1), (7, 1), (23, 1), (347, 1), (2103345915405322701967935505628951, 1)], hprime := hprime_5631, heq := rfl },
  { C := 125067215, D := 65691648, P := 67575999797, Q := 64327441920, lo := 913954, hi := 1827905, k := 9247246812965, N0 := 71428641944681993392459679572676540635, pe := [(5, 1), (7, 1), (1523, 1), (4801, 1), (17622221, 1), (15838428777318372879167, 1)], hprime := hprime_5632, heq := rfl },
  { C := 125067215, D := 65691648, P := 131062708753, Q := 124762176000, lo := 914463, hi := 1828923, k := 17924918263105, N0 := 268686417125564589465070568682779656895, pe := [(5, 1), (7, 1), (197, 1), (523, 1), (11317, 1), (6583827398253408678040986311, 1)], hprime := hprime_5633, heq := rfl },
  { C := 125067215, D := 65691648, P := 28326961951, Q := 26965209600, lo := 914512, hi := 1829021, k := 3873956305135, N0 := 12551263044571197033249657139502638865, pe := [(5, 1), (7, 1), (17, 1), (283145339, 1), (74500819308119075427496753, 1)], hprime := hprime_5634, heq := rfl },
  { C := 125067215, D := 65691648, P := 27894956431, Q := 26553945600, lo := 9148139, hi := 18296275, k := 381361187935, N0 := 12171339610051563800800873168561116065, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (71, 1), (4793, 1), (4623941007791892050816348393, 1)], hprime := hprime_5635, heq := rfl },
  { C := 125067215, D := 65691648, P := 51587596091, Q := 49107643200, lo := 915068, hi := 1830133, k := 7050761730635, N0 := 41627278099946275157993132985674237365, pe := [(5, 1), (7, 1), (19, 1), (37, 1), (341743, 1), (4950567854143827544122394391, 1)], hprime := hprime_5636, heq := rfl },
  { C := 125067215, D := 65691648, P := 34284103691, Q := 32635975680, lo := 915105, hi := 1830207, k := 4685609650715, N0 := 18385397867254870805760796906911872485, pe := [(5, 1), (7, 1), (3622499, 1), (145009586454424897648681570429, 1)], hprime := hprime_5637, heq := rfl },
  { C := 125067215, D := 65691648, P := 14712021677, Q := 14004775680, lo := 915230, hi := 1830458, k := 2010417021725, N0 := 3385572706857547884938767180095208675, pe := [(5, 2), (7, 1), (2663, 1), (4643, 1), (105319, 1), (14856534618853311719551, 1)], hprime := hprime_5638, heq := rfl },
  { C := 125067215, D := 65691648, P := 88814740913, Q := 84545180160, lo := 915476, hi := 1830948, k := 12133399140065, N0 := 123383628799470953500920117518547151135, pe := [(5, 1), (7, 1), (397, 1), (22174951402892513, 1), (400438947440305801, 1)], hprime := hprime_5639, heq := rfl },
  { C := 125067215, D := 65691648, P := 193764840397, Q := 184450049280, lo := 915570, hi := 1831137, k := 26468396542525, N0 := 587269413675024280329998090845730919875, pe := [(5, 3), (7, 1), (23, 1), (2791, 1), (160098454325533, 1), (65306215610502173, 1)], hprime := hprime_5640, heq := rfl },
  { C := 125067215, D := 65691648, P := 44000779463, Q := 41885544960, lo := 916210, hi := 1832417, k := 6006334382615, N0 := 30283646783811370124944245264600964585, pe := [(5, 1), (7, 1), (1051, 1), (63467, 1), (12971477343883321496084376043, 1)], hprime := hprime_5641, heq := rfl },
  { C := 125067215, D := 65691648, P := 193747792187, Q := 184433820480, lo := 916219, hi := 1832436, k := 26447307852875, N0 := 587166077116462262578646108514451993525, pe := [(5, 2), (7, 1), (13, 2), (23, 2), (53, 1), (708116414716517745589411008071, 1)], hprime := hprime_5642, heq := rfl },
  { C := 125067215, D := 65691648, P := 131031895039, Q := 124732843200, lo := 917039, hi := 1834075, k := 17870367140815, N0 := 268560091227089791687677366601111131185, pe := [(5, 1), (7, 1), (61, 1), (2786740702087, 1), (45138490926474923813713, 1)], hprime := hprime_5643, heq := rfl },
  { C := 125067215, D := 65691648, P := 174288965293, Q := 165910268160, lo := 9171560, hi := 18343116, k := 2376677486365, N0 := 475145684048533814091418060633275076835, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (437134669, 1), (877255979, 1), (118398436557298669, 1)], hprime := hprime_5644, heq := rfl },
  { C := 125067215, D := 65691648, P := 131028471293, Q := 124729584000, lo := 917326, hi := 1834649, k := 17864305905005, N0 := 268546056849712603006305506151125774995, pe := [(5, 1), (7, 1), (43, 1), (178435918172566513625452163555565299, 1)], hprime := hprime_5645, heq := rfl },
  { C := 125067215, D := 65691648, P := 193706876483, Q := 184394871360, lo := 917782, hi := 1835562, k := 26396694997715, N0 := 586918106472930083462678291046701405485, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (2047583861, 1), (6718372196148582492078769, 1)], hprime := hprime_5646, heq := rfl },
  { C := 125067215, D := 65691648, P := 131021623801, Q := 124723065600, lo := 917901, hi := 1835799, k := 17852183433385, N0 := 268517989195096898953231549119941750615, pe := [(5, 1), (7, 1), (31, 2), (277, 1), (1716619, 1), (132978581, 1), (126254415537311183, 1)], hprime := hprime_5647, heq := rfl },
  { C := 125067215, D := 65691648, P := 193703466841, Q := 184391625600, lo := 917913, hi := 1835823, k := 26392477259785, N0 := 586897444616661306895830974010933684215, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (56152613447519, 1), (52565331910856741491, 1)], hprime := hprime_5648, heq := rfl },
  { C := 125067215, D := 65691648, P := 43997264041, Q := 41882198400, lo := 918897, hi := 1837792, k := 5988290410585, N0 := 30278807884456894674844018093715605415, pe := [(5, 1), (7, 1), (197, 1), (53569, 1), (25705310473, 1), (3189099790055777921, 1)], hprime := hprime_5649, heq := rfl },
  { C := 125067215, D := 65691648, P := 88794071501, Q := 84525504000, lo := 919275, hi := 1838547, k := 12080440244285, N0 := 123326206011308227487602540191882315715, pe := [(5, 1), (7, 1), (103, 1), (1063, 1), (339091, 1), (457829, 1), (207299032894064000719, 1)], hprime := hprime_5650, heq := rfl },
  { C := 125067215, D := 65691648, P := 193652322211, Q := 184342939200, lo := 919875, hi := 1839748, k := 26329211190835, N0 := 586587560416178674260505853918322377165, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (233, 1), (61829137, 1), (1367055475105571360219389, 1)], hprime := hprime_5651, heq := rfl },
  { C := 125067215, D := 65691648, P := 174282146009, Q := 165903776640, lo := 9203868, hi := 18407732, k := 2368242010505, N0 := 475108503199886592169209946074375435895, pe := [(5, 1), (7, 1), (23, 1), (307, 1), (311, 1), (1031, 1), (4099, 1), (1462721263496962206234403, 1)], hprime := hprime_5652, heq := rfl },
  { C := 125067215, D := 65691648, P := 130990810087, Q := 124693732800, lo := 920498, hi := 1840993, k := 17797632311095, N0 := 268391702901614340323949846314593992905, pe := [(5, 1), (7, 1), (13, 1), (673, 1), (76039, 1), (11526732860554694751179888953, 1)], hprime := hprime_5653, heq := rfl },
  { C := 125067215, D := 65691648, P := 15173504393, Q := 14444073600, lo := 920767, hi := 1841530, k := 2061011810105, N0 := 3601299322401374430791702977148061895, pe := [(5, 1), (19, 1), (23, 1), (79, 1), (2789, 1), (24547, 1), (304743007895122732862831, 1)], hprime := hprime_5654, heq := rfl },
  { C := 125067215, D := 65691648, P := 13056486589, Q := 12428826480, lo := 921013, hi := 1842023, k := 1772983398445, N0 := 2666490763567313743178852403558502355, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (194847699201119016673646503730983, 1)], hprime := hprime_5655, heq := rfl },
  { C := 125067215, D := 65691648, P := 193611406507, Q := 184303990080, lo := 921452, hi := 1842902, k := 26278598335675, N0 := 586339711974583739573215015693504422725, pe := [(5, 2), (7, 1), (23, 1), (11743, 1), (53509440581, 1), (231832304949819227543, 1)], hprime := hprime_5656, heq := rfl },
  { C := 125067215, D := 65691648, P := 130977115103, Q := 124680696000, lo := 921657, hi := 1843311, k := 17773387367855, N0 := 268335585194601705172518154152812952145, pe := [(5, 1), (7, 1), (109097, 1), (70274443894516336097370270533251, 1)], hprime := hprime_5657, heq := rfl },
  { C := 125067215, D := 65691648, P := 193594358297, Q := 184287761280, lo := 922111, hi := 1844220, k := 26257509646025, N0 := 586236457247676126573209224819546456375, pe := [(5, 3), (7, 1), (23, 1), (173, 1), (4547531, 1), (118916783213, 1), (311366589673889, 1)], hprime := hprime_5658, heq := rfl },
  { C := 125067215, D := 65691648, P := 24878216611, Q := 23682254400, lo := 922164, hi := 1844326, k := 3374077994035, N0 := 9681127031325621264368837347354581965, pe := [(5, 1), (7, 1), (229, 1), (1123, 1), (1295748919, 1), (830083498812797057863, 1)], hprime := hprime_5659, heq := rfl },
  { C := 125067215, D := 65691648, P := 130970267611, Q := 124674177600, lo := 922238, hi := 1844473, k := 17761264896235, N0 := 268307528541372734216141835809495807765, pe := [(5, 1), (7, 1), (41, 1), (43671568192007647, 1), (4281364174128634577, 1)], hprime := hprime_5660, heq := rfl },
  { C := 125067215, D := 65691648, P := 2485612249, Q := 2366122240, lo := 922247, hi := 1844492, k := 337077786505, N0 := 96639392217993043553952860667979895, pe := [(5, 1), (23, 1), (557, 1), (1508693969526079830676026237889, 1)], hprime := hprime_5661, heq := rfl },
  { C := 125067215, D := 65691648, P := 67548271333, Q := 64301045760, lo := 922833, hi := 1845663, k := 9154512977365, N0 := 71370034582048405682522487993952993835, pe := [(5, 1), (7, 1), (81199, 1), (25112918203443183037976360720119, 1)], hprime := hprime_5662, heq := rfl },
  { C := 125067215, D := 65691648, P := 6901734221, Q := 6569942400, lo := 92304122, hi := 184608241, k := 9351485885, N0 := 745080890410536780381154381221570115, pe := [(5, 1), (7, 1), (17, 1), (29, 1), (191, 1), (1877, 1), (166183, 1), (136758071, 1), (5299699683823, 1)], hprime := hprime_5663, heq := rfl },
  { C := 125067215, D := 65691648, P := 88773402089, Q := 84505827840, lo := 923108, hi := 1846212, k := 12027481348505, N0 := 123268796588549630007295539823090017895, pe := [(5, 1), (7, 1), (3521965616815703714494158280659714797, 1)], hprime := hprime_5664, heq := rfl },
  { C := 125067215, D := 65691648, P := 7733757389, Q := 7361975040, lo := 923207, hi := 1846411, k := 1047697030205, N0 := 935553260112664716055116478402528195, pe := [(5, 1), (7, 3), (53, 1), (10292681226829470444525182665741, 1)], hprime := hprime_5665, heq := rfl },
  { C := 125067215, D := 65691648, P := 193563671519, Q := 184258549440, lo := 923300, hi := 1846597, k := 26219550004655, N0 := 586050621652105656503575734854471985745, pe := [(5, 1), (7, 1), (23, 1), (11503, 1), (63288985012508825027397739056403, 1)], hprime := hprime_5666, heq := rfl },
  { C := 125067215, D := 65691648, P := 193560261877, Q := 184255303680, lo := 923432, hi := 1846861, k := 26215332266725, N0 := 586029975071079035490313040224070843675, pe := [(5, 2), (7, 1), (23, 1), (16357372677731, 1), (8901032714908224324017, 1)], hprime := hprime_5667, heq := rfl },
  { C := 125067215, D := 65691648, P := 121869950743, Q := 116011224000, lo := 9234739, hi := 18469475, k := 1650500113255, N0 := 232316617809924981848362458398416366745, pe := [(5, 1), (7, 1), (59, 2), (1709, 1), (151883, 1), (695311151, 1), (10565201512254251, 1)], hprime := hprime_5668, heq := rfl },
  { C := 125067215, D := 65691648, P := 18610032307, Q := 17715398400, lo := 923597, hi := 1847190, k := 2520048611395, N0 := 5417284979396922846775241753173020605, pe := [(5, 1), (7, 1), (771348411395503, 1), (200661035341848963601, 1)], hprime := hprime_5669, heq := rfl },
  { C := 125067215, D := 65691648, P := 130946301389, Q := 124651363200, lo := 924277, hi := 1848551, k := 17718836245565, N0 := 268209341806527405620357242230146026435, pe := [(5, 1), (7, 1), (13, 2), (2502637, 1), (80775110651999, 1), (224307465772003, 1)], hprime := hprime_5670, heq := rfl },
  { C := 125067215, D := 65691648, P := 28695446581, Q := 27315953280, lo := 9243887, hi := 18487770, k := 388241468965, N0 := 12879914529026418827837103911672566235, pe := [(5, 1), (7, 2), (139, 1), (378209206549006572539630125140877, 1)], hprime := hprime_5671, heq := rfl },
  { C := 125067215, D := 65691648, P := 7939400159, Q := 7557732000, lo := 924727, hi := 1849450, k := 1073787984815, N0 := 985967979915711692698493230140335185, pe := [(5, 1), (7, 1), (13, 1), (6361, 1), (70657, 1), (846779, 1), (5693780830214975629, 1)], hprime := hprime_5672, heq := rfl },
  { C := 125067215, D := 65691648, P := 193519346173, Q := 184216354560, lo := 925023, hi := 1850043, k := 26164719411565, N0 := 585782244467066443644960717697795071635, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (2571306737778752249171304425511029, 1)], hprime := hprime_5673, heq := rfl },
  { C := 125067215, D := 65691648, P := 130936030151, Q := 124641585600, lo := 925154, hi := 1850305, k := 17700652538135, N0 := 268167267278001345627655521468643845865, pe := [(5, 1), (7, 1), (1277, 1), (15406143064445681, 1), (389451067236110447, 1)], hprime := hprime_5674, heq := rfl },
  { C := 125067215, D := 65691648, P := 193498888321, Q := 184196880000, lo := 925821, hi := 1851638, k := 26139412983985, N0 := 585658398804657204862607642384414216015, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1303, 1), (3529, 1), (7039, 1), (10870061, 1), (43995840303419633, 1)], hprime := hprime_5675, heq := rfl },
  { C := 125067215, D := 65691648, P := 8355814309, Q := 7954128000, lo := 925828, hi := 1851654, k := 1128762108565, N0 := 1092106488665331120208392470951171435, pe := [(5, 1), (7, 1), (13, 1), (11761151, 1), (64291680769, 1), (3174307427499203, 1)], hprime := hprime_5676, heq := rfl },
  { C := 125067215, D := 65691648, P := 7087988119, Q := 6747249600, lo := 925934, hi := 1851865, k := 957386263015, N0 := 785838657302879002048477135991272985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (229, 1), (396947351904894417121983899617, 1)], hprime := hprime_5677, heq := rfl },
  { C := 125067215, D := 65691648, P := 130925758913, Q := 124631808000, lo := 926033, hi := 1852063, k := 17682468830705, N0 := 268125196049891305563963092313501729295, pe := [(5, 1), (7, 1), (3331, 1), (19688993, 1), (151081002067, 1), (773146134311917, 1)], hprime := hprime_5678, heq := rfl },
  { C := 125067215, D := 65691648, P := 193492069037, Q := 184190388480, lo := 926087, hi := 1852171, k := 26130977508125, N0 := 585617119826757392992982259642880898275, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (79, 1), (7687, 1), (269183, 1), (30691511729528049864161, 1)], hprime := hprime_5679, heq := rfl },
  { C := 125067215, D := 65691648, P := 67537873159, Q := 64291147200, lo := 926209, hi := 1852416, k := 9119737789015, N0 := 71348063022381100754154446182537282985, pe := [(5, 1), (7, 2), (269, 1), (4567, 1), (359339193885527, 1), (659672260324393, 1)], hprime := hprime_5680, heq := rfl },
  { C := 125067215, D := 65691648, P := 11564252171, Q := 11008327680, lo := 926255, hi := 1852506, k := 1561461759515, N0 := 2091811439715992281786348229177139685, pe := [(5, 1), (7, 1), (151, 1), (1301, 1), (1053421, 1), (439853399, 1), (656584039289879, 1)], hprime := hprime_5681, heq := rfl },
  { C := 125067215, D := 65691648, P := 6686860469, Q := 6365399040, lo := 9263583, hi := 18527164, k := 90279012005, N0 := 699409500430546213746931170335234395, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (189886231277317, 1), (351964465859802559, 1)], hprime := hprime_5682, heq := rfl },
  { C := 125067215, D := 65691648, P := 193478430469, Q := 184177405440, lo := 926620, hi := 1853237, k := 26114106556405, N0 := 585534566235312670840469957704204713995, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (3333971, 1), (5321217163127419410233887469, 1)], hprime := hprime_5683, heq := rfl },
  { C := 125067215, D := 65691648, P := 65073505921, Q := 61945188480, lo := 9269243, hi := 18538483, k := 878018150065, N0 := 66236201110039973092163306788074701135, pe := [(5, 1), (7, 1), (137382127, 1), (13775175346195396621646280043, 1)], hprime := hprime_5684, heq := rfl },
  { C := 125067215, D := 65691648, P := 130908640183, Q := 124615512000, lo := 927501, hi := 1855000, k := 17652162651655, N0 := 268055084670632394188940802846842788345, pe := [(5, 1), (7, 1), (29, 1), (51421, 1), (5135910998978152131955457481563, 1)], hprime := hprime_5685, heq := rfl },
  { C := 125067215, D := 65691648, P := 193440924407, Q := 184141702080, lo := 928089, hi := 1856175, k := 26067711439175, N0 := 585307573863779633329888064240529559225, pe := [(5, 2), (7, 1), (23, 1), (89, 1), (1019, 1), (54311, 1), (25694117413, 1), (1149033167131033, 1)], hprime := hprime_5686, heq := rfl },
  { C := 125067215, D := 65691648, P := 28319761859, Q := 26958355200, lo := 928227, hi := 1856451, k := 3815746386515, N0 := 12544883141604837553323547584648365485, pe := [(5, 1), (7, 2), (17, 1), (19, 1), (23, 1), (157091863542281, 1), (43874934966968797, 1)], hprime := hprime_5687, heq := rfl },
  { C := 125067215, D := 65691648, P := 130894945199, Q := 124602475200, lo := 928680, hi := 1857357, k := 17627917708415, N0 := 267999002168057304946941554486235763585, pe := [(5, 1), (7, 1), (3848161, 1), (201804514361, 1), (9860093238015702211, 1)], hprime := hprime_5688, heq := rfl },
  { C := 125067215, D := 65691648, P := 7449716933, Q := 7091589120, lo := 928824, hi := 1857645, k := 1003114687925, N0 := 868094426829231782956216979559846475, pe := [(5, 2), (7, 2), (708648511697332067719360799640691, 1)], hprime := hprime_5689, heq := rfl },
  { C := 125067215, D := 65691648, P := 34273430489, Q := 32625815040, lo := 928840, hi := 1857676, k := 4614886253705, N0 := 18373952002337765803143826780771064695, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (197569, 1), (10757683882606245954360577739, 1)], hprime := hprime_5690, heq := rfl },
  { C := 125067215, D := 65691648, P := 88742397971, Q := 84476313600, lo := 928921, hi := 1857838, k := 11948043004835, N0 := 123182707514544474786229871065912579165, pe := [(5, 1), (7, 1), (23, 1), (60917, 1), (138227550293933, 1), (18172753945526473, 1)], hprime := hprime_5691, heq := rfl },
  { C := 125067215, D := 65691648, P := 193417056913, Q := 184118981760, lo := 929027, hi := 1858050, k := 26038187273665, N0 := 585163147085667297335349247462604329535, pe := [(5, 1), (7, 1), (23, 1), (726910741721325835199191611754787987, 1)], hprime := hprime_5692, heq := rfl },
  { C := 125067215, D := 65691648, P := 10634788321, Q := 10123545600, lo := 929653, hi := 1859302, k := 1430712301585, N0 := 1769070437694679672977534641311762415, pe := [(5, 1), (7, 1), (50544869648419419227929561180336069, 1)], hprime := hprime_5693, heq := rfl },
  { C := 125067215, D := 65691648, P := 193389779777, Q := 184093015680, lo := 930101, hi := 1860199, k := 26004445370225, N0 := 584998109732456278418140060295499180175, pe := [(5, 2), (7, 1), (23, 1), (418927, 1), (3364736021, 1), (5449240427, 1), (18921835343, 1)], hprime := hprime_5694, heq := rfl },
  { C := 125067215, D := 65691648, P := 172386385057, Q := 164099134080, lo := 930118388, hi := 1860236772, k := 23179721425, N0 := 464828645291771709563472337035637916975, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (733, 1), (444449, 1), (193261751, 1), (107896227365785301, 1)], hprime := hprime_5695, heq := rfl },
  { C := 125067215, D := 65691648, P := 174261688157, Q := 165884302080, lo := 9302188, hi := 18604373, k := 2342935582925, N0 := 474996969382654729576062529486457415475, pe := [(5, 2), (7, 1), (23, 1), (15791, 1), (271071601, 1), (27569652979813731694069, 1)], hprime := hprime_5696, heq := rfl },
  { C := 125067215, D := 65691648, P := 88735508167, Q := 84469754880, lo := 930223, hi := 1860443, k := 11930390039575, N0 := 123163580693083479566635176523667534825, pe := [(5, 2), (7, 1), (89, 1), (10826593, 1), (488175389111, 1), (1496189350653017, 1)], hprime := hprime_5697, heq := rfl },
  { C := 125067215, D := 65691648, P := 6885102079, Q := 6554116800, lo := 930376, hi := 1860749, k := 925541732815, N0 := 741494940436539059370030075435675185, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (6037, 1), (306661, 1), (24278801, 1), (706654867664489, 1)], hprime := hprime_5698, heq := rfl },
  { C := 125067215, D := 65691648, P := 9253265933, Q := 8808428160, lo := 9306987, hi := 18613971, k := 124345328765, N0 := 1339297604970672692338651820840770435, pe := [(5, 1), (7, 1), (1553, 1), (132511, 1), (1402477, 1), (132583632316616759851, 1)], hprime := hprime_5699, heq := rfl },
  { C := 125067215, D := 65691648, P := 6743103007, Q := 6418944000, lo := 930825, hi := 1861648, k := 906015808495, N0 := 711224997873366203649427249253311505, pe := [(5, 1), (7, 1), (103, 1), (10139, 1), (19458377317379033477640745079, 1)], hprime := hprime_5700, heq := rfl },
  { C := 125067215, D := 65691648, P := 193355683357, Q := 184060558080, lo := 931448, hi := 1862892, k := 25962267990925, N0 := 584791845773604266672167052919546127475, pe := [(5, 2), (7, 1), (23, 2), (28837, 1), (173687, 1), (1261218104197586545195807, 1)], hprime := hprime_5701, heq := rfl },
  { C := 125067215, D := 65691648, P := 6590959633, Q := 6274114560, lo := 931536, hi := 1863070, k := 884897657665, N0 := 679492594485656451957736879733689535, pe := [(5, 1), (7, 1), (208895234087, 1), (92936893524703886621123, 1)], hprime := hprime_5702, heq := rfl },
  { C := 125067215, D := 65691648, P := 8469633589, Q := 8062467840, lo := 9319135, hi := 18638268, k := 113666516005, N0 := 1122060436526875358758092527893650395, pe := [(5, 1), (7, 1), (23, 1), (1393863896306677464295767115395839, 1)], hprime := hprime_5703, heq := rfl },
  { C := 125067215, D := 65691648, P := 130857283993, Q := 124566624000, lo := 931938, hi := 1863872, k := 17561244114505, N0 := 267844805539789325547362127886200365495, pe := [(5, 1), (7, 1), (13, 1), (67922108357, 1), (8666837890119519526198877, 1)], hprime := hprime_5704, heq := rfl },
  { C := 125067215, D := 65691648, P := 29144570831, Q := 27743513280, lo := 931962, hi := 1863921, k := 3911142765215, N0 := 13286260189375204359581737791907269985, pe := [(5, 1), (7, 1), (479, 1), (2767, 1), (25633, 1), (5287739, 1), (896367907, 1), (2357405483, 1)], hprime := hprime_5705, heq := rfl },
  { C := 125067215, D := 65691648, P := 88725173461, Q := 84459916800, lo := 932183, hi := 1864364, k := 11903910591685, N0 := 123134893245351180181620338243190080315, pe := [(5, 1), (7, 1), (17, 1), (5475193, 1), (393733121, 1), (1193889421, 1), (80407893829, 1)], hprime := hprime_5706, heq := rfl },
  { C := 125067215, D := 65691648, P := 2008416857, Q := 1911866880, lo := 932591, hi := 1865180, k := 269343593225, N0 := 63095028300868304377863450692349175, pe := [(5, 2), (7, 2), (13337, 1), (157810170433, 1), (24471799780632023, 1)], hprime := hprime_5707, heq := rfl },
  { C := 125067215, D := 65691648, P := 67517076811, Q := 64271350080, lo := 933040, hi := 1866077, k := 9050187412315, N0 := 71304130050661511654823025337060510885, pe := [(5, 1), (7, 1), (43, 1), (975127682593, 1), (48586621370563045633189, 1)], hprime := hprime_5708, heq := rfl },
  { C := 125067215, D := 65691648, P := 10633094119, Q := 10121932800, lo := 933323, hi := 1866644, k := 1424858300215, N0 := 1768506822579484522238370213159747785, pe := [(5, 1), (7, 1), (211, 1), (150656651, 1), (1589527078681265173931891, 1)], hprime := hprime_5709, heq := rfl },
  { C := 125067215, D := 65691648, P := 6776479693, Q := 6450716160, lo := 933436, hi := 1866869, k := 907953698365, N0 := 718283195132580511246859268058384835, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (37, 1), (47, 1), (709, 1), (24954910142393764750795493, 1)], hprime := hprime_5710, heq := rfl },
  { C := 125067215, D := 65691648, P := 193297719443, Q := 184005380160, lo := 933747, hi := 1867492, k := 25890566446115, N0 := 584441280511843339550386055666893317085, pe := [(5, 1), (7, 1), (23, 1), (7873, 1), (1049707, 1), (65609767, 1), (1338961726287520381, 1)], hprime := hprime_5711, heq := rfl },
  { C := 125067215, D := 65691648, P := 193294309801, Q := 184002134400, lo := 933883, hi := 1867763, k := 25886348708185, N0 := 584420662299123578850923374075030107815, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (89, 1), (4457, 1), (17744953, 1), (4453999003, 1), (798498444061, 1)], hprime := hprime_5712, heq := rfl },
  { C := 125067215, D := 65691648, P := 837341237, Q := 797088000, lo := 933988, hi := 1867972, k := 112125803045, N0 := 10967114621713983439559768742036955, pe := [(5, 1), (19, 1), (23, 1), (92927, 1), (255006293, 1), (211810812562803913, 1)], hprime := hprime_5713, heq := rfl },
  { C := 125067215, D := 65691648, P := 193277261591, Q := 183985905600, lo := 934562, hi := 1869121, k := 25865260018535, N0 := 584317576690968402337033045546202125465, pe := [(5, 1), (7, 1), (23, 2), (61857799, 1), (510188624379187679172608069, 1)], hprime := hprime_5714, heq := rfl },
  { C := 125067215, D := 65691648, P := 130826470279, Q := 124537291200, lo := 934621, hi := 1869240, k := 17506692992215, N0 := 267718677666275723510526422186135679785, pe := [(5, 1), (7, 1), (8144057, 1), (939225385600727792796027905243, 1)], hprime := hprime_5715, heq := rfl },
  { C := 125067215, D := 65691648, P := 12973950497, Q := 12350257920, lo := 934811, hi := 1869619, k := 1735772048465, N0 := 2632885033307752703224282827444745135, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (61, 1), (571, 1), (2903, 1), (1037534788649, 1), (3244560906313, 1)], hprime := hprime_5716, heq := rfl },
  { C := 125067215, D := 65691648, P := 88711393853, Q := 84446799360, lo := 934811, hi := 1869619, k := 11868604661165, N0 := 123096648512698608764438000463948350035, pe := [(5, 1), (7, 1), (3517047100362817393269657156112810001, 1)], hprime := hprime_5717, heq := rfl },
  { C := 125067215, D := 65691648, P := 130823046533, Q := 124534032000, lo := 934921, hi := 1869838, k := 17500631756405, N0 := 267704665291672001022549839111884083595, pe := [(5, 1), (7, 1), (61, 1), (113, 1), (82392913, 1), (13467586054489047885319213, 1)], hprime := hprime_5718, heq := rfl },
  { C := 125067215, D := 65691648, P := 193263623023, Q := 183972922560, lo := 935106, hi := 1870209, k := 25848389066815, N0 := 584235114750976613506028478039725416385, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (15441657585594730104560023207076131, 1)], hprime := hprime_5719, heq := rfl },
  { C := 125067215, D := 65691648, P := 28316161813, Q := 26954928000, lo := 935243, hi := 1870483, k := 3786641427205, N0 := 12541693798330018392928949965975532795, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23057, 1), (70322301493566860021807342221, 1)], hprime := hprime_5720, heq := rfl },
  { C := 125067215, D := 65691648, P := 193256803739, Q := 183966431040, lo := 935378, hi := 1870753, k := 25839953590955, N0 := 584193885963158169883895426058682287445, pe := [(5, 1), (7, 1), (23, 1), (2341, 1), (245356981451, 1), (1263459407241447006839, 1)], hprime := hprime_5721, heq := rfl },
  { C := 125067215, D := 65691648, P := 193253394097, Q := 183963185280, lo := 935514, hi := 1871026, k := 25835735853025, N0 := 584173272114793310771171208011209529375, pe := [(5, 4), (7, 1), (17, 1), (23, 1), (341496980410547788539961246919231, 1)], hprime := hprime_5722, heq := rfl },
  { C := 125067215, D := 65691648, P := 887368319, Q := 844710144, lo := 936178, hi := 1872352, k := 118546793039, N0 := 12316725452215743309077099823726001, pe := [(17, 1), (23, 1), (97, 1), (167, 1), (1944600074333745035424513089, 1)], hprime := hprime_5723, heq := rfl },
  { C := 125067215, D := 65691648, P := 67506678637, Q := 64261451520, lo := 936495, hi := 1872986, k := 9015412223965, N0 := 71282168638609227483859646302999449635, pe := [(5, 1), (7, 1), (30022747, 1), (67836343878678035580212036563, 1)], hprime := hprime_5724, heq := rfl },
  { C := 125067215, D := 65691648, P := 193226116961, Q := 183937219200, lo := 936606, hi := 1873208, k := 25801993949585, N0 := 584008374420939142629592854264598818415, pe := [(5, 1), (7, 1), (23, 1), (1014953, 1), (843560731451, 1), (847346242729114801, 1)], hprime := hprime_5725, heq := rfl },
  { C := 125067215, D := 65691648, P := 31448247671, Q := 29936417280, lo := 9368300, hi := 18736597, k := 419835548615, N0 := 15469629298084164898998101326234774585, pe := [(5, 1), (7, 1), (23, 1), (743, 1), (2617, 1), (15731, 1), (628253850344928262936777, 1)], hprime := hprime_5726, heq := rfl },
  { C := 125067215, D := 65691648, P := 193205659109, Q := 183917744640, lo := 937426, hi := 1874849, k := 25776687522005, N0 := 583884716425790672076993711360007364395, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (13685332624535114779725623142154163, 1)], hprime := hprime_5727, heq := rfl },
  { C := 125067215, D := 65691648, P := 193202249467, Q := 183914498880, lo := 937563, hi := 1875122, k := 25772469784075, N0 := 583864108032869439947692572743022670325, pe := [(5, 2), (7, 1), (23, 1), (331, 1), (188477732987, 1), (2325186810097897417589, 1)], hprime := hprime_5728, heq := rfl },
  { C := 125067215, D := 65691648, P := 13049724323, Q := 12422389056, lo := 937568, hi := 1875132, k := 1740776238131, N0 := 2663729349368577401747916984482698189, pe := [(7, 1), (17, 1), (23, 1), (9439, 1), (199621, 1), (92535859699, 1), (5581783935037, 1)], hprime := hprime_5729, heq := rfl },
  { C := 125067215, D := 65691648, P := 130792232819, Q := 124504699200, lo := 937623, hi := 1875243, k := 17446080634115, N0 := 267578570422318598275807049475420037885, pe := [(5, 1), (7, 1), (2836267220337379, 1), (2695480156893273005909, 1)], hprime := hprime_5730, heq := rfl },
  { C := 125067215, D := 65691648, P := 7936647127, Q := 7555111200, lo := 937765, hi := 1875527, k := 1058490873895, N0 := 985284303683861316228003227219462105, pe := [(5, 1), (7, 1), (13, 1), (5233, 1), (313741007, 1), (1318949436479084416001, 1)], hprime := hprime_5731, heq := rfl },
  { C := 125067215, D := 65691648, P := 84518948119, Q := 80455818240, lo := 9381241, hi := 18762480, k := 1126775300455, N0 := 111736527711801290181127072649129057945, pe := [(5, 1), (7, 2), (121609, 1), (45853627, 1), (81788016469763492335927, 1)], hprime := hprime_5732, heq := rfl },
  { C := 125067215, D := 65691648, P := 7027037683, Q := 6689229120, lo := 938172, hi := 1876342, k := 936771916675, N0 := 772381718687434102387601816053017725, pe := [(5, 2), (7, 1), (29, 2), (7561, 1), (13130860243, 1), (52859801080956209, 1)], hprime := hprime_5733, heq := rfl },
  { C := 125067215, D := 65691648, P := 10630835183, Q := 10119782400, lo := 938265, hi := 1876527, k := 1417052965055, N0 := 1767755475442643958300757707029722945, pe := [(5, 1), (7, 1), (13, 1), (114217, 1), (28583760181, 1), (1190037607323209027, 1)], hprime := hprime_5734, heq := rfl },
  { C := 125067215, D := 65691648, P := 65070039863, Q := 61941888960, lo := 9392754, hi := 18785504, k := 866426420615, N0 := 66229145229021604783800795082560766585, pe := [(5, 1), (7, 1), (149, 1), (94907, 1), (133812471329775827645616957317, 1)], hprime := hprime_5735, heq := rfl },
  { C := 125067215, D := 65691648, P := 31987595209, Q := 30449865600, lo := 939562, hi := 1879121, k := 4257948044665, N0 := 16004812972377487560287030334250611335, pe := [(5, 1), (7, 1), (23, 1), (2543, 1), (7237, 1), (95191, 1), (53436451, 1), (212381309623837, 1)], hprime := hprime_5736, heq := rfl },
  { C := 125067215, D := 65691648, P := 130764842851, Q := 124478625600, lo := 940039, hi := 1880076, k := 17397590747635, N0 := 267466511030481057520105884157728036365, pe := [(5, 1), (7, 1), (75958639969, 1), (100606070860081089394098031, 1)], hprime := hprime_5737, heq := rfl },
  { C := 125067215, D := 65691648, P := 88683834637, Q := 84420564480, lo := 940114, hi := 1880225, k := 11797992800125, N0 := 123020176867932303974087427515961606275, pe := [(5, 2), (7, 1), (702972439245327451280499585805494893, 1)], hprime := hprime_5738, heq := rfl },
  { C := 125067215, D := 65691648, P := 193134056627, Q := 183849583680, lo := 940309, hi := 1880616, k := 25688115025475, N0 := 583452016550655575129592912430161684925, pe := [(5, 2), (7, 1), (23, 1), (1481, 1), (8311, 1), (11776898163689449971603314347, 1)], hprime := hprime_5739, heq := rfl },
  { C := 125067215, D := 65691648, P := 15208584731, Q := 14477467200, lo := 940669, hi := 1881335, k := 2022070197035, N0 := 3617970514916148978000034848024650965, pe := [(5, 1), (7, 2), (14767226591494485624489938155202657, 1)], hprime := hprime_5740, heq := rfl },
  { C := 125067215, D := 65691648, P := 51542170633, Q := 49064400000, lo := 940764, hi := 1881525, k := 6852138302905, N0 := 41553999336182177003995038085589697095, pe := [(5, 1), (7, 1), (661, 1), (24197, 1), (110567, 1), (671361255106350985601203, 1)], hprime := hprime_5741, heq := rfl },
  { C := 125067215, D := 65691648, P := 193120418059, Q := 183836600640, lo := 940861, hi := 1881719, k := 25671244073755, N0 := 583369615711632408512926834545151292645, pe := [(5, 1), (7, 1), (19, 1), (23, 2), (864049, 1), (75439000919, 1), (25440883435300187, 1)], hprime := hprime_5742, heq := rfl },
  { C := 125067215, D := 65691648, P := 130751147867, Q := 124465588800, lo := 941253, hi := 1882502, k := 17373345804395, N0 := 267410490135671673619613412449175539605, pe := [(5, 1), (7, 1), (12047627, 1), (199253679368827, 1), (3182750044185007, 1)], hprime := hprime_5743, heq := rfl },
  { C := 125067215, D := 65691648, P := 174237820663, Q := 165861581760, lo := 9419614, hi := 18839225, k := 2313411417415, N0 := 474866863144063225067107217739700185785, pe := [(5, 1), (7, 1), (23, 1), (421, 1), (1401179867939579602151361643350497, 1)], hprime := hprime_5744, heq := rfl },
  { C := 125067215, D := 65691648, P := 10629140981, Q := 10118169600, lo := 942007, hi := 1884011, k := 1411198963685, N0 := 1767192069852578263133503375986700315, pe := [(5, 1), (7, 1), (289531638481, 1), (174389238636182228179289, 1)], hprime := hprime_5745, heq := rfl },
  { C := 125067215, D := 65691648, P := 88673499931, Q := 84410726400, lo := 942119, hi := 1884235, k := 11771513352235, N0 := 122991506126955165255335810432824823765, pe := [(5, 1), (7, 1), (13, 1), (14170867, 1), (19075120984257670262709830449, 1)], hprime := hprime_5746, heq := rfl },
  { C := 125067215, D := 65691648, P := 10059591613, Q := 9576000000, lo := 942120, hi := 1884238, k := 1335420732205, N0 := 1582880465179505750229866880899267795, pe := [(5, 1), (7, 1), (19, 2), (48399539, 1), (272824843, 1), (9487411419937721, 1)], hprime := hprime_5747, heq := rfl },
  { C := 125067215, D := 65691648, P := 130734029137, Q := 124449292800, lo := 942774, hi := 1885545, k := 17343039625345, N0 := 267340472268199993566521051829385078655, pe := [(5, 1), (7, 1), (37, 1), (43, 1), (179, 1), (4349, 1), (8243, 1), (748167344404953636320471, 1)], hprime := hprime_5748, heq := rfl },
  { C := 125067215, D := 65691648, P := 88670055029, Q := 84407447040, lo := 942789, hi := 1885575, k := 11762686869605, N0 := 122981949955818570600919192347216592795, pe := [(5, 1), (7, 1), (2097645135452791, 1), (1675102208352892941407, 1)], hprime := hprime_5749, heq := rfl },
  { C := 125067215, D := 65691648, P := 22737599641, Q := 21644542080, lo := 942883, hi := 1885764, k := 3015996225865, N0 := 8086799009803907493395333685362673335, pe := [(5, 1), (7, 3), (163, 1), (19558289, 1), (1479088162560702384504767, 1)], hprime := hprime_5750, heq := rfl },
  { C := 125067215, D := 65691648, P := 130730605391, Q := 124446033600, lo := 943079, hi := 1886155, k := 17336978389535, N0 := 267326469794844330865572343574213674465, pe := [(5, 1), (7, 1), (109, 1), (6963259, 1), (21773201, 1), (462181534400160696229, 1)], hprime := hprime_5751, heq := rfl },
  { C := 125067215, D := 65691648, P := 6810625907, Q := 6483220800, lo := 943490, hi := 1886978, k := 902804417795, N0 := 725540183656388065118182697749566205, pe := [(5, 1), (7, 2), (29, 1), (1097, 1), (161732494939, 1), (575563804457353487, 1)], hprime := hprime_5752, heq := rfl },
  { C := 125067215, D := 65691648, P := 43965625243, Q := 41852079360, lo := 943832, hi := 1887661, k := 5825894662315, N0 := 30235275188382665512702496115202604885, pe := [(5, 1), (7, 2), (13, 1), (37, 1), (349, 1), (338777, 1), (2170018419168405830119421, 1)], hprime := hprime_5753, heq := rfl },
  { C := 125067215, D := 65691648, P := 193041996293, Q := 183761948160, lo := 944046, hi := 1888090, k := 25574236101365, N0 := 582895923814932279023954630917444461835, pe := [(5, 1), (7, 1), (23, 2), (23819148107, 1), (1321724916158771491158427, 1)], hprime := hprime_5754, heq := rfl },
  { C := 125067215, D := 65691648, P := 7935270611, Q := 7553800800, lo := 944427, hi := 1888851, k := 1050842318435, N0 := 984942554486007597488755081374513565, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (291817, 1), (118573748543, 1), (1331074945396499, 1)], hprime := hprime_5755, heq := rfl },
  { C := 125067215, D := 65691648, P := 193031767367, Q := 183752210880, lo := 944464, hi := 1888924, k := 25561582887575, N0 := 582834152099516127073597393485273406825, pe := [(5, 2), (7, 1), (23, 1), (313, 1), (99318911, 1), (7597928599, 1), (613066538541649, 1)], hprime := hprime_5756, heq := rfl },
  { C := 125067215, D := 65691648, P := 695776421, Q := 662328576, lo := 944701, hi := 1889398, k := 92112728981, N0 := 7572282916966526685100768330468459, pe := [(7, 1), (13, 1), (41, 1), (1606457, 1), (1863893, 1), (6461821, 1), (104895432209, 1)], hprime := hprime_5757, heq := rfl },
  { C := 125067215, D := 65691648, P := 88659720323, Q := 84397608960, lo := 944806, hi := 1889609, k := 11736207421715, N0 := 122953283669976141393171100916703989485, pe := [(5, 1), (7, 1), (2699, 1), (164513, 1), (246523, 1), (5183183, 1), (6191772545020537, 1)], hprime := hprime_5758, heq := rfl },
  { C := 125067215, D := 65691648, P := 13046826209, Q := 12419630160, lo := 944851, hi := 1889700, k := 1726973169425, N0 := 2662546324079092892351419640485032175, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (37, 1), (887, 1), (95330761, 1), (360070031, 1), (34541165419, 1)], hprime := hprime_5759, heq := rfl },
  { C := 125067215, D := 65691648, P := 31984023371, Q := 30446465280, lo := 945099, hi := 1890195, k := 4232530081115, N0 := 16001238774139493395722796892678802085, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (5431, 1), (3176986003, 1), (5219492021, 1), (5965305077, 1)], hprime := hprime_5760, heq := rfl },
  { C := 125067215, D := 65691648, P := 24292706681, Q := 23124890880, lo := 945295, hi := 1890587, k := 3214050177065, N0 := 9230797639213320311843937212477362135, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (43, 1), (199, 1), (34439, 1), (1828423, 1), (4917229137931549, 1)], hprime := hprime_5761, heq := rfl },
  { C := 125067215, D := 65691648, P := 174231001379, Q := 165855090240, lo := 9453717, hi := 18907430, k := 2304975941555, N0 := 474829693206303257111745262041776672845, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (131, 1), (353866846614709, 1), (240079428105787867, 1)], hprime := hprime_5762, heq := rfl },
  { C := 125067215, D := 65691648, P := 15163299001, Q := 14434358400, lo := 945395, hi := 1890788, k := 2005969934185, N0 := 3596456527648598372326887568659441815, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (211, 1), (4161811, 1), (57164198557631182287307, 1)], hprime := hprime_5763, heq := rfl },
  { C := 125067215, D := 65691648, P := 193007899873, Q := 183729490560, lo := 945439, hi := 1890875, k := 25532058722065, N0 := 582690030826246902150751024814679761135, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (101, 1), (30334674451, 1), (3526193921974459643071, 1)], hprime := hprime_5764, heq := rfl },
  { C := 125067215, D := 65691648, P := 193001080589, Q := 183722999040, lo := 945718, hi := 1891433, k := 25523623246205, N0 := 582648856592864728362848767138517272195, pe := [(5, 1), (7, 1), (23, 1), (93042607954694143, 1), (7779096216291363193, 1)], hprime := hprime_5765, heq := rfl },
  { C := 125067215, D := 65691648, P := 130689520439, Q := 124406923200, lo := 946754, hi := 1893506, k := 17264243559815, N0 := 267158468718181884505601705100610712185, pe := [(5, 1), (7, 1), (19, 1), (41, 1), (2551, 1), (490927, 1), (7824130163335241962898977, 1)], hprime := hprime_5766, heq := rfl },
  { C := 125067215, D := 65691648, P := 174227591737, Q := 165851844480, lo := 9470862, hi := 18941721, k := 2300758203625, N0 := 474811108782967635832406592135863722775, pe := [(5, 2), (7, 1), (23, 1), (187055112707, 1), (630645648537352460081093, 1)], hprime := hprime_5767, heq := rfl },
  { C := 125067215, D := 65691648, P := 192966984169, Q := 183690541440, lo := 947116, hi := 1894229, k := 25481445866905, N0 := 582443007247728367357029796479657083495, pe := [(5, 1), (7, 1), (23, 1), (14783, 1), (48943494961917257430331028756773, 1)], hprime := hprime_5768, heq := rfl },
  { C := 125067215, D := 65691648, P := 7934582353, Q := 7553145600, lo := 947794, hi := 1895586, k := 1047018040705, N0 := 984771702116598605493130222355911295, pe := [(5, 1), (7, 1), (13, 1), (881, 1), (136739, 1), (3550667, 1), (6513677, 1), (776818738429, 1)], hprime := hprime_5769, heq := rfl },
  { C := 125067215, D := 65691648, P := 34259199553, Q := 32612267520, lo := 947821, hi := 1895639, k := 4520588391025, N0 := 18358696393009328973756495363813887375, pe := [(5, 3), (7, 1), (20981367306296375970007423272930157, 1)], hprime := hprime_5770, heq := rfl },
  { C := 125067215, D := 65691648, P := 192946526317, Q := 183671066880, lo := 947957, hi := 1895911, k := 25456139439325, N0 := 582319515098066157100492268261902775075, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (71, 1), (23753, 1), (26852671, 1), (74295531870026510257, 1)], hprime := hprime_5771, heq := rfl },
  { C := 125067215, D := 65691648, P := 67472018057, Q := 64228456320, lo := 948206, hi := 1896408, k := 8899494929465, N0 := 71208988361211848737363311764575624135, pe := [(5, 1), (7, 1), (5167, 1), (309313, 1), (1273005080415509772412042691, 1)], hprime := hprime_5772, heq := rfl },
  { C := 125067215, D := 65691648, P := 192939707033, Q := 183664575360, lo := 948238, hi := 1896472, k := 25447703963465, N0 := 582278353957748688072805401218911639735, pe := [(5, 1), (7, 1), (23, 1), (723327147773600854748826585365107627, 1)], hprime := hprime_5773, heq := rfl },
  { C := 125067215, D := 65691648, P := 130672401709, Q := 124390627200, lo := 948295, hi := 1896587, k := 17233937380765, N0 := 267088483854870403742602260544420891235, pe := [(5, 1), (7, 1), (7631099538710582964074350301269168321, 1)], hprime := hprime_5774, heq := rfl },
  { C := 125067215, D := 65691648, P := 10626317311, Q := 10115481600, lo := 948313, hi := 1896623, k := 1401442294735, N0 := 1766253260083544443161327202447369265, pe := [(5, 1), (7, 1), (210773, 1), (1679981, 1), (15228637, 1), (9358463490087559, 1)], hprime := hprime_5775, heq := rfl },
  { C := 125067215, D := 65691648, P := 192936297391, Q := 183661329600, lo := 948378, hi := 1896753, k := 25443486225535, N0 := 582257773933134316257304275640464878465, pe := [(5, 1), (7, 1), (23, 1), (723301582525632691002862454211757613, 1)], hprime := hprime_5776, heq := rfl },
  { C := 125067215, D := 65691648, P := 192929478107, Q := 183654838080, lo := 948659, hi := 1897315, k := 25435050749675, N0 := 582216614974994298022986640369668968725, pe := [(5, 2), (7, 1), (23, 1), (325459, 1), (444449502631720790944852975151, 1)], hprime := hprime_5777, heq := rfl },
  { C := 125067215, D := 65691648, P := 88639050911, Q := 84377932800, lo := 948868, hi := 1897732, k := 11683248525935, N0 := 122895961122344379377432850774083186065, pe := [(5, 1), (7, 1), (983, 1), (3572037817827187309328087509782973, 1)], hprime := hprime_5778, heq := rfl },
  { C := 125067215, D := 65691648, P := 192919249181, Q := 183645100800, lo := 949081, hi := 1898159, k := 25422397535885, N0 := 582154879265506084163221727178719136115, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (571, 1), (581957969, 1), (50257698749, 1), (1056156991073, 1)], hprime := hprime_5779, heq := rfl },
  { C := 125067215, D := 65691648, P := 192915839539, Q := 183641855040, lo := 949222, hi := 1898440, k := 25418179797955, N0 := 582134301423069163141089833372467600445, pe := [(5, 1), (7, 1), (23, 1), (723148200525551755454769979344680249, 1)], hprime := hprime_5780, heq := rfl },
  { C := 125067215, D := 65691648, P := 28308961721, Q := 26948073600, lo := 949603, hi := 1899202, k := 3728431508585, N0 := 12535316328197101231276669046138475415, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (271, 1), (2507767948432929899557109356957, 1)], hprime := hprime_5781, heq := rfl },
  { C := 125067215, D := 65691648, P := 192905610613, Q := 183632117760, lo := 949644, hi := 1899285, k := 25405526584165, N0 := 582072570077935850868063383725908219035, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (28610777133937, 1), (6726829250935818443, 1)], hprime := hprime_5782, heq := rfl },
  { C := 125067215, D := 65691648, P := 192898791329, Q := 183625626240, lo := 949926, hi := 1899849, k := 25397091108305, N0 := 582031417666328185013853443771697986095, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (421, 1), (10729, 1), (3648263, 1), (10429807, 1), (145060375756579, 1)], hprime := hprime_5783, heq := rfl },
  { C := 125067215, D := 65691648, P := 192895381687, Q := 183622380480, lo := 950067, hi := 1900131, k := 25392873370375, N0 := 582010842006068714785090781737641676025, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (98713, 1), (39590329420186309795320995701, 1)], hprime := hprime_5784, heq := rfl },
  { C := 125067215, D := 65691648, P := 24867310693, Q := 23671872000, lo := 950244, hi := 1900486, k := 3272936882005, N0 := 9672640708308032973193555679572557995, pe := [(5, 1), (7, 2), (19, 1), (353, 1), (112555381139, 1), (52297918326957480487, 1)], hprime := hprime_5785, heq := rfl },
  { C := 125067215, D := 65691648, P := 192888562403, Q := 183615888960, lo := 950349, hi := 1900695, k := 25384437894515, N0 := 581969691776638499724250073555626668685, pe := [(5, 1), (7, 1), (23, 1), (1042043, 1), (2557757, 1), (271243640691884630120167, 1)], hprime := hprime_5786, heq := rfl },
  { C := 125067215, D := 65691648, P := 192868104551, Q := 183596414400, lo := 951196, hi := 1902390, k := 25359131466935, N0 := 581846249817057657715204876098362549065, pe := [(5, 1), (7, 1), (23, 1), (30293, 1), (37084141, 1), (643401176368049343699941, 1)], hprime := hprime_5787, heq := rfl },
  { C := 125067215, D := 65691648, P := 33643711571, Q := 32026337280, lo := 9515311, hi := 19030619, k := 442205830115, N0 := 17704954132036539466189446988672173085, pe := [(5, 1), (7, 1), (29, 1), (17443304563582797503634923141548939, 1)], hprime := hprime_5788, heq := rfl },
  { C := 125067215, D := 65691648, P := 192854465983, Q := 183583431360, lo := 951762, hi := 1903522, k := 25342260515215, N0 := 581763962451261932353738850367503887985, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (305093, 1), (5181758339, 1), (6438477580700282581, 1)], hprime := hprime_5789, heq := rfl },
  { C := 125067215, D := 65691648, P := 15566762863, Q := 14818426560, lo := 951959, hi := 1903915, k := 2045145905215, N0 := 3790391186923450505410688497139713985, pe := [(5, 1), (7, 2), (2029, 1), (7624930722731516491306038959857, 1)], hprime := hprime_5790, heq := rfl },
  { C := 125067215, D := 65691648, P := 192844237057, Q := 183573694080, lo := 952187, hi := 1904372, k := 25329607301425, N0 := 581702250745725677221035486670701536975, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (2726835817394706092680349169908363, 1)], hprime := hprime_5791, heq := rfl },
  { C := 125067215, D := 65691648, P := 29133791849, Q := 27733251840, lo := 952202, hi := 1904400, k := 3826593134105, N0 := 13276433982665302135859347970406648295, pe := [(5, 1), (7, 1), (1493, 1), (3449, 1), (30091, 1), (233297, 1), (14634649, 1), (717021714667, 1)], hprime := hprime_5792, heq := rfl },
  { C := 125067215, D := 65691648, P := 174217362811, Q := 165842107200, lo := 9522677, hi := 19045350, k := 2288104989835, N0 := 474755357695138222787759814190320098165, pe := [(5, 1), (7, 1), (23, 1), (589758208316941891661813433776795153, 1)], hprime := hprime_5793, heq := rfl },
  { C := 125067215, D := 65691648, P := 192834008131, Q := 183563956800, lo := 952613, hi := 1905222, k := 25316954087635, N0 := 581640542313455598278385970632192024365, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (8118368934516792494638648483944337, 1)], hprime := hprime_5794, heq := rfl },
  { C := 125067215, D := 65691648, P := 130621045519, Q := 124341739200, lo := 952950, hi := 1905897, k := 17143018843615, N0 := 266878584271869626937092120315185828385, pe := [(5, 1), (7, 1), (633978611235373, 1), (12027381164972429708407, 1)], hprime := hprime_5795, heq := rfl },
  { C := 125067215, D := 65691648, P := 88618381499, Q := 84358256640, lo := 952966, hi := 1905929, k := 11630289630155, N0 := 122838651940116745894705177589334920245, pe := [(5, 1), (7, 2), (47, 1), (123517, 1), (2916737, 1), (29610592232084279266427, 1)], hprime := hprime_5796, heq := rfl },
  { C := 125067215, D := 65691648, P := 192803321353, Q := 183534744960, lo := 953891, hi := 1907780, k := 25278994446265, N0 := 581455436656242418590760508466420516935, pe := [(5, 1), (7, 1), (23, 1), (53, 2), (2657, 1), (5333, 1), (18147035044024910104016423, 1)], hprime := hprime_5797, heq := rfl },
  { C := 125067215, D := 65691648, P := 192796502069, Q := 183528253440, lo := 954176, hi := 1908349, k := 25270558970405, N0 := 581414306066409260670242886234162539995, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (701, 1), (2195666687593, 1), (24697432179434846177, 1)], hprime := hprime_5798, heq := rfl },
  { C := 125067215, D := 65691648, P := 67454687767, Q := 64211958720, lo := 954176, hi := 1908349, k := 8841536282215, N0 := 71172412316422910416066065019467391385, pe := [(5, 1), (7, 1), (13, 2), (89, 1), (17839, 1), (7578729821709258618970536989, 1)], hprime := hprime_5799, heq := rfl },
  { C := 125067215, D := 65691648, P := 192786273143, Q := 183518516160, lo := 954603, hi := 1909204, k := 25257905756615, N0 := 581352612909381337281177992601019606585, pe := [(5, 1), (7, 1), (23, 1), (2504237272963, 1), (288382082117628296242519, 1)], hprime := hprime_5800, heq := rfl },
  { C := 125067215, D := 65691648, P := 7933205837, Q := 7551835200, lo := 954603, hi := 1909204, k := 1039369485245, N0 := 984430041836816356249878932126450755, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (1289, 1), (5807947765445342730290381341, 1)], hprime := hprime_5801, heq := rfl },
  { C := 125067215, D := 65691648, P := 192782863501, Q := 183515270400, lo := 954746, hi := 1909489, k := 25253688018685, N0 := 581332049251097846415946105314037037315, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (199, 1), (91249, 1), (3515047, 1), (240723340681214117737, 1)], hprime := hprime_5802, heq := rfl },
  { C := 125067215, D := 65691648, P := 15159471979, Q := 14430715200, lo := 954983, hi := 1909963, k := 1985329230715, N0 := 3594641319654504831584271299266481285, pe := [(5, 1), (17, 1), (23, 1), (2680283, 1), (236503621217, 1), (2900616771658357, 1)], hprime := hprime_5803, heq := rfl },
  { C := 125067215, D := 65691648, P := 130597079297, Q := 124318924800, lo := 955139, hi := 1910275, k := 17100590192945, N0 := 266780659370028546042711327507067791055, pe := [(5, 1), (7, 1), (31, 1), (197, 1), (701, 1), (1427, 1), (36272783, 1), (34398183459337403879, 1)], hprime := hprime_5804, heq := rfl },
  { C := 125067215, D := 65691648, P := 17514024571, Q := 16672078080, lo := 955360, hi := 1910717, k := 2292783211915, N0 := 4797989818549706980665027163462343285, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (163, 1), (7907, 1), (87254579296227280134310469, 1)], hprime := hprime_5805, heq := rfl },
  { C := 125067215, D := 65691648, P := 67451221709, Q := 64208659200, lo := 955380, hi := 1910756, k := 8829944552765, N0 := 71165098234977902835962689312374039235, pe := [(5, 1), (7, 1), (2033288520999368652456076837496401121, 1)], hprime := hprime_5806, heq := rfl },
  { C := 125067215, D := 65691648, P := 24289064323, Q := 23121423360, lo := 955450, hi := 1910896, k := 3179414724115, N0 := 9228029680114313285923987895955055085, pe := [(5, 1), (7, 1), (43, 1), (7443563, 1), (9234647, 1), (89201327036435235697, 1)], hprime := hprime_5807, heq := rfl },
  { C := 125067215, D := 65691648, P := 192752176723, Q := 183486058560, lo := 956031, hi := 1912059, k := 25215728377315, N0 := 581146992692877309579128358022658105885, pe := [(5, 1), (7, 1), (23, 1), (313, 1), (1483039, 1), (1555224914144622602917191551, 1)], hprime := hprime_5808, heq := rfl },
  { C := 125067215, D := 65691648, P := 130586808059, Q := 124309147200, lo := 956080, hi := 1912158, k := 17082406485515, N0 := 266738697055647163636325521361807786485, pe := [(5, 1), (7, 1), (43, 1), (1531, 1), (189433, 1), (611109025212949363467838439, 1)], hprime := hprime_5809, heq := rfl },
  { C := 125067215, D := 65691648, P := 88601156989, Q := 84341859840, lo := 956410, hi := 1912817, k := 11586157217005, N0 := 122790904497944093955148529555975109395, pe := [(5, 1), (7, 1), (1406493619, 1), (2494367204864025031987792363, 1)], hprime := hprime_5810, heq := rfl },
  { C := 125067215, D := 65691648, P := 192731718871, Q := 183466584000, lo := 956890, hi := 1913777, k := 25190421949735, N0 := 581023638020394499304852431453203010265, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (2234577382152546965770637968783351, 1)], hprime := hprime_5811, heq := rfl },
  { C := 125067215, D := 65691648, P := 88597712087, Q := 84338580480, lo := 957102, hi := 1914201, k := 11577330734375, N0 := 122781356123293240944988081362459192025, pe := [(5, 2), (7, 1), (29, 1), (5051, 1), (6872897, 1), (696913978115097953528441, 1)], hprime := hprime_5812, heq := rfl },
  { C := 125067215, D := 65691648, P := 10622364173, Q := 10111718400, lo := 957291, hi := 1914578, k := 1387782958205, N0 := 1764939345457156006344100753710289795, pe := [(5, 1), (7, 1), (419, 1), (120350449741367610388278264828523, 1)], hprime := hprime_5813, heq := rfl },
  { C := 125067215, D := 65691648, P := 192714670661, Q := 183450355200, lo := 957607, hi := 1915211, k := 25169333260085, N0 := 580920852461638806879231471601218547915, pe := [(5, 1), (7, 1), (23, 1), (146255964903599777, 1), (4934094899903743439, 1)], hprime := hprime_5814, heq := rfl },
  { C := 125067215, D := 65691648, P := 192711261019, Q := 183447109440, lo := 957750, hi := 1915498, k := 25165115522155, N0 := 580900296440976393790791895516919268245, pe := [(5, 1), (7, 1), (23, 1), (710089, 1), (70026773, 1), (14512051776558250793797, 1)], hprime := hprime_5815, heq := rfl },
  { C := 125067215, D := 65691648, P := 67444289593, Q := 64202060160, lo := 957796, hi := 1915589, k := 8806761093865, N0 := 71150471199600667759912011540115629335, pe := [(5, 1), (7, 1), (23, 1), (88385678508820705291816163403870347, 1)], hprime := hprime_5816, heq := rfl },
  { C := 125067215, D := 65691648, P := 121835713283, Q := 115978632000, lo := 9584108, hi := 19168213, k := 1589887755155, N0 := 232186103775199116933984021507620084845, pe := [(5, 1), (7, 1), (219627613, 1), (30205166776052897050658980859, 1)], hprime := hprime_5817, heq := rfl },
  { C := 125067215, D := 65691648, P := 192690803167, Q := 183427634880, lo := 958613, hi := 1917222, k := 25139809094575, N0 := 580776967954622993036946750213806879825, pe := [(5, 2), (7, 1), (23, 1), (144292414398664097648930869618337113, 1)], hprime := hprime_5818, heq := rfl },
  { C := 125067215, D := 65691648, P := 192683983883, Q := 183421143360, lo := 958901, hi := 1917798, k := 25131373618715, N0 := 580735861368741793843490677475696384485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (479, 1), (33247, 1), (44108708764332534032560427, 1)], hprime := hprime_5819, heq := rfl },
  { C := 125067215, D := 65691648, P := 12573527359, Q := 11969072640, lo := 9589210, hi := 19178417, k := 163990186255, N0 := 2472869884909235944937781938101180145, pe := [(5, 1), (7, 2), (10093346469017289571174620155515021, 1)], hprime := hprime_5820, heq := rfl },
  { C := 125067215, D := 65691648, P := 192680574241, Q := 183417897600, lo := 959044, hi := 1918086, k := 25127155880785, N0 := 580715308621345556945104949049689943215, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (101, 1), (7225286490892913, 1), (10191056619437783, 1)], hprime := hprime_5821, heq := rfl },
  { C := 125067215, D := 65691648, P := 88587377381, Q := 84328742400, lo := 959184, hi := 1918365, k := 11550851286485, N0 := 122752713226908036670008499608223529515, pe := [(5, 1), (7, 1), (37, 1), (8689, 1), (65101, 1), (167572934443360067205911753, 1)], hprime := hprime_5822, heq := rfl },
  { C := 125067215, D := 65691648, P := 192673754957, Q := 183411406080, lo := 959333, hi := 1918662, k := 25118720404925, N0 := 580674204217641808545018108083774673475, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (397, 1), (9743, 1), (213821, 1), (597730097, 1), (17166392478461, 1)], hprime := hprime_5823, heq := rfl },
  { C := 125067215, D := 65691648, P := 51510722239, Q := 49034462400, lo := 959444, hi := 1918885, k := 6714629776015, N0 := 41503305700664818959559796998594927985, pe := [(5, 1), (7, 2), (61, 1), (251, 1), (122453536651, 1), (90352820786405550473, 1)], hprime := hprime_5824, heq := rfl },
  { C := 125067215, D := 65691648, P := 11641594981, Q := 11081952000, lo := 959499, hi := 1918995, k := 1517442144085, N0 := 2119885393098169191357877762501535915, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (14923, 1), (880048705153, 1), (684362232553609, 1)], hprime := hprime_5825, heq := rfl },
  { C := 125067215, D := 65691648, P := 130549146853, Q := 124273296000, lo := 959550, hi := 1919097, k := 17015732891605, N0 := 266584863473141376427768171461379428395, pe := [(5, 1), (7, 1), (41, 2), (89, 1), (4357, 1), (11684823653308799398677990269, 1)], hprime := hprime_5826, heq := rfl },
  { C := 125067215, D := 65691648, P := 192663526031, Q := 183401668800, lo := 959765, hi := 1919527, k := 25106067191135, N0 := 580612550339807999436599386350145800865, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (101, 1), (233, 1), (4637, 1), (8311, 1), (15005379934538480984551, 1)], hprime := hprime_5827, heq := rfl },
  { C := 125067215, D := 65691648, P := 130545723107, Q := 124270036800, lo := 959867, hi := 1919730, k := 17009671655795, N0 := 266570880802281833300875212844368408205, pe := [(5, 1), (7, 1), (13, 1), (1759360420809899, 1), (333001732201992438049, 1)], hprime := hprime_5828, heq := rfl },
  { C := 125067215, D := 65691648, P := 24863675387, Q := 23668411200, lo := 959994, hi := 1919985, k := 3239223177995, N0 := 9669812760884272019511328530718838005, pe := [(5, 1), (7, 1), (12227, 1), (22595924151197635255725218265709, 1)], hprime := hprime_5829, heq := rfl },
  { C := 125067215, D := 65691648, P := 88580487577, Q := 84322183680, lo := 960578, hi := 1921152, k := 11533198321225, N0 := 122733619818957362782940247460659829175, pe := [(5, 2), (7, 1), (29, 1), (173, 1), (3491, 1), (103349, 1), (387458565189802536757727, 1)], hprime := hprime_5830, heq := rfl },
  { C := 125067215, D := 65691648, P := 192639658537, Q := 183378948480, lo := 960776, hi := 1921549, k := 25076543025625, N0 := 580468704020897574478276220976150580775, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (41, 1), (156255346543, 1), (1731612968052417440909, 1)], hprime := hprime_5831, heq := rfl },
  { C := 125067215, D := 65691648, P := 130535451869, Q := 124260259200, lo := 960818, hi := 1921633, k := 16991487948365, N0 := 266528934989980550539535864730908723635, pe := [(5, 1), (7, 1), (418843, 1), (3445671013555157, 1), (5276564466793111, 1)], hprime := hprime_5832, heq := rfl },
  { C := 125067215, D := 65691648, P := 174200314601, Q := 165825878400, lo := 9610320, hi := 19220637, k := 2267016300185, N0 := 474662446489347370357912623521731475815, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (59, 1), (111489377, 1), (89195274547, 1), (77306906285671, 1)], hprime := hprime_5833, heq := rfl },
  { C := 125067215, D := 65691648, P := 6773557327, Q := 6447934080, lo := 961262, hi := 1922522, k := 881290393375, N0 := 717663785269338731012373202270669025, pe := [(5, 2), (7, 1), (17, 1), (23, 2), (41154034693, 1), (11080668695894468227, 1)], hprime := hprime_5834, heq := rfl },
  { C := 125067215, D := 65691648, P := 130528604377, Q := 124253740800, lo := 961454, hi := 1922904, k := 16979365476745, N0 := 266500972948677484214759239103246747255, pe := [(5, 1), (7, 1), (1511, 1), (5039254475724259888716256766630363, 1)], hprime := hprime_5835, heq := rfl },
  { C := 125067215, D := 65691648, P := 6697251887, Q := 6375290880, lo := 9615224, hi := 19230446, k := 87112555775, N0 := 701584959119978442306547608791802625, pe := [(5, 3), (7, 1), (23, 1), (239, 1), (145863449490886653459091475099, 1)], hprime := hprime_5836, heq := rfl },
  { C := 125067215, D := 65691648, P := 192608971759, Q := 183349736640, lo := 962079, hi := 1924156, k := 25038583384255, N0 := 580283784939856437623720075333070862145, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (1699, 1), (160357, 1), (44844712228185308124871897, 1)], hprime := hprime_5837, heq := rfl },
  { C := 125067215, D := 65691648, P := 31973307857, Q := 30436264320, lo := 962116, hi := 1924229, k := 4156276190465, N0 := 15990518574265057284116406671629243135, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (27691, 1), (142699, 1), (94848666387509334871391, 1)], hprime := hprime_5838, heq := rfl },
  { C := 125067215, D := 65691648, P := 130518333139, Q := 124243963200, lo := 962409, hi := 1924815, k := 16961181769315, N0 := 266459032637069568001768710333720502685, pe := [(5, 1), (7, 1), (9419, 1), (18507494153, 1), (43672694209707770716213, 1)], hprime := hprime_5839, heq := rfl },
  { C := 125067215, D := 65691648, P := 88570152871, Q := 84312345600, lo := 962676, hi := 1925349, k := 11506718873335, N0 := 122704982491490545396715072772204390665, pe := [(5, 1), (7, 2), (997, 1), (29344223, 1), (17118997981766775602553407, 1)], hprime := hprime_5840, heq := rfl },
  { C := 125067215, D := 65691648, P := 192588513907, Q := 183330262080, lo := 962950, hi := 1925898, k := 25013276956675, N0 := 580160521918826560670951883195815241725, pe := [(5, 2), (7, 1), (23, 1), (283, 1), (509326007434827874082875915278463, 1)], hprime := hprime_5841, heq := rfl },
  { C := 125067215, D := 65691648, P := 88566707969, Q := 84309066240, lo := 963377, hi := 1926752, k := 11497892390705, N0 := 122695437458190724519807268818156607695, pe := [(5, 1), (7, 1), (373, 1), (278237, 1), (33778211850936825439440978277, 1)], hprime := hprime_5842, heq := rfl },
  { C := 125067215, D := 65691648, P := 3678348169, Q := 3501520000, lo := 963816, hi := 1927628, k := 477312740665, N0 := 211637721638204928311791872690459335, pe := [(5, 1), (23, 1), (30727, 1), (208621013, 1), (243958739, 1), (1176794546261, 1)], hprime := hprime_5843, heq := rfl },
  { C := 125067215, D := 65691648, P := 192561236771, Q := 183304296000, lo := 964115, hi := 1928226, k := 24979535053235, N0 := 579996191591109598805373790219963186765, pe := [(5, 1), (7, 1), (23, 1), (7669, 1), (72103, 1), (302723, 1), (4304193331138311854993, 1)], hprime := hprime_5844, heq := rfl },
  { C := 125067215, D := 65691648, P := 130497790663, Q := 124224408000, lo := 964325, hi := 1928647, k := 16924814354455, N0 := 266375161915101795362815527613748205545, pe := [(5, 1), (7, 1), (34271032337, 1), (222074399073275027387175251, 1)], hprime := hprime_5845, heq := rfl },
  { C := 125067215, D := 65691648, P := 158113589, Q := 150512640, lo := 964487, hi := 1928971, k := 20502976805, N0 := 391044157864936881474214136997595, pe := [(5, 1), (41, 1), (1907532477389936007191288473159, 1)], hprime := hprime_5846, heq := rfl },
  { C := 125067215, D := 65691648, P := 15155644957, Q := 14427072000, lo := 964772, hi := 1929542, k := 1964688527245, N0 := 3592826569863064462395303852850032755, pe := [(5, 1), (23, 1), (167801, 1), (3344216219, 1), (55673627578883759723, 1)], hprime := hprime_5847, heq := rfl },
  { C := 125067215, D := 65691648, P := 192540778919, Q := 183284821440, lo := 964990, hi := 1929977, k := 24954228625655, N0 := 579872959120564032959774842893440724745, pe := [(5, 1), (7, 1), (23, 1), (6247, 1), (14003450287, 1), (19676388229, 1), (418489950889, 1)], hprime := hprime_5848, heq := rfl },
  { C := 125067215, D := 65691648, P := 10618975769, Q := 10108492800, lo := 965128, hi := 1930252, k := 1376074955465, N0 := 1763813522038349192277168263709492535, pe := [(5, 1), (7, 1), (281, 1), (179340469958144300180698349131621, 1)], hprime := hprime_5849, heq := rfl },
  { C := 125067215, D := 65691648, P := 88556373263, Q := 84299228160, lo := 965488, hi := 1930974, k := 11471412942815, N0 := 122666804585858616644585619782325348385, pe := [(5, 1), (7, 1), (229, 1), (32075471, 1), (292653987047, 1), (1630407025344407, 1)], hprime := hprime_5850, heq := rfl },
  { C := 125067215, D := 65691648, P := 121828865791, Q := 115972113600, lo := 9657203, hi := 19314403, k := 1577765283535, N0 := 232160005368808637189787389604607580465, pe := [(5, 1), (7, 1), (197, 1), (772459, 1), (4372687321, 1), (9968487619786287653, 1)], hprime := hprime_5851, heq := rfl },
  { C := 125067215, D := 65691648, P := 192520321067, Q := 183265346880, lo := 965867, hi := 1931731, k := 24928922198075, N0 := 579749739743083171874391286200089616325, pe := [(5, 2), (7, 1), (23, 1), (144037202420641781832146903403748973, 1)], hprime := hprime_5852, heq := rfl },
  { C := 125067215, D := 65691648, P := 192510092141, Q := 183255609600, lo := 966306, hi := 1932609, k := 24916268984285, N0 := 579688134964242005616780279340853319715, pe := [(5, 1), (7, 1), (23, 1), (12392761, 1), (58107267979075027803889954783, 1)], hprime := hprime_5853, heq := rfl },
  { C := 125067215, D := 65691648, P := 67420027187, Q := 64178963520, lo := 966355, hi := 1932708, k := 8725618987715, N0 := 71099288414664535877373412577458285885, pe := [(5, 1), (7, 1), (2031408240418986739353526073641665311, 1)], hprime := hprime_5854, heq := rfl },
  { C := 125067215, D := 65691648, P := 192506682499, Q := 183252363840, lo := 966452, hi := 1932902, k := 24912051246355, N0 := 579667600765354100462033020978506296045, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (59, 1), (1104619, 1), (126441565501, 1), (156320866565371, 1)], hprime := hprime_5855, heq := rfl },
  { C := 125067215, D := 65691648, P := 22730272613, Q := 21637566720, lo := 966552, hi := 1933100, k := 2941194826325, N0 := 8081587813984196821124876251124764075, pe := [(5, 2), (7, 1), (28277, 1), (1633147144116964685307064550417, 1)], hprime := hprime_5856, heq := rfl },
  { C := 125067215, D := 65691648, P := 192496453573, Q := 183242626560, lo := 966892, hi := 1933781, k := 24899398032565, N0 := 579606000350867835791160477663660450635, pe := [(5, 1), (7, 1), (23, 1), (421, 1), (32309, 1), (2152798919699, 1), (24588266608592237, 1)], hprime := hprime_5857, heq := rfl },
  { C := 125067215, D := 65691648, P := 192489634289, Q := 183236135040, lo := 967186, hi := 1934368, k := 24890962556705, N0 := 579564935226358201671719808597259241695, pe := [(5, 1), (7, 1), (23, 1), (1571, 1), (43889, 1), (25777234643, 1), (405077411451317147, 1)], hprime := hprime_5858, heq := rfl },
  { C := 125067215, D := 65691648, P := 130466976949, Q := 124195075200, lo := 967215, hi := 1934426, k := 16870263232165, N0 := 266249380585270285871955440581490239835, pe := [(5, 1), (7, 1), (5213881756461353, 1), (1459013747320208819777, 1)], hprime := hprime_5859, heq := rfl },
  { C := 125067215, D := 65691648, P := 13038131867, Q := 12411353472, lo := 967418, hi := 1934834, k := 1685563963307, N0 := 2658998824789402628542266102388820053, pe := [(7, 1), (17, 1), (23, 1), (541974911, 1), (7483671257, 1), (239524236064147, 1)], hprime := hprime_5860, heq := rfl },
  { C := 125067215, D := 65691648, P := 88546038557, Q := 84289390080, lo := 967609, hi := 1935216, k := 11444933494925, N0 := 122638175054877540902616614985962223475, pe := [(5, 2), (7, 2), (1423, 1), (882017, 1), (124923607, 1), (147693449, 1), (4323166747, 1)], hprime := hprime_5861, heq := rfl },
  { C := 125067215, D := 65691648, P := 192475995721, Q := 183223152000, lo := 967773, hi := 1935543, k := 24874091604985, N0 := 579482809341693835019576934008847275015, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (227, 1), (145679, 1), (275546422258721078905035689, 1)], hprime := hprime_5862, heq := rfl },
  { C := 125067215, D := 65691648, P := 130456705711, Q := 124185297600, lo := 968182, hi := 1936361, k := 16852079524735, N0 := 266207460076158489233020661450124379265, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (61, 1), (2331997, 1), (2825951, 1), (46948820041234987679, 1)], hprime := hprime_5863, heq := rfl },
  { C := 125067215, D := 65691648, P := 192435080017, Q := 183184202880, lo := 969540, hi := 1939077, k := 24823478749825, N0 := 579236466602539947757056018598734984575, pe := [(5, 2), (7, 1), (23, 1), (5081, 1), (82037, 1), (345247900053335618689051699, 1)], hprime := hprime_5864, heq := rfl },
  { C := 125067215, D := 65691648, P := 51493250909, Q := 49017830400, lo := 970156, hi := 1940310, k := 6638236149965, N0 := 41475155939227664341471349307641354035, pe := [(5, 1), (7, 1), (5419, 1), (218675854476195736385054434437779, 1)], hprime := hprime_5865, heq := rfl },
  { C := 125067215, D := 65691648, P := 192404393239, Q := 183154991040, lo := 970870, hi := 1941737, k := 24785519108455, N0 := 579051743917469382305730732453225569945, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (397, 1), (171531313, 1), (364241626739754603113821, 1)], hprime := hprime_5866, heq := rfl },
  { C := 125067215, D := 65691648, P := 192377116103, Q := 183129024960, lo := 972056, hi := 1944108, k := 24751777205015, N0 := 578887570706528877562737327075429758185, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (883, 1), (17327654626792017061707779759417, 1)], hprime := hprime_5867, heq := rfl },
  { C := 125067215, D := 65691648, P := 1568059543, Q := 1492678656, lo := 972316, hi := 1944629, k := 201696947431, N0 := 38460285567121779697781641594065689, pe := [(7, 1), (23, 1), (13099, 1), (18129762553769, 1), (1005903618014579, 1)], hprime := hprime_5868, heq := rfl },
  { C := 125067215, D := 65691648, P := 34241410883, Q := 32595333120, lo := 972692, hi := 1945380, k := 4402716062675, N0 := 18339635791179020181114770157095111725, pe := [(5, 2), (7, 1), (59, 1), (3331, 1), (38977746967, 1), (13680730311994191269, 1)], hprime := hprime_5869, heq := rfl },
  { C := 125067215, D := 65691648, P := 192356658251, Q := 183109550400, lo := 972947, hi := 1945891, k := 24726470777435, N0 := 578764456073565654559076895447449478565, pe := [(5, 1), (7, 1), (23, 1), (5791, 1), (490602221, 1), (1551897901, 1), (163064623007303, 1)], hprime := hprime_5870, heq := rfl },
  { C := 125067215, D := 65691648, P := 67399230839, Q := 64159166400, lo := 973819, hi := 1947636, k := 8656068611015, N0 := 71055432113813992500654999383105532985, pe := [(5, 1), (7, 1), (53, 1), (127, 1), (227, 1), (1201, 1), (2713, 1), (3049, 1), (3779, 1), (15773, 1), (2243790846677, 1)], hprime := hprime_5871, heq := rfl },
  { C := 125067215, D := 65691648, P := 192315742547, Q := 183070601280, lo := 974735, hi := 1949468, k := 24675857922275, N0 := 578518266086833322832402204091002980125, pe := [(5, 3), (7, 1), (23, 1), (28746249246550724115895761693962881, 1)], hprime := hprime_5872, heq := rfl },
  { C := 125067215, D := 65691648, P := 13035233753, Q := 12408594576, lo := 975189, hi := 1950375, k := 1671760894601, N0 := 2657816850552426962065994420989011319, pe := [(7, 1), (17, 1), (23, 1), (29, 1), (187948841276479, 1), (178160983975862957, 1)], hprime := hprime_5873, heq := rfl },
  { C := 125067215, D := 65691648, P := 192302103979, Q := 183057618240, lo := 975333, hi := 1950663, k := 24658986970555, N0 := 578436214396202283154813209757228683845, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (53, 1), (347, 1), (831297343170592011787031318377, 1)], hprime := hprime_5874, heq := rfl },
  { C := 125067215, D := 65691648, P := 130381383299, Q := 124113595200, lo := 975341, hi := 1950679, k := 16718732336915, N0 := 265900143855383700600560635792221135085, pe := [(5, 1), (7, 1), (47, 1), (317, 1), (838657, 1), (10419896895307, 1), (58350638128031, 1)], hprime := hprime_5875, heq := rfl },
  { C := 125067215, D := 65691648, P := 7929076289, Q := 7547904000, lo := 975645, hi := 1951287, k := 1016423818865, N0 := 983405416669755486504112483900021135, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (115163, 1), (4162243, 1), (9570557, 1), (11491050340309, 1)], hprime := hprime_5876, heq := rfl },
  { C := 125067215, D := 65691648, P := 10614457897, Q := 10104192000, lo := 975787, hi := 1951570, k := 1360464285145, N0 := 1762312982880285321713018535999074855, pe := [(5, 1), (7, 1), (50351799510865294906086243885687853, 1)], hprime := hprime_5877, heq := rfl },
  { C := 125067215, D := 65691648, P := 130374535807, Q := 124107076800, lo := 975997, hi := 1951991, k := 16706609865295, N0 := 265872214818240833565876926228159798705, pe := [(5, 1), (7, 1), (15661, 1), (49745321, 1), (9750641337121616607175823, 1)], hprime := hprime_5878, heq := rfl },
  { C := 125067215, D := 65691648, P := 88504699733, Q := 84250037760, lo := 976192, hi := 1952380, k := 11339015703365, N0 := 122523690344463559267267038195191067835, pe := [(5, 1), (7, 1), (23, 1), (7349, 1), (3924498018131, 1), (5277300532979871313, 1)], hprime := hprime_5879, heq := rfl },
  { C := 125067215, D := 65691648, P := 192281646127, Q := 183038143680, lo := 976231, hi := 1952459, k := 24633680542975, N0 := 578313147771142977605275877117543367425, pe := [(5, 2), (7, 1), (23, 1), (229, 1), (627424826028525837538610623686613, 1)], hprime := hprime_5880, heq := rfl },
  { C := 125067215, D := 65691648, P := 130371112061, Q := 124103817600, lo := 976326, hi := 1952649, k := 16700548629485, N0 := 265858250849738736703369953380522474515, pe := [(5, 1), (7, 1), (69310186520087, 1), (109593559123908053514967, 1)], hprime := hprime_5881, heq := rfl },
  { C := 125067215, D := 65691648, P := 121818594553, Q := 115962336000, lo := 9768976, hi := 19537949, k := 1559581576105, N0 := 232120860509569600847666851422055543895, pe := [(5, 1), (7, 1), (417643, 1), (81739201, 1), (202218851, 1), (960702441148829, 1)], hprime := hprime_5882, heq := rfl },
  { C := 125067215, D := 65691648, P := 14704285633, Q := 13997410560, lo := 977086, hi := 1954169, k := 1882154183665, N0 := 3382012927676443883874796222271083535, pe := [(5, 1), (7, 1), (434065831, 1), (222613562021553222739801171, 1)], hprime := hprime_5883, heq := rfl },
  { C := 125067215, D := 65691648, P := 10613893163, Q := 10103654400, lo := 977136, hi := 1954269, k := 1358512951355, N0 := 1762125460383769364086480555130056645, pe := [(5, 1), (7, 1), (6869, 1), (19235599, 1), (55940182703, 1), (6811545628379, 1)], hprime := hprime_5884, heq := rfl },
  { C := 125067215, D := 65691648, P := 12969990799, Q := 12346488000, lo := 977384, hi := 1954765, k := 1659657893215, N0 := 2631278023320835122778490392125786785, pe := [(5, 1), (7, 1), (17, 1), (199, 1), (1237, 1), (3083, 1), (55249, 1), (1039784201, 1), (101434533443, 1)], hprime := hprime_5885, heq := rfl },
  { C := 125067215, D := 65691648, P := 192254368991, Q := 183012177600, lo := 977432, hi := 1954860, k := 24599938639535, N0 := 578149079304720110944005596805118384465, pe := [(5, 1), (7, 1), (23, 1), (21684217, 1), (3734017867, 1), (8870004120530407567, 1)], hprime := hprime_5886, heq := rfl },
  { C := 125067215, D := 65691648, P := 130353993331, Q := 124087521600, lo := 977972, hi := 1955942, k := 16670242450435, N0 := 265788436507921618939183908486269293565, pe := [(5, 1), (7, 1), (37, 1), (59, 1), (3478678574804287925386871389127273, 1)], hprime := hprime_5887, heq := rfl },
  { C := 125067215, D := 65691648, P := 15150542261, Q := 14422214400, lo := 978149, hi := 1956296, k := 1937167589285, N0 := 3590407616234160014782356537813786715, pe := [(5, 1), (23, 1), (3592088685485119, 1), (8691582677091968839, 1)], hprime := hprime_5888, heq := rfl },
  { C := 125067215, D := 65691648, P := 192233911139, Q := 182992703040, lo := 978334, hi := 1956665, k := 24574632211955, N0 := 578026043230145116501637508976166226445, pe := [(5, 1), (7, 1), (23, 1), (1627737427, 1), (441130591634997179997439987, 1)], hprime := hprime_5889, heq := rfl },
  { C := 125067215, D := 65691648, P := 192230501497, Q := 182989457280, lo := 978485, hi := 1956966, k := 24570414474025, N0 := 578005538490652797057374879538454748375, pe := [(5, 3), (7, 1), (23, 1), (118803717821, 1), (336002039551, 1), (719489011777, 1)], hprime := hprime_5890, heq := rfl },
  { C := 125067215, D := 65691648, P := 13318179773, Q := 12677938560, lo := 978988, hi := 1957974, k := 1701419851565, N0 := 2774451564511856720034822864869351635, pe := [(5, 1), (7, 1), (23, 1), (113, 1), (5399, 1), (11621, 1), (6121667837, 1), (79410189782593, 1)], hprime := hprime_5891, heq := rfl },
  { C := 125067215, D := 65691648, P := 174166218181, Q := 165793420800, lo := 9790591, hi := 19581178, k := 2224838920885, N0 := 474476651354983800415333639336994551115, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (4723, 1), (13777331, 1), (69145613124622715386781, 1)], hprime := hprime_5892, heq := rfl },
  { C := 125067215, D := 65691648, P := 7928388031, Q := 7547248800, lo := 979245, hi := 1958487, k := 1012599541135, N0 := 983234697677453698752482908304650865, pe := [(5, 1), (7, 1), (13, 1), (223, 1), (58067, 1), (4360032647, 1), (38275582272761989, 1)], hprime := hprime_5893, heq := rfl },
  { C := 125067215, D := 65691648, P := 43923440179, Q := 41811920640, lo := 979325, hi := 1958646, k := 5609366997955, N0 := 30177280308341966318376596643659920445, pe := [(5, 1), (7, 1), (809, 1), (201718688070239, 1), (5283447496174354777, 1)], hprime := hprime_5894, heq := rfl },
  { C := 125067215, D := 65691648, P := 192203224361, Q := 182963491200, lo := 979691, hi := 1959379, k := 24536672570585, N0 := 577841513667778946263489234669934277415, pe := [(5, 1), (7, 1), (23, 1), (67213, 1), (1097699, 1), (1502779259, 1), (6474125560295191, 1)], hprime := hprime_5895, heq := rfl },
  { C := 125067215, D := 65691648, P := 6771609083, Q := 6446079360, lo := 980768, hi := 1961533, k := 863514856715, N0 := 717250993798595937321231105065546485, pe := [(5, 1), (7, 1), (23, 1), (1459, 1), (59915983, 1), (10192419674897818864741, 1)], hprime := hprime_5896, heq := rfl },
  { C := 125067215, D := 65691648, P := 130323179617, Q := 124058188800, lo := 980951, hi := 1961899, k := 16615691328145, N0 := 265662793795562946466714068921134015855, pe := [(5, 1), (7, 1), (13, 1), (1527899, 1), (39378550827047, 1), (9704316729888877, 1)], hprime := hprime_5897, heq := rfl },
  { C := 125067215, D := 65691648, P := 130312908379, Q := 124048411200, lo := 981948, hi := 1963894, k := 16597507620715, N0 := 265620919492275428833909372278809051285, pe := [(5, 1), (7, 1), (29, 1), (367, 1), (713066722573590767463280686913757, 1)], hprime := hprime_5898, heq := rfl },
  { C := 125067215, D := 65691648, P := 13032335639, Q := 12405835680, lo := 983089, hi := 1966175, k := 1657957825895, N0 := 2656635139078578506319779155238666905, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (127, 1), (1753, 1), (54749543, 1), (838238057226335719, 1)], hprime := hprime_5899, heq := rfl },
  { C := 125067215, D := 65691648, P := 192117983311, Q := 182882347200, lo := 983483, hi := 1966963, k := 24431229122335, N0 := 577329086120997904576731278794229565665, pe := [(5, 1), (7, 1), (23, 1), (859, 1), (7549, 1), (72822149, 1), (7021301323, 1), (216303659029, 1)], hprime := hprime_5900, heq := rfl },
  { C := 125067215, D := 65691648, P := 192111164027, Q := 182875855680, lo := 983788, hi := 1967572, k := 24422793646475, N0 := 577288101737053949811952185299051703925, pe := [(5, 2), (7, 1), (23, 1), (200362425310206059, 1), (715830900511128343, 1)], hprime := hprime_5901, heq := rfl },
  { C := 125067215, D := 65691648, P := 10611069493, Q := 10100966400, lo := 983943, hi := 1967882, k := 1348756282405, N0 := 1761187997561996329933726434434245595, pe := [(5, 1), (7, 1), (50319657073199895140963612412407017, 1)], hprime := hprime_5902, heq := rfl },
  { C := 125067215, D := 65691648, P := 84498278707, Q := 80436142080, lo := 9841502, hi := 19683000, k := 1073816404675, N0 := 111681882700129944278507739733639953725, pe := [(5, 2), (7, 1), (137, 1), (4658264137648798510052460468556411, 1)], hprime := hprime_5903, heq := rfl },
  { C := 125067215, D := 65691648, P := 88466805811, Q := 84213964800, lo := 984201, hi := 1968399, k := 11241924394435, N0 := 122418792991129138863358759058397397565, pe := [(5, 1), (7, 1), (1307, 1), (3931, 1), (3848623, 1), (8012890031, 1), (22075312691479, 1)], hprime := hprime_5904, heq := rfl },
  { C := 125067215, D := 65691648, P := 23986748609, Q := 22833619200, lo := 9846507, hi := 19693011, k := 304672129265, N0 := 8999735988549084547667642562843262735, pe := [(5, 1), (7, 1), (43, 1), (2039, 1), (2932756754434404379603591286473, 1)], hprime := hprime_5905, heq := rfl },
  { C := 125067215, D := 65691648, P := 67368036317, Q := 64129470720, lo := 985243, hi := 1970483, k := 8551743045965, N0 := 70989673031575729329089036534963027635, pe := [(5, 1), (7, 2), (43, 1), (1373, 1), (5669, 1), (810389, 1), (76533469, 1), (13958498539333, 1)], hprime := hprime_5906, heq := rfl },
  { C := 125067215, D := 65691648, P := 130278670919, Q := 124015819200, lo := 985289, hi := 1970574, k := 16536895262615, N0 := 265481362317654958434071933961437409385, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (4992583, 1), (114482419, 1), (32930388624717392381, 1)], hprime := hprime_5907, heq := rfl },
  { C := 125067215, D := 65691648, P := 192070248323, Q := 182836906560, lo := 985621, hi := 1971239, k := 24372180791315, N0 := 577042225983874532330446869138717691885, pe := [(5, 1), (7, 1), (23, 1), (7823, 1), (1037835457, 1), (88289667219282875831687, 1)], hprime := hprime_5908, heq := rfl },
  { C := 125067215, D := 65691648, P := 130271823427, Q := 124009300800, lo := 985960, hi := 1971916, k := 16524772790995, N0 := 265453455283285557592783501773109833005, pe := [(5, 1), (7, 1), (179, 1), (26258310738157, 1), (1613617235212914774281, 1)], hprime := hprime_5909, heq := rfl },
  { C := 125067215, D := 65691648, P := 192060019397, Q := 182827169280, lo := 986080, hi := 1972157, k := 24359527577525, N0 := 576980765228745118435205159244366284875, pe := [(5, 3), (7, 1), (23, 1), (15923, 1), (999931, 1), (1800655030123590529597703, 1)], hprime := hprime_5910, heq := rfl },
  { C := 125067215, D := 65691648, P := 192036151903, Q := 182804448960, lo := 987154, hi := 1974305, k := 24330003412015, N0 := 576837369529478282307628354828685151185, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (119953, 1), (351396532713638430750270841117, 1)], hprime := hprime_5911, heq := rfl },
  { C := 125067215, D := 65691648, P := 24278137249, Q := 23111020800, lo := 987285, hi := 1974567, k := 3075508365265, N0 := 9219728293202236019546410941118322735, pe := [(5, 1), (7, 1), (43, 1), (73, 1), (569, 1), (6451, 1), (3882947, 1), (5887867003041803623, 1)], hprime := hprime_5912, heq := rfl },
  { C := 125067215, D := 65691648, P := 130258128443, Q := 123996264000, lo := 987305, hi := 1974606, k := 16500527847755, N0 := 265397645615101449148885692871601432245, pe := [(5, 1), (7, 1), (173, 1), (263, 1), (166658385342912685144656675576293, 1)], hprime := hprime_5913, heq := rfl },
  { C := 125067215, D := 65691648, P := 10609375291, Q := 10099353600, lo := 988074, hi := 1976145, k := 1342902281035, N0 := 1760625639597577912626022588936182965, pe := [(5, 1), (7, 1), (599, 1), (25724282628409, 1), (3264591780995697689, 1)], hprime := hprime_5914, heq := rfl },
  { C := 125067215, D := 65691648, P := 15146715239, Q := 14418571200, lo := 988434, hi := 1976865, k := 1916526885815, N0 := 3588593935582243712551903011675866185, pe := [(5, 1), (23, 1), (16007, 1), (10221527011, 1), (11881416439, 1), (16052125073, 1)], hprime := hprime_5915, heq := rfl },
  { C := 125067215, D := 65691648, P := 88446136399, Q := 84194288640, lo := 988628, hi := 1977254, k := 11188965498655, N0 := 122361595187269243155719227189253611745, pe := [(5, 1), (7, 1), (331, 1), (2936065471, 1), (3597355485857945741352607, 1)], hprime := hprime_5916, heq := rfl },
  { C := 125067215, D := 65691648, P := 191998645841, Q := 182768745600, lo := 988847, hi := 1977691, k := 24283608294785, N0 := 576612069436558335054885700702407449215, pe := [(5, 1), (7, 1), (23, 1), (716288285014358180192404597145847763, 1)], hprime := hprime_5917, heq := rfl },
  { C := 125067215, D := 65691648, P := 130241009713, Q := 123979968000, lo := 988991, hi := 1977979, k := 16470221668705, N0 := 265327891780911363416536660760616091295, pe := [(5, 1), (7, 1), (4517, 1), (3864097, 1), (434326923233585422321000913, 1)], hprime := hprime_5918, heq := rfl },
  { C := 125067215, D := 65691648, P := 67357638143, Q := 64119572160, lo := 989113, hi := 1978223, k := 8516967857615, N0 := 70967760102572988776836824103818625585, pe := [(5, 1), (7, 1), (29, 1), (69918975470515259878656969560412439, 1)], hprime := hprime_5919, heq := rfl },
  { C := 125067215, D := 65691648, P := 50120004371, Q := 47710555200, lo := 9891745, hi := 19783486, k := 633697142435, N0 := 39292458436585222325260444466449545565, pe := [(5, 1), (7, 1), (3709, 1), (801089677, 1), (28281912403, 1), (13359629576621, 1)], hprime := hprime_5920, heq := rfl },
  { C := 125067215, D := 65691648, P := 130237585967, Q := 123976708800, lo := 989329, hi := 1978656, k := 16464160432895, N0 := 265313942114212019579736618207205711105, pe := [(5, 1), (7, 1), (26141813, 1), (289972173931484530799906776831, 1)], hprime := hprime_5921, heq := rfl },
  { C := 125067215, D := 65691648, P := 88442691497, Q := 84191009280, lo := 989370, hi := 1978738, k := 11180139016025, N0 := 122352063519373550811822000193078366375, pe := [(5, 3), (7, 1), (47, 1), (7264841, 1), (409523920014880984080200579, 1)], hprime := hprime_5922, heq := rfl },
  { C := 125067215, D := 65691648, P := 10608810557, Q := 10098816000, lo := 989459, hi := 1978916, k := 1340950947245, N0 := 1760438206897546007387446078256732755, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (9049, 1), (1040183, 1), (24179656536186140377499, 1)], hprime := hprime_5923, heq := rfl },
  { C := 125067215, D := 65691648, P := 6691979533, Q := 6370277760, lo := 989868, hi := 1979734, k := 845514986365, N0 := 700481395265800670504626462239304835, pe := [(5, 1), (7, 2), (499, 1), (1871, 1), (6863669, 1), (16378693, 1), (27240847397131, 1)], hprime := hprime_5924, heq := rfl },
  { C := 125067215, D := 65691648, P := 174145760329, Q := 165773946240, lo := 9902072, hi := 19804140, k := 2199532493305, N0 := 474365191731785264796740103003714201095, pe := [(5, 1), (7, 1), (23, 1), (971, 1), (79159, 1), (4838546191, 1), (1584464498077509721, 1)], hprime := hprime_5925, heq := rfl },
  { C := 125067215, D := 65691648, P := 191967959063, Q := 182739533760, lo := 990237, hi := 1980471, k := 24245648653415, N0 := 576427765729558321930452914818381349785, pe := [(5, 1), (7, 1), (23, 1), (320153, 1), (133343154761, 1), (16773384790030059589, 1)], hprime := hprime_5926, heq := rfl },
  { C := 125067215, D := 65691648, P := 191964549421, Q := 182736288000, lo := 990392, hi := 1980780, k := 24241430915485, N0 := 576407289358372862799990298419207804515, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (313, 1), (13223400244216249017978579656827, 1)], hprime := hprime_5927, heq := rfl },
  { C := 125067215, D := 65691648, P := 6770634961, Q := 6445152000, lo := 990825, hi := 1981647, k := 854627088385, N0 := 717044642594650058415214640458991615, pe := [(5, 1), (7, 1), (23, 1), (766937, 1), (1161423541246518865337193739, 1)], hprime := hprime_5928, heq := rfl },
  { C := 125067215, D := 65691648, P := 88435801693, Q := 84184450560, lo := 990858, hi := 1981713, k := 11162486050765, N0 := 122333001297365843501778427613883920435, pe := [(5, 1), (7, 1), (43, 1), (3952937, 1), (2574774439, 1), (7986344664443723309, 1)], hprime := hprime_5929, heq := rfl },
  { C := 125067215, D := 65691648, P := 9440429539, Q := 8986602240, lo := 991106, hi := 1982208, k := 1191285719155, N0 := 1394026104996380974770030648283791245, pe := [(5, 1), (7, 1), (73191504382720127, 1), (544179514023136241, 1)], hprime := hprime_5930, heq := rfl },
  { C := 125067215, D := 65691648, P := 191944091569, Q := 182716813440, lo := 991321, hi := 1982639, k := 24216124487905, N0 := 576284438768881185794006911226849822495, pe := [(5, 1), (7, 1), (23, 2), (27743447, 1), (1121896406581479436956955139, 1)], hprime := hprime_5931, heq := rfl },
  { C := 125067215, D := 65691648, P := 88432356791, Q := 84181171200, lo := 991603, hi := 1983204, k := 11153659568135, N0 := 122323470743253828535632082030864719865, pe := [(5, 1), (7, 1), (17, 1), (205585665114712316866608541228344067, 1)], hprime := hprime_5932, heq := rfl },
  { C := 125067215, D := 65691648, P := 191933862643, Q := 182707076160, lo := 991786, hi := 1983569, k := 24203471274115, N0 := 576223018384034611576095989118110089085, pe := [(5, 1), (7, 1), (23, 1), (1319, 1), (42473, 1), (17966231, 1), (568718351, 1), (1250497328351, 1)], hprime := hprime_5933, heq := rfl },
  { C := 125067215, D := 65691648, P := 121804899569, Q := 115949299200, lo := 9922125, hi := 19844247, k := 1535336632865, N0 := 232068672497898027836631698566324039135, pe := [(5, 1), (7, 1), (181063, 1), (2197357, 1), (210849487733, 1), (79039755835987, 1)], hprime := hprime_5934, heq := rfl },
  { C := 125067215, D := 65691648, P := 10607681089, Q := 10097740800, lo := 992242, hi := 1984481, k := 1337048279665, N0 := 1760063371429643547706280213627688335, pe := [(5, 1), (7, 2), (2833, 1), (7297, 1), (1624201, 1), (1096761961, 1), (195082874803, 1)], hprime := hprime_5935, heq := rfl },
  { C := 125067215, D := 65691648, P := 191923633717, Q := 182697338880, lo := 992252, hi := 1984501, k := 24190818060325, N0 := 576161601272454213548238914667663194075, pe := [(5, 2), (7, 1), (23, 1), (89, 1), (1607713, 1), (1000414312072682569921425419, 1)], hprime := hprime_5936, heq := rfl },
  { C := 125067215, D := 65691648, P := 51458308249, Q := 48984566400, lo := 992338, hi := 1984673, k := 6485448897865, N0 := 41418885065080116690861162548684606135, pe := [(5, 1), (7, 1), (37, 1), (3401264270265857, 1), (9403472500080071129, 1)], hprime := hprime_5937, heq := rfl },
  { C := 125067215, D := 65691648, P := 191916814433, Q := 182690847360, lo := 992563, hi := 1985123, k := 24182382584465, N0 := 576120658349881823857475224844194618735, pe := [(5, 1), (7, 1), (23, 1), (7355861, 1), (97293550878609659226979020407, 1)], hprime := hprime_5938, heq := rfl },
  { C := 125067215, D := 65691648, P := 191913404791, Q := 182687601600, lo := 992718, hi := 1985434, k := 24178164846535, N0 := 576100187434139991710435687875509137465, pe := [(5, 1), (7, 1), (23, 1), (102523, 1), (188863, 1), (36960168823270225337273537, 1)], hprime := hprime_5939, heq := rfl },
  { C := 125067215, D := 65691648, P := 67347239969, Q := 64109673600, lo := 993015, hi := 1986027, k := 8482192669265, N0 := 70945850556108588477052832598459106735, pe := [(5, 1), (7, 1), (479, 1), (347746991303, 1), (12169144856716841672333, 1)], hprime := hprime_5940, heq := rfl },
  { C := 125067215, D := 65691648, P := 172543228589, Q := 164248439040, lo := 99355120, hi := 198710236, k := 217195666205, N0 := 465674870976174265720624096523076052195, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (1373, 1), (455219, 1), (11715718108726948265534863, 1)], hprime := hprime_5941, heq := rfl },
  { C := 125067215, D := 65691648, P := 191892946939, Q := 182668127040, lo := 993653, hi := 1987302, k := 24152858418955, N0 := 575977369577310076604990777266079539445, pe := [(5, 1), (7, 1), (23, 1), (914191909, 1), (13003364683, 1), (60188902429834967, 1)], hprime := hprime_5942, heq := rfl },
  { C := 125067215, D := 65691648, P := 18307780061, Q := 17427674880, lo := 994535, hi := 1989067, k := 2302289004365, N0 := 5242745397711592003090125859917510835, pe := [(5, 1), (7, 2), (37, 1), (233, 1), (2482190094766974806696569534723, 1)], hprime := hprime_5943, heq := rfl },
  { C := 125067215, D := 65691648, P := 191865669803, Q := 182642160960, lo := 994901, hi := 1989800, k := 24119116515515, N0 := 575813632801859730535843726327328847685, pe := [(5, 1), (7, 1), (23, 2), (67, 1), (1035624330163, 1), (448209625481945579999, 1)], hprime := hprime_5944, heq := rfl },
  { C := 125067215, D := 65691648, P := 43905863069, Q := 41795187840, lo := 994935, hi := 1989867, k := 5519147137805, N0 := 30153132206545722104570187614447076595, pe := [(5, 1), (7, 1), (23, 1), (3499823, 1), (476549149, 1), (22458604761701899277, 1)], hprime := hprime_5945, heq := rfl },
  { C := 125067215, D := 65691648, P := 15144163891, Q := 14416142400, lo := 995414, hi := 1990826, k := 1902766416835, N0 := 3587385069704662384150294451459759165, pe := [(5, 1), (23, 1), (29, 1), (3055041623169391, 1), (352099190371888789, 1)], hprime := hprime_5946, heq := rfl },
  { C := 125067215, D := 65691648, P := 88411687379, Q := 84161495040, lo := 996101, hi := 1992199, k := 11100700672355, N0 := 122266295215067480383010178424841830045, pe := [(5, 1), (7, 1), (3493322720430499439514576526424052287, 1)], hprime := hprime_5947, heq := rfl },
  { C := 125067215, D := 65691648, P := 130169111047, Q := 123911524800, lo := 996144, hi := 1992284, k := 16342935716695, N0 := 265035025789932274520619237954066267305, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (17328213520100181400498152203600279, 1)], hprime := hprime_5948, heq := rfl },
  { C := 125067215, D := 65691648, P := 10605986887, Q := 10096128000, lo := 996446, hi := 1992889, k := 1331194278295, N0 := 1759501193058193235174499308508761705, pe := [(5, 1), (7, 1), (50271462658805521004985694528821763, 1)], hprime := hprime_5949, heq := rfl },
  { C := 125067215, D := 65691648, P := 28691853587, Q := 27312532800, lo := 9966195, hi := 19932387, k := 360058258595, N0 := 12876689208466450818831849968104045405, pe := [(5, 1), (7, 1), (101, 1), (2113, 1), (1723912816727117416040641515091, 1)], hprime := hprime_5950, heq := rfl },
  { C := 125067215, D := 65691648, P := 6725737457, Q := 6402412800, lo := 997299, hi := 1994596, k := 843448416545, N0 := 707566420948971690779888532455327455, pe := [(5, 1), (7, 1), (29111247547, 1), (417946361159, 1), (1661566793881, 1)], hprime := hprime_5951, heq := rfl },
  { C := 125067215, D := 65691648, P := 130155416063, Q := 123898488000, lo := 997519, hi := 1995034, k := 16318690773455, N0 := 264979260127295098463511983804025386545, pe := [(5, 1), (7, 1), (953247697, 1), (1769422134223, 1), (4488555695007077, 1)], hprime := hprime_5952, heq := rfl },
  { C := 125067215, D := 65691648, P := 7924946741, Q := 7543972800, lo := 997659, hi := 1995315, k := 993478152485, N0 := 982381325011123433734327169366519515, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (1870777391692943, 1), (60742545480840049, 1)], hprime := hprime_5953, heq := rfl },
  { C := 125067215, D := 65691648, P := 191804296247, Q := 182583737280, lo := 997724, hi := 1995444, k := 24043197232775, N0 := 575445310162017032821662900830753589625, pe := [(5, 3), (7, 1), (17, 1), (23, 1), (59, 1), (661, 1), (50605031, 1), (3523077991, 1), (241907771579, 1)], hprime := hprime_5954, heq := rfl },
  { C := 125067215, D := 65691648, P := 12684561959, Q := 12074768160, lo := 998013102, hi := 1996026202, k := 1589581175, N0 := 2516737422520313716983524880308300425, pe := [(5, 2), (7, 1), (13, 1), (17, 1), (23, 1), (367, 1), (191507, 1), (6903109, 1), (5831553983324117, 1)], hprime := hprime_5955, heq := rfl },
  { C := 125067215, D := 65691648, P := 31951876829, Q := 30415862400, lo := 998094, hi := 1996186, k := 4003768409165, N0 := 15969088951294143780292021696026534835, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (181, 1), (317, 1), (2579, 1), (4622714610606072632018321, 1)], hprime := hprime_5956, heq := rfl },
  { C := 125067215, D := 65691648, P := 43902347647, Q := 41791841280, lo := 998118, hi := 1996234, k := 5501103165775, N0 := 30148303746060876587726273979234856625, pe := [(5, 3), (7, 1), (76907, 1), (448011290015374808352593191097, 1)], hprime := hprime_5957, heq := rfl },
  { C := 125067215, D := 65691648, P := 18595067963, Q := 17701152000, lo := 998175, hi := 1996347, k := 2329888858955, N0 := 5408575956952603549480913580111781045, pe := [(5, 1), (7, 1), (313, 1), (493708439703569470514003978102399, 1)], hprime := hprime_5958, heq := rfl },
  { C := 125067215, D := 65691648, P := 191794067321, Q := 182574000000, lo := 998196, hi := 1996388, k := 24030544018985, N0 := 575383934511808199867821230052015981015, pe := [(5, 1), (7, 1), (23, 1), (714762651567463602320274819940392523, 1)], hprime := hprime_5959, heq := rfl },
  { C := 125067215, D := 65691648, P := 12645182731, Q := 12037294080, lo := 998536, hi := 1997068, k := 1583819423515, N0 := 2501137756143761275238903171516563685, pe := [(5, 1), (7, 1), (71461078746964607863968662043330391, 1)], hprime := hprime_5960, heq := rfl },
  { C := 125067215, D := 65691648, P := 15142888217, Q := 14414928000, lo := 998943, hi := 1997882, k := 1895886182345, N0 := 3586780713132980581875098308514457655, pe := [(5, 1), (23, 1), (73, 1), (27329, 1), (2031467, 1), (7695744007511038105423, 1)], hprime := hprime_5961, heq := rfl },
  { C := 125067215, D := 65691648, P := 67329909679, Q := 64093176000, lo := 999590, hi := 1999176, k := 8424234022015, N0 := 70909342162086455205120004369048537985, pe := [(5, 1), (7, 1), (37, 1), (103, 1), (531614065765164412828429016523961, 1)], hprime := hprime_5962, heq := rfl },
  { C := 125067215, D := 65691648, P := 174128712119, Q := 165757717440, lo := 9996951, hi := 19993899, k := 2178443803655, N0 := 474272318714099801250854468348542026745, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (577, 1), (5902146441062418514866511283129, 1)], hprime := hprime_5963, heq := rfl },
  { C := 125067215, D := 65691648, P := 191759970901, Q := 182541542400, lo := 999773, hi := 1999543, k := 23988366639685, N0 := 575179372651367806949849004988338896315, pe := [(5, 1), (7, 1), (19, 2), (23, 1), (37, 1), (53, 1), (11720627, 1), (86113607211966470755349, 1)], hprime := hprime_5964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2177848460617, Q := 2017122132480, lo := 1000002, hi := 2000001, k := 7361547248965, N0 := 54192509068977590434880902863447874235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (33541091392907486474870661948467, 1)], hprime := hprime_5965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2177788472779, Q := 2017066571520, lo := 1000129, hi := 2000254, k := 7360413602815, N0 := 54189523687576333917783098214619638785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (91331, 1), (7420499, 1), (312399491, 1), (365989333349, 1)], hprime := hprime_5966, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820860836679, Q := 1686478859520, lo := 10004349, hi := 20008695, k := 615219010315, N0 := 37882363210664885309711941717727831285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (131, 1), (181614479749211, 1), (1610438609869039, 1)], hprime := hprime_5967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2177488533589, Q := 2016788766720, lo := 1000762, hi := 2001520, k := 7354745372065, N0 := 54174598014054313335992167261869949535, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (157, 1), (601652138699, 1), (44620671828929711, 1)], hprime := hprime_5968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2177368557913, Q := 2016677644800, lo := 1001015, hi := 2002027, k := 7352478079765, N0 := 54168628320271494038334904616752768235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (234547, 1), (3064121, 1), (3125537963984368766347, 1)], hprime := hprime_5969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2177268578183, Q := 2016585043200, lo := 1001226, hi := 2002450, k := 7350588669515, N0 := 54163653826717790587336797138512642485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (19541, 1), (412834931, 1), (16377535310283697577, 1)], hprime := hprime_5970, heq := rfl },
  { C := 3380195, D := 1824768, P := 2177028626831, Q := 2016362799360, lo := 1001734, hi := 2003465, k := 7346054084915, N0 := 54151715974154789152179897810898798285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5333, 1), (662618518697, 1), (635462320038678859, 1)], hprime := hprime_5971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176948643047, Q := 2016288718080, lo := 1001903, hi := 2003804, k := 7344542556715, N0 := 54147736982348576704300479170764758485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (863, 1), (43864567, 1), (146728999, 1), (13939732807229, 1)], hprime := hprime_5972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176888655209, Q := 2016233157120, lo := 1002030, hi := 2004058, k := 7343408910565, N0 := 54144752834431582190900766813328011035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (128413, 1), (29485291370550534484626301, 1)], hprime := hprime_5973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176828667371, Q := 2016177596160, lo := 1002158, hi := 2004312, k := 7342275264415, N0 := 54141768768746871811080927275317362785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (16111, 1), (691907, 1), (41638863191589708091, 1)], hprime := hprime_5974, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176728687641, Q := 2016084994560, lo := 1002369, hi := 2004736, k := 7340385854165, N0 := 54136795508677430363780912088468725035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (477823, 1), (4698272781554557934037431383, 1)], hprime := hprime_5975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176528728181, Q := 2015899791360, lo := 1002794, hi := 2005584, k := 7336607033665, N0 := 54126849673807581915679821876655609535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1249, 1), (57969739966387462611724364411, 1)], hprime := hprime_5976, heq := rfl },
  { C := 3380195, D := 1824768, P := 133751378611, Q := 123880458240, lo := 1002855, hi := 2005707, k := 450819367495, N0 := 204399805065735021498132393220005305, pe := [(5, 1), (7, 2), (23, 1), (11423, 1), (19889, 1), (159659010123646271475869, 1)], hprime := hprime_5977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176468740343, Q := 2015844230400, lo := 1002921, hi := 2005839, k := 7335473387515, N0 := 54123866101516576337339219255201556485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2244406639084245338475605194078439, 1)], hprime := hprime_5978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176428748451, Q := 2015807189760, lo := 1003006, hi := 2006009, k := 7334717623415, N0 := 54121877099007174914878746851691131785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (72397553522445773832213582566989, 1)], hprime := hprime_5979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176368760613, Q := 2015751628800, lo := 1003133, hi := 2006263, k := 7333583977265, N0 := 54118893663769976225837932262613910735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (9569701, 1), (316108646417, 1), (25581670565173, 1)], hprime := hprime_5980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176228788991, Q := 2015621986560, lo := 1003431, hi := 2006858, k := 7330938802915, N0 := 54111932634675395359775536963646336285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (9491, 1), (160687314721, 1), (34217143944929983, 1)], hprime := hprime_5981, heq := rfl },
  { C := 3380195, D := 1824768, P := 2176168801153, Q := 2015566425600, lo := 1003558, hi := 2007113, k := 7329805156765, N0 := 54108949473545810449334298439322779235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2243788076862774640237789692694289, 1)], hprime := hprime_5982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175988837639, Q := 2015399742720, lo := 1003941, hi := 2007879, k := 7326404218315, N0 := 54100000483550760519489819782908703285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (2836178230657343828389190742049, 1)], hprime := hprime_5983, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820740861003, Q := 1686367737600, lo := 10040693, hi := 20081383, k := 612951718015, N0 := 37877371258740414276742502048930137985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (867259, 1), (1191853081, 1), (217081585835003663, 1)], hprime := hprime_5984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175748886287, Q := 2015177498880, lo := 1004452, hi := 2008901, k := 7321869633715, N0 := 54088069648142671816482067712988657485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (178961320751053161818197653283, 1)], hprime := hprime_5985, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820700869111, Q := 1686330696960, lo := 10052868, hi := 20105732, k := 612195953915, N0 := 37875707347860954273379242443265217285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2087, 1), (752577165493862796138635784257, 1)], hprime := hprime_5986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175348967367, Q := 2014807092480, lo := 1005305, hi := 2010607, k := 7314311992715, N0 := 54068187846277070949864625620494330485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (659, 1), (2053, 1), (1657220068111022993088719657, 1)], hprime := hprime_5987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175328971421, Q := 2014788572160, lo := 1005348, hi := 2010692, k := 7313934110665, N0 := 54067193852121455729043605138533396535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (6277, 1), (363363179495650442416229599, 1)], hprime := hprime_5988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175288979529, Q := 2014751531520, lo := 1005433, hi := 2010863, k := 7313178346565, N0 := 54065205891220986665261521781086895035, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (257053, 1), (5741827544150941365100387, 1)], hprime := hprime_5989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175169003853, Q := 2014640409600, lo := 1005689, hi := 2011376, k := 7310911054265, N0 := 54059242227805670496794932560550321735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (1483, 1), (85784926841706886667573723, 1)], hprime := hprime_5990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2175149007907, Q := 2014621889280, lo := 1005732, hi := 2011461, k := 7310533172215, N0 := 54058248315882339409553784898015486985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (15749, 1), (1632359, 1), (129171277, 1), (7418202700847, 1)], hprime := hprime_5991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2174749088987, Q := 2014251482880, lo := 1006588, hi := 2013173, k := 7302975531215, N0 := 54038371996169014114927864100594439985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (16901, 1), (111829, 1), (10492275941435364301507, 1)], hprime := hprime_5992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2174729093041, Q := 2014232962560, lo := 1006631, hi := 2013259, k := 7302597649165, N0 := 54037378276121012672706419683387170035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1019, 1), (314148347803399824836395675573, 1)], hprime := hprime_5993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2174549129527, Q := 2014066279680, lo := 1007016, hi := 2014030, k := 7299196710715, N0 := 54028435206850420360612784025652236485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (111409, 1), (22319787537407019597401771, 1)], hprime := hprime_5994, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820640881273, Q := 1686275136000, lo := 10071186, hi := 20142369, k := 611062307765, N0 := 37873211550068667712984247050956252235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (359, 1), (26612423, 1), (2694859738324578402157, 1)], hprime := hprime_5995, heq := rfl },
  { C := 3380195, D := 1824768, P := 19673315237, Q := 18221414400, lo := 1007172, hi := 2014341, k := 66026187185, N0 := 4422206749917757662889475343668815, pe := [(5, 1), (7, 1), (2496829, 1), (50603691435562669551653321, 1)], hprime := hprime_5996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2174449149797, Q := 2013973678080, lo := 1007231, hi := 2014459, k := 7297307300465, N0 := 54023467154825640706704714069123214735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (13914554652029841663639345648149, 1)], hprime := hprime_5997, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820620885327, Q := 1686256615680, lo := 10077307, hi := 20154611, k := 610684425715, N0 := 37872379635745079778092553657836841485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (244379, 1), (11216189, 1), (179196487, 1), (103141855577, 1)], hprime := hprime_5998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2174189202499, Q := 2013732913920, lo := 1007789, hi := 2015575, k := 7292394833815, N0 := 54010551288580907343082078834687047785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2239707704274555560567367979875059, 1)], hprime := hprime_5999, heq := rfl }]
