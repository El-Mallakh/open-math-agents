-- fac_part_31.lean (t387): gap-table entries 12400..12799 (400 entries).
-- hprime_12400.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_12400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (86969543748283338004829071076869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP86969543748283338004829071076869

private theorem hprime_12401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (281589150753689, 1), (1367569467208674383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP281589150753689
  · exact FacP21.primeP1367569467208674383

private theorem hprime_12402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (11768827747083603035701473439571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP29.primeP11768827747083603035701473439571

private theorem hprime_12403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (89, 1), (581197, 1), (24349149887, 1), (4561843809961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP5.primeP581197
  · exact FacP13.primeP24349149887
  · exact FacP16.primeP4561843809961

private theorem hprime_12404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (253447, 1), (17988018127, 1), (657465520375519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP253447
  · exact FacP13.primeP17988018127
  · exact FacP18.primeP657465520375519

private theorem hprime_12405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2111, 1), (1810979, 1), (22735441306109878256401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2111
  · exact FacP6.primeP1810979
  · exact FacP24.primeP22735441306109878256401

private theorem hprime_12406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (15919, 1), (26728638667, 1), (3186422829940289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1987
  · exact FacP1.primeP15919
  · exact FacP13.primeP26728638667
  · exact FacP19.primeP3186422829940289

private theorem hprime_12407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3607316910074099, 1), (746696370709798711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3607316910074099
  · exact FacP21.primeP746696370709798711

private theorem hprime_12408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (193, 1), (4548433002181, 1), (180486921284461469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP16.primeP4548433002181
  · exact FacP20.primeP180486921284461469

private theorem hprime_12409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (569, 1), (1217, 1), (134119236671391121589794967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP0.primeP1217
  · exact FacP26.primeP134119236671391121589794967

private theorem hprime_12410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (645857, 1), (1043921, 1), (307266645375589929719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP645857
  · exact FacP6.primeP1043921
  · exact FacP23.primeP307266645375589929719

private theorem hprime_12411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821968056694739, 1), (1939123413534593501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP821968056694739
  · exact FacP21.primeP1939123413534593501

private theorem hprime_12412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (241, 1), (863, 1), (131449, 1), (615289, 1), (8425606822483387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP863
  · exact FacP3.primeP131449
  · exact FacP5.primeP615289
  · exact FacP19.primeP8425606822483387

private theorem hprime_12413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (53, 1), (1097, 1), (104822141, 1), (282989037845165518387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP1097
  · exact FacP9.primeP104822141
  · exact FacP23.primeP282989037845165518387

private theorem hprime_12414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (8221, 1), (1334677313953, 1), (247628582549633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP8221
  · exact FacP15.primeP1334677313953
  · exact FacP18.primeP247628582549633

private theorem hprime_12415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3677, 1), (28843, 1), (41808005849, 1), (607188521599381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3677
  · exact FacP2.primeP28843
  · exact FacP13.primeP41808005849
  · exact FacP18.primeP607188521599381

private theorem hprime_12416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2692124914598976133145121401118709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2692124914598976133145121401118709

private theorem hprime_12417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (107, 1), (28942054463389, 1), (12972820358879749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP107
  · exact FacP17.primeP28942054463389
  · exact FacP19.primeP12972820358879749

private theorem hprime_12418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (14379191, 1), (8137155305459341688172713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP8.primeP14379191
  · exact FacP26.primeP8137155305459341688172713

private theorem hprime_12419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (149, 1), (1123, 1), (5189, 1), (112526021, 1), (331848277842241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP149
  · exact FacP0.primeP1123
  · exact FacP0.primeP5189
  · exact FacP10.primeP112526021
  · exact FacP18.primeP331848277842241

private theorem hprime_12420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (991, 1), (5881, 1), (101581, 1), (649326454031864175187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP5881
  · exact FacP3.primeP101581
  · exact FacP23.primeP649326454031864175187

private theorem hprime_12421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (37309, 1), (25909679, 1), (2783655746780353895599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP37309
  · exact FacP8.primeP25909679
  · exact FacP23.primeP2783655746780353895599

private theorem hprime_12422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (289049, 1), (112301614657, 1), (82880721432519623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP289049
  · exact FacP14.primeP112301614657
  · exact FacP20.primeP82880721432519623

private theorem hprime_12423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (331, 1), (3581, 1), (50527, 1), (325231, 1), (2061385771695331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP331
  · exact FacP0.primeP3581
  · exact FacP2.primeP50527
  · exact FacP4.primeP325231
  · exact FacP19.primeP2061385771695331

private theorem hprime_12424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (134471, 1), (211199, 1), (13530905520629023908763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP134471
  · exact FacP4.primeP211199
  · exact FacP24.primeP13530905520629023908763

private theorem hprime_12425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1593966339778789, 1), (1687474000214840681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1593966339778789
  · exact FacP21.primeP1687474000214840681

private theorem hprime_12426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (43, 1), (53, 1), (13549903, 1), (2984004075329986257193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP8.primeP13549903
  · exact FacP24.primeP2984004075329986257193

private theorem hprime_12427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27426913, 1), (3501944382631, 1), (27999474128713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP27426913
  · exact FacP16.primeP3501944382631
  · exact FacP17.primeP27999474128713

private theorem hprime_12428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2749, 1), (8803, 1), (39749, 1), (174799, 1), (15991086368945747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2749
  · exact FacP0.primeP8803
  · exact FacP2.primeP39749
  · exact FacP4.primeP174799
  · exact FacP20.primeP15991086368945747

private theorem hprime_12429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67194993848243, 1), (2105892360748784417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP67194993848243
  · exact FacP21.primeP2105892360748784417

private theorem hprime_12430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (36599, 1), (1012665226159975171894961927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP2.primeP36599
  · exact FacP27.primeP1012665226159975171894961927

private theorem hprime_12431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (20599, 1), (685519, 1), (3110073679, 1), (32200100041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1901
  · exact FacP1.primeP20599
  · exact FacP5.primeP685519
  · exact FacP12.primeP3110073679
  · exact FacP13.primeP32200100041

private theorem hprime_12432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (6079, 1), (63169728130703408871349957753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6079
  · exact FacP28.primeP63169728130703408871349957753

private theorem hprime_12433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (206760070273608406252402063054253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP206760070273608406252402063054253

private theorem hprime_12434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (20208612946192213884108382315823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP20208612946192213884108382315823

private theorem hprime_12435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911413, 1), (1867302669049, 1), (936405950662757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP911413
  · exact FacP16.primeP1867302669049
  · exact FacP18.primeP936405950662757

private theorem hprime_12436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3701, 1), (244481, 1), (1278905021, 1), (80085003007021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3701
  · exact FacP4.primeP244481
  · exact FacP11.primeP1278905021
  · exact FacP17.primeP80085003007021

private theorem hprime_12437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (7700242102996513443316882443991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP29.primeP7700242102996513443316882443991

private theorem hprime_12438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2571731, 1), (4777769, 1), (218704258908262464151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2571731
  · exact FacP7.primeP4777769
  · exact FacP23.primeP218704258908262464151

private theorem hprime_12439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (151, 1), (197, 1), (4129, 1), (210131, 1), (1303741, 1), (393341211631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP197
  · exact FacP0.primeP4129
  · exact FacP4.primeP210131
  · exact FacP6.primeP1303741
  · exact FacP15.primeP393341211631

private theorem hprime_12440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (283, 1), (24659, 1), (59771, 1), (32299773313, 1), (895916738401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP283
  · exact FacP1.primeP24659
  · exact FacP2.primeP59771
  · exact FacP13.primeP32299773313
  · exact FacP15.primeP895916738401

private theorem hprime_12441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1334057, 1), (118460952516665108836195231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP1334057
  · exact FacP26.primeP118460952516665108836195231

private theorem hprime_12442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (337, 1), (125659, 1), (263226015114058322599853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP337
  · exact FacP3.primeP125659
  · exact FacP25.primeP263226015114058322599853

private theorem hprime_12443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (89, 1), (797, 1), (456276753907091025991363301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP89
  · exact FacP0.primeP797
  · exact FacP27.primeP456276753907091025991363301

private theorem hprime_12444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (7727, 1), (11214369546488176662593275057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP7727
  · exact FacP27.primeP11214369546488176662593275057

private theorem hprime_12445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3329, 1), (62068098233793014430148643407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3329
  · exact FacP28.primeP62068098233793014430148643407

private theorem hprime_12446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49873145004211, 1), (53854544564201945899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP49873145004211
  · exact FacP22.primeP53854544564201945899

private theorem hprime_12447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (859, 1), (2053, 1), (80137663336062495760619453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP0.primeP2053
  · exact FacP26.primeP80137663336062495760619453

private theorem hprime_12448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (34403, 1), (115719269, 1), (39673414833100052461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP34403
  · exact FacP10.primeP115719269
  · exact FacP22.primeP39673414833100052461

private theorem hprime_12449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (3385811084359135308000825454423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP3385811084359135308000825454423

private theorem hprime_12450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1279, 1), (55711, 1), (37679273702738190176506561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1279
  · exact FacP2.primeP55711
  · exact FacP26.primeP37679273702738190176506561

private theorem hprime_12451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21299232866077, 1), (126039386653815694057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP21299232866077
  · exact FacP23.primeP126039386653815694057

private theorem hprime_12452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1394573, 1), (32185035338189, 1), (59809160041187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1394573
  · exact FacP17.primeP32185035338189
  · exact FacP17.primeP59809160041187

private theorem hprime_12453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1517012529704994200220834135131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1517012529704994200220834135131

private theorem hprime_12454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (109, 1), (167, 1), (128076151759, 1), (13868208784477799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP109
  · exact FacP0.primeP167
  · exact FacP14.primeP128076151759
  · exact FacP19.primeP13868208784477799

private theorem hprime_12455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20173, 1), (4225604081, 1), (31479550101504789703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20173
  · exact FacP12.primeP4225604081
  · exact FacP22.primeP31479550101504789703

private theorem hprime_12456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1933, 1), (2591, 1), (484129, 1), (30492281951, 1), (36290564747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP0.primeP2591
  · exact FacP5.primeP484129
  · exact FacP13.primeP30492281951
  · exact FacP13.primeP36290564747

private theorem hprime_12457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (800430317, 1), (3351845530482341219112017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP800430317
  · exact FacP25.primeP3351845530482341219112017

private theorem hprime_12458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (301831, 1), (568831759, 1), (919140134188970173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP301831
  · exact FacP11.primeP568831759
  · exact FacP21.primeP919140134188970173

private theorem hprime_12459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (367, 1), (5431, 1), (15122648502723242603564753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP367
  · exact FacP0.primeP5431
  · exact FacP26.primeP15122648502723242603564753

private theorem hprime_12460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (43970449141167464238244255147169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP43970449141167464238244255147169

private theorem hprime_12461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2682107231570251664728470478763209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2682107231570251664728470478763209

private theorem hprime_12462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (485314751, 1), (9390862289, 1), (2711940392153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP485314751
  · exact FacP13.primeP9390862289
  · exact FacP16.primeP2711940392153

private theorem hprime_12463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5807, 1), (24799, 1), (377789, 1), (13696357, 1), (211721491643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP5807
  · exact FacP1.primeP24799
  · exact FacP4.primeP377789
  · exact FacP8.primeP13696357
  · exact FacP14.primeP211721491643

private theorem hprime_12464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1709, 1), (66615330446149, 1), (1024190989972373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1709
  · exact FacP17.primeP66615330446149
  · exact FacP18.primeP1024190989972373

private theorem hprime_12465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (131, 1), (11071, 1), (22343, 1), (207481, 1), (850285390344707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP131
  · exact FacP1.primeP11071
  · exact FacP1.primeP22343
  · exact FacP4.primeP207481
  · exact FacP18.primeP850285390344707

private theorem hprime_12466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (151477, 1), (8456797, 1), (533620979, 1), (4267257031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP3.primeP151477
  · exact FacP7.primeP8456797
  · exact FacP11.primeP533620979
  · exact FacP12.primeP4267257031

private theorem hprime_12467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (129757, 1), (19980000701, 1), (147702880633130111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP129757
  · exact FacP13.primeP19980000701
  · exact FacP20.primeP147702880633130111

private theorem hprime_12468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (298369, 1), (219083678127176049408085871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP4.primeP298369
  · exact FacP26.primeP219083678127176049408085871

private theorem hprime_12469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (269, 1), (183761, 1), (4996756500517472752996667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP269
  · exact FacP4.primeP183761
  · exact FacP26.primeP4996756500517472752996667

private theorem hprime_12470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (4142984396407, 1), (15043327746116809309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP16.primeP4142984396407
  · exact FacP22.primeP15043327746116809309

private theorem hprime_12471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (683, 1), (6883, 1), (158187059, 1), (3843499703081681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP683
  · exact FacP0.primeP6883
  · exact FacP10.primeP158187059
  · exact FacP19.primeP3843499703081681

private theorem hprime_12472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (113, 1), (911, 1), (2169692599, 1), (244832368788155623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP911
  · exact FacP12.primeP2169692599
  · exact FacP20.primeP244832368788155623

private theorem hprime_12473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4423, 1), (33729187, 1), (17960971614968738616209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4423
  · exact FacP9.primeP33729187
  · exact FacP24.primeP17960971614968738616209

private theorem hprime_12474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1321, 1), (38269434181609811940211836403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1321
  · exact FacP28.primeP38269434181609811940211836403

private theorem hprime_12475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (52879, 1), (8508809, 1), (444648553, 1), (582135974921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP52879
  · exact FacP7.primeP8508809
  · exact FacP11.primeP444648553
  · exact FacP15.primeP582135974921

private theorem hprime_12476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (27867527, 1), (284145119, 1), (7865104635488921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP8.primeP27867527
  · exact FacP10.primeP284145119
  · exact FacP19.primeP7865104635488921

private theorem hprime_12477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (52101257209, 1), (51395708805231583493521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP52101257209
  · exact FacP24.primeP51395708805231583493521

private theorem hprime_12478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (981473, 1), (3950209349, 1), (36347274465960893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP5.primeP981473
  · exact FacP12.primeP3950209349
  · exact FacP20.primeP36347274465960893

private theorem hprime_12479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (43731893, 1), (3601323292189503762269539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP43731893
  · exact FacP25.primeP3601323292189503762269539

private theorem hprime_12480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (92312425934720662253803453764541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP92312425934720662253803453764541

private theorem hprime_12481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7283, 1), (3975976798921, 1), (92440049386181863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7283
  · exact FacP16.primeP3975976798921
  · exact FacP20.primeP92440049386181863

private theorem hprime_12482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (203746271, 1), (30766788201519414304277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP10.primeP203746271
  · exact FacP24.primeP30766788201519414304277

private theorem hprime_12483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2676114591326717027846237260710359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2676114591326717027846237260710359

private theorem hprime_12484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (428956793, 1), (6238342742094903970006273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP428956793
  · exact FacP26.primeP6238342742094903970006273

private theorem hprime_12485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (29, 1), (53, 1), (191, 1), (7516409, 1), (483228821638889066033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP7.primeP7516409
  · exact FacP23.primeP483228821638889066033

private theorem hprime_12486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (397, 1), (6102108596321, 1), (3183017431019651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP397
  · exact FacP16.primeP6102108596321
  · exact FacP19.primeP3183017431019651

private theorem hprime_12487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (23, 1), (53, 1), (587, 1), (1172639077629273450447501011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP27.primeP1172639077629273450447501011

private theorem hprime_12488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4741577, 1), (9249703617968523058865897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP4741577
  · exact FacP26.primeP9249703617968523058865897

private theorem hprime_12489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (229, 1), (3037, 1), (5711, 1), (16553, 1), (3129064048761336817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP3037
  · exact FacP0.primeP5711
  · exact FacP1.primeP16553
  · exact FacP21.primeP3129064048761336817

private theorem hprime_12490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (62189152072630049247772304778973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP62189152072630049247772304778973

private theorem hprime_12491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (381980493210600809620890873808837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP381980493210600809620890873808837

private theorem hprime_12492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (651018780113389, 1), (4106299838327546501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP651018780113389
  · exact FacP21.primeP4106299838327546501

private theorem hprime_12493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (642799, 1), (18319202558373885734053643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP5.primeP642799
  · exact FacP26.primeP18319202558373885734053643

private theorem hprime_12494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1233458351, 1), (2166974871338473062426409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1233458351
  · exact FacP25.primeP2166974871338473062426409

private theorem hprime_12495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (4798048875817068493016370911987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP29.primeP4798048875817068493016370911987

private theorem hprime_12496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1979, 1), (765899, 1), (61821346399236068916737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1979
  · exact FacP5.primeP765899
  · exact FacP24.primeP61821346399236068916737

private theorem hprime_12497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (349, 1), (947, 1), (1154801817400941491151251209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP947
  · exact FacP27.primeP1154801817400941491151251209

private theorem hprime_12498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (277, 1), (2141681, 1), (90736993, 1), (205903849839839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP277
  · exact FacP6.primeP2141681
  · exact FacP9.primeP90736993
  · exact FacP18.primeP205903849839839

private theorem hprime_12499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (54504356110543241043261746981591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP54504356110543241043261746981591

private theorem hprime_12500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5233, 1), (18128699532403, 1), (883681576862969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP5233
  · exact FacP17.primeP18128699532403
  · exact FacP18.primeP883681576862969

private theorem hprime_12501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8269, 1), (1131047, 1), (285418076495723420596223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8269
  · exact FacP6.primeP1131047
  · exact FacP25.primeP285418076495723420596223

private theorem hprime_12502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (10955851, 1), (8401207946259765709153891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP10955851
  · exact FacP26.primeP8401207946259765709153891

private theorem hprime_12503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (1613, 1), (2443893730637234232394369039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP0.primeP1613
  · exact FacP27.primeP2443893730637234232394369039

private theorem hprime_12504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (307, 1), (1283, 1), (81628210230347135993606083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP307
  · exact FacP0.primeP1283
  · exact FacP26.primeP81628210230347135993606083

private theorem hprime_12505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (10449403, 1), (181131359, 1), (1425469965634213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP8.primeP10449403
  · exact FacP10.primeP181131359
  · exact FacP19.primeP1425469965634213

private theorem hprime_12506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1657, 1), (72460559009, 1), (766216375968501967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1657
  · exact FacP14.primeP72460559009
  · exact FacP21.primeP766216375968501967

private theorem hprime_12507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9625751, 1), (277137360419561863864108889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9625751
  · exact FacP27.primeP277137360419561863864108889

private theorem hprime_12508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (193, 1), (15259, 1), (1863982649, 1), (37378096470000581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP1.primeP15259
  · exact FacP12.primeP1863982649
  · exact FacP20.primeP37378096470000581

private theorem hprime_12509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (18536386213, 1), (20556099460112770071799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP18536386213
  · exact FacP24.primeP20556099460112770071799

private theorem hprime_12510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (281, 1), (6893363, 1), (13479415649618585696573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP281
  · exact FacP7.primeP6893363
  · exact FacP24.primeP13479415649618585696573

private theorem hprime_12511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (899291, 1), (28443465784651, 1), (104264661401729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP899291
  · exact FacP17.primeP28443465784651
  · exact FacP17.primeP104264661401729

private theorem hprime_12512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (13121, 1), (620239, 1), (19274970601314713392733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP13121
  · exact FacP5.primeP620239
  · exact FacP24.primeP19274970601314713392733

private theorem hprime_12513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (94002473, 1), (130898539, 1), (216710488662482597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP94002473
  · exact FacP10.primeP130898539
  · exact FacP20.primeP216710488662482597

private theorem hprime_12514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1177093, 1), (272464441, 1), (8314027142803328293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1177093
  · exact FacP10.primeP272464441
  · exact FacP22.primeP8314027142803328293

private theorem hprime_12515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (7237, 1), (7518919397073480519357974503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7237
  · exact FacP27.primeP7518919397073480519357974503

private theorem hprime_12516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (99909832544233, 1), (3811997074887171539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP99909832544233
  · exact FacP21.primeP3811997074887171539

private theorem hprime_12517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (3038459, 1), (250432799, 1), (4871890108614271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP7.primeP3038459
  · exact FacP10.primeP250432799
  · exact FacP19.primeP4871890108614271

private theorem hprime_12518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (227, 1), (536694368524903, 1), (705663719191919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP18.primeP536694368524903
  · exact FacP18.primeP705663719191919

private theorem hprime_12519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5276793915249599, 1), (301814302521097291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5276793915249599
  · exact FacP21.primeP301814302521097291

private theorem hprime_12520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2664778495005789804676193482556159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2664778495005789804676193482556159

private theorem hprime_12521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (59723, 1), (8210527727, 1), (3723962064139001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1459
  · exact FacP2.primeP59723
  · exact FacP13.primeP8210527727
  · exact FacP19.primeP3723962064139001

private theorem hprime_12522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (229, 1), (14803471, 1), (3363899797, 1), (4767745704767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP8.primeP14803471
  · exact FacP12.primeP3363899797
  · exact FacP16.primeP4767745704767

private theorem hprime_12523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (73127040803, 1), (33760991013284506507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP14.primeP73127040803
  · exact FacP22.primeP33760991013284506507

private theorem hprime_12524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (3101088366005996249509409101271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP29.primeP3101088366005996249509409101271

private theorem hprime_12525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (11000861, 1), (1848394564372459843240399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP8.primeP11000861
  · exact FacP25.primeP1848394564372459843240399

private theorem hprime_12526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1951, 1), (5009, 1), (16032950723208473217761413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1951
  · exact FacP0.primeP5009
  · exact FacP26.primeP16032950723208473217761413

private theorem hprime_12527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (195203, 1), (8739967, 1), (11917188325999209989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP4.primeP195203
  · exact FacP8.primeP8739967
  · exact FacP22.primeP11917188325999209989

private theorem hprime_12528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (197, 1), (74164876654624033377683727233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP197
  · exact FacP28.primeP74164876654624033377683727233

private theorem hprime_12529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (7064445060821658176925319335517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP7064445060821658176925319335517

private theorem hprime_12530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (507206847853, 1), (58976063484593884067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP15.primeP507206847853
  · exact FacP22.primeP58976063484593884067

private theorem hprime_12531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3139337683, 1), (121145558326230141295169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3139337683
  · exact FacP25.primeP121145558326230141295169

private theorem hprime_12532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2661858405416282946771024771894709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2661858405416282946771024771894709

private theorem hprime_12533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3079, 1), (306271150039, 1), (2822681286896255819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3079
  · exact FacP15.primeP306271150039
  · exact FacP21.primeP2822681286896255819

private theorem hprime_12534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53017, 1), (115067, 1), (436311868841391926276381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP53017
  · exact FacP3.primeP115067
  · exact FacP25.primeP436311868841391926276381

private theorem hprime_12535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (91772734584400559175573633905221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP91772734584400559175573633905221

private theorem hprime_12536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2661184765921639360113312037921759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2661184765921639360113312037921759

private theorem hprime_12537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (380092273672289230175466582626977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP380092273672289230175466582626977

private theorem hprime_12538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2660466311091950582921620976351039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2660466311091950582921620976351039

private theorem hprime_12539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5508018815119, 1), (20997546148169792557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP16.primeP5508018815119
  · exact FacP22.primeP20997546148169792557

private theorem hprime_12540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2591, 1), (884535850686949, 1), (1160572542433001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2591
  · exact FacP18.primeP884535850686949
  · exact FacP19.primeP1160572542433001

private theorem hprime_12541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (41, 1), (53, 1), (14683, 1), (156151, 1), (6738451, 1), (18999931718003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP1.primeP14683
  · exact FacP3.primeP156151
  · exact FacP7.primeP6738451
  · exact FacP17.primeP18999931718003

private theorem hprime_12542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (109, 1), (151, 1), (157, 1), (2753, 1), (1525261, 1), (626747997133331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP151
  · exact FacP0.primeP157
  · exact FacP0.primeP2753
  · exact FacP6.primeP1525261
  · exact FacP18.primeP626747997133331

private theorem hprime_12543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (125269, 1), (506476769, 1), (25097532166621369649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP125269
  · exact FacP11.primeP506476769
  · exact FacP22.primeP25097532166621369649

private theorem hprime_12544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (263, 1), (11551, 1), (1332193, 1), (27776699, 1), (762831118429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP1.primeP11551
  · exact FacP6.primeP1332193
  · exact FacP8.primeP27776699
  · exact FacP15.primeP762831118429

private theorem hprime_12545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107885339, 1), (24638907457620726131538451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP107885339
  · exact FacP26.primeP24638907457620726131538451

private theorem hprime_12546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (25315027, 1), (504938915471, 1), (3923257125509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP25315027
  · exact FacP15.primeP504938915471
  · exact FacP16.primeP3923257125509

private theorem hprime_12547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (28087, 1), (1202561, 1), (3734565979, 1), (158423997041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP28087
  · exact FacP6.primeP1202561
  · exact FacP12.primeP3734565979
  · exact FacP14.primeP158423997041

private theorem hprime_12548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (13523, 1), (87337, 1), (4818697697972280771767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP1.primeP13523
  · exact FacP3.primeP87337
  · exact FacP24.primeP4818697697972280771767

private theorem hprime_12549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (20286630425747838799607975098919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP20286630425747838799607975098919

private theorem hprime_12550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (29, 1), (53, 1), (61, 1), (149, 1), (12103605967270674971787943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP149
  · exact FacP26.primeP12103605967270674971787943

private theorem hprime_12551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2657279337985448745136036193612089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2657279337985448745136036193612089

private theorem hprime_12552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13332378957803, 1), (199306850869635507853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP13332378957803
  · exact FacP23.primeP199306850869635507853

private theorem hprime_12553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24517, 1), (108333932726751617045486940077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24517
  · exact FacP28.primeP108333932726751617045486940077

private theorem hprime_12554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (541434859869443, 1), (4905277880242427713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP541434859869443
  · exact FacP22.primeP4905277880242427713

private theorem hprime_12555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (785839043504487805634152330121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP785839043504487805634152330121

private theorem hprime_12556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (751, 1), (883, 1), (2521, 1), (17518497779, 1), (4771810310723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP0.primeP883
  · exact FacP0.primeP2521
  · exact FacP13.primeP17518497779
  · exact FacP16.primeP4771810310723

private theorem hprime_12557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (281, 1), (6053, 1), (40111, 1), (26867579, 1), (111422459414429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP6053
  · exact FacP2.primeP40111
  · exact FacP8.primeP26867579
  · exact FacP18.primeP111422459414429

private theorem hprime_12558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2655080991607661191018343555229839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2655080991607661191018343555229839

private theorem hprime_12559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2654587610311491063290357976926689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2654587610311491063290357976926689

private theorem hprime_12560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (865339, 1), (59351177872827848590012021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP865339
  · exact FacP26.primeP59351177872827848590012021

private theorem hprime_12561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2654318512564217664533830877935909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2654318512564217664533830877935909

private theorem hprime_12562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (113, 1), (3833, 1), (84719, 1), (663588883333697751271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP113
  · exact FacP0.primeP3833
  · exact FacP3.primeP84719
  · exact FacP23.primeP663588883333697751271

private theorem hprime_12563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1458713, 1), (168589363157, 1), (161074518644297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP1458713
  · exact FacP14.primeP168589363157
  · exact FacP18.primeP161074518644297

private theorem hprime_12564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (5653, 1), (185923, 1), (3075457390083727477991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP0.primeP5653
  · exact FacP4.primeP185923
  · exact FacP24.primeP3075457390083727477991

private theorem hprime_12565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (134917, 1), (27628696477, 1), (711894909844307551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP134917
  · exact FacP13.primeP27628696477
  · exact FacP21.primeP711894909844307551

private theorem hprime_12566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (4093, 1), (56523641, 1), (68680365298448579659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP4093
  · exact FacP9.primeP56523641
  · exact FacP22.primeP68680365298448579659

private theorem hprime_12567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (2515714783248673, 1), (3022224859921907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP19.primeP2515714783248673
  · exact FacP19.primeP3022224859921907

private theorem hprime_12568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (13567, 1), (563552326903653337471980361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP1.primeP13567
  · exact FacP27.primeP563552326903653337471980361

private theorem hprime_12569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1301, 1), (209911692540607, 1), (313322212921667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP18.primeP209911692540607
  · exact FacP18.primeP313322212921667

private theorem hprime_12570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (8645261, 1), (7483121876078745436434109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP8.primeP8645261
  · exact FacP26.primeP7483121876078745436434109

private theorem hprime_12571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (1311006535653401600598422099443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP28.primeP1311006535653401600598422099443

private theorem hprime_12572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (2551, 1), (19478965049, 1), (352071734295895151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2551
  · exact FacP13.primeP19478965049
  · exact FacP21.primeP352071734295895151

private theorem hprime_12573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (113, 1), (3780389308349, 1), (46674829515370079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP16.primeP3780389308349
  · exact FacP20.primeP46674829515370079

private theorem hprime_12574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (223, 1), (3467, 1), (2227721172653300984949647669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP223
  · exact FacP0.primeP3467
  · exact FacP27.primeP2227721172653300984949647669

private theorem hprime_12575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3323, 1), (8951, 1), (85027, 1), (1048393985992533067859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3323
  · exact FacP0.primeP8951
  · exact FacP3.primeP85027
  · exact FacP23.primeP1048393985992533067859

private theorem hprime_12576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (11449100248841, 1), (153017401822942273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP16.primeP11449100248841
  · exact FacP20.primeP153017401822942273

private theorem hprime_12577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (13453899127036820367862584120947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP29.primeP13453899127036820367862584120947

private theorem hprime_12578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2650104428637616923973448734077689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2650104428637616923973448734077689

private theorem hprime_12579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (3223189, 1), (1034453520613, 1), (1069539020309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP7.primeP3223189
  · exact FacP15.primeP1034453520613
  · exact FacP15.primeP1069539020309

private theorem hprime_12580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2957, 1), (10427, 1), (2299697491513, 1), (37365552948677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2957
  · exact FacP1.primeP10427
  · exact FacP16.primeP2299697491513
  · exact FacP17.primeP37365552948677

private theorem hprime_12581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40247493226321, 1), (65821824652987969079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP40247493226321
  · exact FacP22.primeP65821824652987969079

private theorem hprime_12582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (21727, 1), (85889, 1), (12562564616870101170781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP21727
  · exact FacP3.primeP85889
  · exact FacP24.primeP12562564616870101170781

private theorem hprime_12583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (236771, 1), (1484542643, 1), (7535025552507459763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP236771
  · exact FacP11.primeP1484542643
  · exact FacP22.primeP7535025552507459763

private theorem hprime_12584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2648491410756535164929683068849809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2648491410756535164929683068849809

private theorem hprime_12585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (107, 1), (1153, 1), (2588461, 1), (4535371, 1), (107562299772167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP1153
  · exact FacP6.primeP2588461
  · exact FacP7.primeP4535371
  · exact FacP18.primeP107562299772167

private theorem hprime_12586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (953, 1), (7621897277633, 1), (28044031986741997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP16.primeP7621897277633
  · exact FacP20.primeP28044031986741997

private theorem hprime_12587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44269, 1), (59813057865240479578308274681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44269
  · exact FacP28.primeP59813057865240479578308274681

private theorem hprime_12588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (3463, 1), (15823, 1), (6339911, 1), (4459187162789339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1709
  · exact FacP0.primeP3463
  · exact FacP1.primeP15823
  · exact FacP7.primeP6339911
  · exact FacP19.primeP4459187162789339

private theorem hprime_12589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (3779, 1), (1050139, 1), (9682472567, 1), (348117330853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3779
  · exact FacP6.primeP1050139
  · exact FacP13.primeP9682472567
  · exact FacP15.primeP348117330853

private theorem hprime_12590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (63892691, 1), (128887266727, 1), (7839644458207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP9.primeP63892691
  · exact FacP14.primeP128887266727
  · exact FacP16.primeP7839644458207

private theorem hprime_12591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (971, 1), (3583, 1), (54011, 1), (13752961, 1), (53903126423327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP3583
  · exact FacP2.primeP54011
  · exact FacP8.primeP13752961
  · exact FacP17.primeP53903126423327

private theorem hprime_12592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (7330571, 1), (534162709, 1), (10087458450381043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP7.primeP7330571
  · exact FacP11.primeP534162709
  · exact FacP19.primeP10087458450381043

private theorem hprime_12593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (991, 1), (2087, 1), (32812674509, 1), (140775922441769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP991
  · exact FacP0.primeP2087
  · exact FacP13.primeP32812674509
  · exact FacP18.primeP140775922441769

private theorem hprime_12594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (31882553286221222659689013231823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP31882553286221222659689013231823

private theorem hprime_12595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1848737914530587, 1), (1430922763516785997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1848737914530587
  · exact FacP21.primeP1430922763516785997

private theorem hprime_12596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (3629947, 1), (13560439, 1), (92495227153993633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP7.primeP3629947
  · exact FacP8.primeP13560439
  · exact FacP20.primeP92495227153993633

private theorem hprime_12597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (61515751278375819861098233871623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP61515751278375819861098233871623

private theorem hprime_12598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (139212789110100533199822874114261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP139212789110100533199822874114261

private theorem hprime_12599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (383, 1), (222728966087537689106343541933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP28.primeP222728966087537689106343541933

private theorem hprime_12600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (2024939033797, 1), (11980750258120497433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP16.primeP2024939033797
  · exact FacP22.primeP11980750258120497433

private theorem hprime_12601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (26249, 1), (114397183871, 1), (28406035105701091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP26249
  · exact FacP14.primeP114397183871
  · exact FacP20.primeP28406035105701091

private theorem hprime_12602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (2879, 1), (1584779359, 1), (10932474873254119733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2879
  · exact FacP11.primeP1584779359
  · exact FacP22.primeP10932474873254119733

private theorem hprime_12603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (167, 1), (173491, 1), (503982273734997822569843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP167
  · exact FacP4.primeP173491
  · exact FacP25.primeP503982273734997822569843

private theorem hprime_12604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (371797, 1), (7108674817980105279497530487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP371797
  · exact FacP27.primeP7108674817980105279497530487

private theorem hprime_12605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7089517, 1), (42522701813, 1), (8766230917079959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7089517
  · exact FacP13.primeP42522701813
  · exact FacP19.primeP8766230917079959

private theorem hprime_12606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (29, 1), (53, 1), (61, 1), (227, 1), (11587, 1), (29569, 1), (11513881, 1), (4620865861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP227
  · exact FacP1.primeP11587
  · exact FacP2.primeP29569
  · exact FacP8.primeP11513881
  · exact FacP12.primeP4620865861

private theorem hprime_12607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (122428450315686957115225572578093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP122428450315686957115225572578093

private theorem hprime_12608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (40890433, 1), (9231803044543144113740189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP40890433
  · exact FacP26.primeP9231803044543144113740189

private theorem hprime_12609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (11359951, 1), (2801590313971201209357023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP8.primeP11359951
  · exact FacP25.primeP2801590313971201209357023

private theorem hprime_12610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (7979573736923199918139081910039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP29.primeP7979573736923199918139081910039

private theorem hprime_12611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (533111, 1), (12058841, 1), (13185409, 1), (18338368999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP5.primeP533111
  · exact FacP8.primeP12058841
  · exact FacP8.primeP13185409
  · exact FacP13.primeP18338368999

private theorem hprime_12612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (236947, 1), (102244909566000624886317443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP4.primeP236947
  · exact FacP26.primeP102244909566000624886317443

private theorem hprime_12613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (158621, 1), (21865841, 1), (792141809003771159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP158621
  · exact FacP8.primeP21865841
  · exact FacP21.primeP792141809003771159

private theorem hprime_12614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (254027, 1), (29226005912867, 1), (355622417966551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP254027
  · exact FacP17.primeP29226005912867
  · exact FacP18.primeP355622417966551

private theorem hprime_12615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2161690649, 1), (20018960359382145210631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP12.primeP2161690649
  · exact FacP24.primeP20018960359382145210631

private theorem hprime_12616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (1123, 1), (10531, 1), (12583, 1), (15619, 1), (62171, 1), (48196361501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP1123
  · exact FacP1.primeP10531
  · exact FacP1.primeP12583
  · exact FacP1.primeP15619
  · exact FacP2.primeP62171
  · exact FacP14.primeP48196361501

private theorem hprime_12617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2639360251312201174784894254536089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2639360251312201174784894254536089

private theorem hprime_12618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (14851, 1), (28393, 1), (21657671993763170782817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP14851
  · exact FacP1.primeP28393
  · exact FacP24.primeP21657671993763170782817

private theorem hprime_12619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (2399017, 1), (2345490247209143212911133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP2399017
  · exact FacP25.primeP2345490247209143212911133

private theorem hprime_12620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17450942924663123, 1), (91192563288097133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP17450942924663123
  · exact FacP20.primeP91192563288097133

private theorem hprime_12621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (2027891647887484635445572920389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP28.primeP2027891647887484635445572920389

private theorem hprime_12622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1453, 1), (49209569, 1), (895031953, 1), (41224330069529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1453
  · exact FacP9.primeP49209569
  · exact FacP11.primeP895031953
  · exact FacP17.primeP41224330069529

private theorem hprime_12623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (229, 1), (5733479923393765549788152869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP27.primeP5733479923393765549788152869

private theorem hprime_12624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1237771317649, 1), (2130723268577574755111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1237771317649
  · exact FacP23.primeP2130723268577574755111

private theorem hprime_12625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (15156782387, 1), (13383599286278620717789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP15156782387
  · exact FacP24.primeP13383599286278620717789

private theorem hprime_12626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359, 1), (397, 1), (637942361482433581406719717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP397
  · exact FacP27.primeP637942361482433581406719717

private theorem hprime_12627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (797, 1), (761435120710731107497227269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP797
  · exact FacP27.primeP761435120710731107497227269

private theorem hprime_12628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227327434205030881973000989852927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP227327434205030881973000989852927

private theorem hprime_12629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (8447, 1), (11237579, 1), (233374729417657442897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP8447
  · exact FacP8.primeP11237579
  · exact FacP23.primeP233374729417657442897

private theorem hprime_12630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (2029, 1), (668639054738283870495277537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP2029
  · exact FacP27.primeP668639054738283870495277537

private theorem hprime_12631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (345435031, 1), (2205137095411437003521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP10.primeP345435031
  · exact FacP23.primeP2205137095411437003521

private theorem hprime_12632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (129625678183201, 1), (20332429362119088689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP129625678183201
  · exact FacP22.primeP20332429362119088689

private theorem hprime_12633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (732908051, 1), (21539008849, 1), (166943027711861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP732908051
  · exact FacP13.primeP21539008849
  · exact FacP18.primeP166943027711861

private theorem hprime_12634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (2647459, 1), (3081082049, 1), (1080519063020021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP2647459
  · exact FacP12.primeP3081082049
  · exact FacP18.primeP1080519063020021

private theorem hprime_12635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55529, 1), (47453919413495694524447806321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55529
  · exact FacP28.primeP47453919413495694524447806321

private theorem hprime_12636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (922494661441, 1), (408044891168861178797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP922494661441
  · exact FacP23.primeP408044891168861178797

private theorem hprime_12637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2599774884134599, 1), (1013335095436414411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2599774884134599
  · exact FacP21.primeP1013335095436414411

private theorem hprime_12638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (87131227, 1), (26650359607, 1), (39611226182111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP9.primeP87131227
  · exact FacP13.primeP26650359607
  · exact FacP17.primeP39611226182111

private theorem hprime_12639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (31380473, 1), (1951768457165969562405731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP9.primeP31380473
  · exact FacP25.primeP1951768457165969562405731

private theorem hprime_12640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (202584174904576890082401076925003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP202584174904576890082401076925003

private theorem hprime_12641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2928119, 1), (15958277, 1), (56351806539993510743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP2928119
  · exact FacP8.primeP15958277
  · exact FacP22.primeP56351806539993510743

private theorem hprime_12642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21584063318470859, 1), (121992919226965571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP21584063318470859
  · exact FacP20.primeP121992919226965571

private theorem hprime_12643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (376151174899302849642812621970737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP376151174899302849642812621970737

private theorem hprime_12644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1567, 1), (13457, 1), (124861480035379723536408461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1567
  · exact FacP1.primeP13457
  · exact FacP26.primeP124861480035379723536408461

private theorem hprime_12645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (41, 1), (53, 1), (54013, 1), (574237567, 1), (3912896915685481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP2.primeP54013
  · exact FacP11.primeP574237567
  · exact FacP19.primeP3912896915685481

private theorem hprime_12646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3187, 1), (825906786873484820028505738357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3187
  · exact FacP28.primeP825906786873484820028505738357

private theorem hprime_12647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (4139, 1), (2783346523, 1), (223120600873986623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP0.primeP4139
  · exact FacP12.primeP2783346523
  · exact FacP20.primeP223120600873986623

private theorem hprime_12648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (941, 1), (1455819993790310878931262419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP941
  · exact FacP27.primeP1455819993790310878931262419

private theorem hprime_12649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (2109109, 1), (7470002242835639800924613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP6.primeP2109109
  · exact FacP26.primeP7470002242835639800924613

private theorem hprime_12650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (21943558238521, 1), (146019989555847079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP17.primeP21943558238521
  · exact FacP20.primeP146019989555847079

private theorem hprime_12651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2161, 1), (6561769997, 1), (185508852173923423777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2161
  · exact FacP12.primeP6561769997
  · exact FacP23.primeP185508852173923423777

private theorem hprime_12652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (25679, 1), (244462034491037650511217559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP1.primeP25679
  · exact FacP26.primeP244462034491037650511217559

private theorem hprime_12653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (296473, 1), (43703376800635182132246331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP296473
  · exact FacP26.primeP43703376800635182132246331

private theorem hprime_12654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15511, 1), (50227, 1), (3658693, 1), (54117617, 1), (10313900087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15511
  · exact FacP2.primeP50227
  · exact FacP7.primeP3658693
  · exact FacP9.primeP54117617
  · exact FacP13.primeP10313900087

private theorem hprime_12655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1337326541, 1), (18808532893, 1), (6149041601809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP11.primeP1337326541
  · exact FacP13.primeP18808532893
  · exact FacP16.primeP6149041601809

private theorem hprime_12656 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (23, 1), (311, 1), (947, 1), (1543981, 1), (2110709, 1), (2134465778659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP0.primeP947
  · exact FacP6.primeP1543981
  · exact FacP6.primeP2110709
  · exact FacP16.primeP2134465778659

private theorem hprime_12657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (483907163673607, 1), (15656893602777871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP18.primeP483907163673607
  · exact FacP20.primeP15656893602777871

private theorem hprime_12658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157, 1), (741341, 1), (39010254091, 1), (30473683636093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP5.primeP741341
  · exact FacP13.primeP39010254091
  · exact FacP17.primeP30473683636093

private theorem hprime_12659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (375526075602446947696191067338277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP375526075602446947696191067338277

private theorem hprime_12660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (439, 1), (1033, 1), (63691325481872118670604777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP1033
  · exact FacP26.primeP63691325481872118670604777

private theorem hprime_12661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (1112991629329981, 1), (9797408373273359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP18.primeP1112991629329981
  · exact FacP19.primeP9797408373273359

private theorem hprime_12662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (479, 1), (9241, 1), (547893880657, 1), (2056063285229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP9241
  · exact FacP15.primeP547893880657
  · exact FacP16.primeP2056063285229

private theorem hprime_12663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55849405596011, 1), (47047355920347196699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP55849405596011
  · exact FacP22.primeP47047355920347196699

private theorem hprime_12664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2169575553917, 1), (19853378015787228557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP16.primeP2169575553917
  · exact FacP22.primeP19853378015787228557

private theorem hprime_12665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (16481107, 1), (268810558886096948575909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP8.primeP16481107
  · exact FacP25.primeP268810558886096948575909

private theorem hprime_12666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (13931, 1), (209298232656789606198695069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP13931
  · exact FacP26.primeP209298232656789606198695069

private theorem hprime_12667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (110357913695053, 1), (820822091790421157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP110357913695053
  · exact FacP21.primeP820822091790421157

private theorem hprime_12668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (863, 1), (434778355611437201808685050049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP28.primeP434778355611437201808685050049

private theorem hprime_12669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (8783, 1), (1431698777, 1), (2346807428864542811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP8783
  · exact FacP11.primeP1431698777
  · exact FacP21.primeP2346807428864542811

private theorem hprime_12670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20303899423, 1), (234227576017, 1), (552233043049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP20303899423
  · exact FacP14.primeP234227576017
  · exact FacP15.primeP552233043049

private theorem hprime_12671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (8093, 1), (133436860301, 1), (187015826671116151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8093
  · exact FacP14.primeP133436860301
  · exact FacP20.primeP187015826671116151

private theorem hprime_12672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2026151, 1), (11378461, 1), (113875317327246292799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2026151
  · exact FacP8.primeP11378461
  · exact FacP23.primeP113875317327246292799

private theorem hprime_12673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1667, 1), (3793, 1), (5413, 1), (15497177, 1), (4949581643504669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP0.primeP3793
  · exact FacP0.primeP5413
  · exact FacP8.primeP15497177
  · exact FacP19.primeP4949581643504669

private theorem hprime_12674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3167, 1), (357282377, 1), (79976968267537482619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3167
  · exact FacP10.primeP357282377
  · exact FacP22.primeP79976968267537482619

private theorem hprime_12675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (10019312603, 1), (20143641843601512939251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP10019312603
  · exact FacP24.primeP20143641843601512939251

private theorem hprime_12676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (39983, 1), (3859412169864581434979789399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP39983
  · exact FacP27.primeP3859412169864581434979789399

private theorem hprime_12677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (138883, 1), (1184881, 1), (1446881, 1), (1957847, 1), (2947541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP138883
  · exact FacP6.primeP1184881
  · exact FacP6.primeP1446881
  · exact FacP6.primeP1957847
  · exact FacP7.primeP2947541

private theorem hprime_12678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (9277, 1), (701737343, 1), (7490657718659528689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP9277
  · exact FacP11.primeP701737343
  · exact FacP22.primeP7490657718659528689

private theorem hprime_12679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (10675384743504552414170059456591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP29.primeP10675384743504552414170059456591

private theorem hprime_12680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (114876691, 1), (174258755761653034875209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP10.primeP114876691
  · exact FacP25.primeP174258755761653034875209

private theorem hprime_12681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (397, 1), (22668393079879, 1), (5497982180222881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP17.primeP22668393079879
  · exact FacP19.primeP5497982180222881

private theorem hprime_12682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34549, 1), (75890691763417906457669759561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34549
  · exact FacP28.primeP75890691763417906457669759561

private theorem hprime_12683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (9049, 1), (33521, 1), (31200934534707953230673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP9049
  · exact FacP2.primeP33521
  · exact FacP24.primeP31200934534707953230673

private theorem hprime_12684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (167737912642219, 1), (1354632751813350883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP167737912642219
  · exact FacP21.primeP1354632751813350883

private theorem hprime_12685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (84545883999919256403482578442089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP84545883999919256403482578442089

private theorem hprime_12686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1013, 1), (5431, 1), (19687, 1), (2644745351, 1), (1307061693257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1013
  · exact FacP0.primeP5431
  · exact FacP1.primeP19687
  · exact FacP12.primeP2644745351
  · exact FacP15.primeP1307061693257

private theorem hprime_12687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34564771123, 1), (75818671234573468915993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP34564771123
  · exact FacP24.primeP75818671234573468915993

private theorem hprime_12688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (295081, 1), (1445711123, 1), (142838334165113071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP4.primeP295081
  · exact FacP11.primeP1445711123
  · exact FacP20.primeP142838334165113071

private theorem hprime_12689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (934593916186019, 1), (17411767550261321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP18.primeP934593916186019
  · exact FacP20.primeP17411767550261321

private theorem hprime_12690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 2), (8971, 1), (108499, 1), (8434253, 1), (2292982256083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP8971
  · exact FacP3.primeP108499
  · exact FacP7.primeP8434253
  · exact FacP16.primeP2292982256083

private theorem hprime_12691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (281, 1), (937, 1), (1064179, 1), (219313931, 1), (1039680180533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP937
  · exact FacP6.primeP1064179
  · exact FacP10.primeP219313931
  · exact FacP15.primeP1039680180533

private theorem hprime_12692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (61, 1), (83, 1), (2384078848946539753866867809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP27.primeP2384078848946539753866867809

private theorem hprime_12693 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (163, 1), (211, 1), (3517, 1), (24408340741, 1), (15173682635833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP163
  · exact FacP0.primeP211
  · exact FacP0.primeP3517
  · exact FacP13.primeP24408340741
  · exact FacP17.primeP15173682635833

private theorem hprime_12694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (102231934681, 1), (25618716863169681766219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP102231934681
  · exact FacP24.primeP25618716863169681766219

private theorem hprime_12695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (659, 1), (13751, 1), (64730965619, 1), (9940556174671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP0.primeP659
  · exact FacP1.primeP13751
  · exact FacP14.primeP64730965619
  · exact FacP16.primeP9940556174671

private theorem hprime_12696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (12260837, 1), (48422993, 1), (4252224020890067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP12260837
  · exact FacP9.primeP48422993
  · exact FacP19.primeP4252224020890067

private theorem hprime_12697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2617714673145191570862364934622439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2617714673145191570862364934622439

private theorem hprime_12698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (4519, 1), (3887443951736700227911897669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP4519
  · exact FacP27.primeP3887443951736700227911897669

private theorem hprime_12699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (631, 1), (1621, 1), (111121, 1), (2246574641, 1), (539421800921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP0.primeP1621
  · exact FacP3.primeP111121
  · exact FacP12.primeP2246574641
  · exact FacP15.primeP539421800921

private theorem hprime_12700 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (1423, 1), (1794852333594734903152843943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP1423
  · exact FacP27.primeP1794852333594734903152843943

private theorem hprime_12701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (491, 1), (569, 1), (202715263, 1), (114652061387586739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP569
  · exact FacP10.primeP202715263
  · exact FacP20.primeP114652061387586739

private theorem hprime_12702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3919, 1), (6581, 1), (61663307177516783508576881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3919
  · exact FacP0.primeP6581
  · exact FacP26.primeP61663307177516783508576881

private theorem hprime_12703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6199, 1), (426167051, 1), (990474830727810221411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6199
  · exact FacP11.primeP426167051
  · exact FacP23.primeP990474830727810221411

private theorem hprime_12704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1439, 1), (106956127731819221143143500993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP28.primeP106956127731819221143143500993

private theorem hprime_12705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (883, 1), (48413, 1), (51673, 1), (28882466873728525247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP2.primeP48413
  · exact FacP2.primeP51673
  · exact FacP22.primeP28882466873728525247

private theorem hprime_12706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (804331852641841, 1), (191295847544531237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP18.primeP804331852641841
  · exact FacP20.primeP191295847544531237

private theorem hprime_12707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (383, 1), (2243, 1), (2971, 1), (4817, 1), (14461, 1), (41677529041481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP383
  · exact FacP0.primeP2243
  · exact FacP0.primeP2971
  · exact FacP0.primeP4817
  · exact FacP1.primeP14461
  · exact FacP17.primeP41677529041481

private theorem hprime_12708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (193, 1), (1936030553006736667692046291009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP28.primeP1936030553006736667692046291009

private theorem hprime_12709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 3), (61, 1), (2180400107766832031678156123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP27.primeP2180400107766832031678156123

private theorem hprime_12710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (15473627600615687246855129530231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP15473627600615687246855129530231

private theorem hprime_12711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15288754433, 1), (171040653488759938923973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP15288754433
  · exact FacP25.primeP171040653488759938923973

private theorem hprime_12712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (33926736113, 1), (77071250530879485770243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP33926736113
  · exact FacP24.primeP77071250530879485770243

private theorem hprime_12713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (262079, 1), (705169, 1), (2021104790213491036877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP262079
  · exact FacP5.primeP705169
  · exact FacP23.primeP2021104790213491036877

private theorem hprime_12714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (733, 1), (1522321974317, 1), (3390910869755089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP0.primeP733
  · exact FacP15.primeP1522321974317
  · exact FacP19.primeP3390910869755089

private theorem hprime_12715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (172519873, 1), (48415368577, 1), (196976438611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP10.primeP172519873
  · exact FacP14.primeP48415368577
  · exact FacP14.primeP196976438611

private theorem hprime_12716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (303112813, 1), (210335823049568108982083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP10.primeP303112813
  · exact FacP25.primeP210335823049568108982083

private theorem hprime_12717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (307, 1), (661, 1), (1902671, 1), (92330011, 1), (3858776387353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP661
  · exact FacP6.primeP1902671
  · exact FacP9.primeP92330011
  · exact FacP16.primeP3858776387353

private theorem hprime_12718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (29, 1), (53, 1), (16301, 1), (330838316009, 1), (57821155924871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP16301
  · exact FacP15.primeP330838316009
  · exact FacP17.primeP57821155924871

private theorem hprime_12719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1187, 1), (3467, 1), (34369, 1), (18475212174007077565409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1187
  · exact FacP0.primeP3467
  · exact FacP2.primeP34369
  · exact FacP24.primeP18475212174007077565409

private theorem hprime_12720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (140319019069, 1), (18618967731449832447581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP140319019069
  · exact FacP24.primeP18618967731449832447581

private theorem hprime_12721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4494058900527029, 1), (83044935034366153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4494058900527029
  · exact FacP20.primeP83044935034366153

private theorem hprime_12722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1979, 1), (31319089694993, 1), (42145445065971437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1979
  · exact FacP17.primeP31319089694993
  · exact FacP20.primeP42145445065971437

private theorem hprime_12723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (227, 1), (29873, 1), (6718303, 1), (13769339, 1), (62149637111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP227
  · exact FacP2.primeP29873
  · exact FacP7.primeP6718303
  · exact FacP8.primeP13769339
  · exact FacP14.primeP62149637111

private theorem hprime_12724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1429773185957, 1), (12097479610338760087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP15.primeP1429773185957
  · exact FacP22.primeP12097479610338760087

private theorem hprime_12725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (3779, 1), (31177, 1), (58479976945520284676927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP3779
  · exact FacP2.primeP31177
  · exact FacP24.primeP58479976945520284676927

private theorem hprime_12726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (701, 1), (757481, 1), (158634908966341581644999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP5.primeP757481
  · exact FacP25.primeP158634908966341581644999

private theorem hprime_12727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (137427745920641099579344513141061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP137427745920641099579344513141061

private theorem hprime_12728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (1860721, 1), (391502110789, 1), (882601925771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP6.primeP1860721
  · exact FacP15.primeP391502110789
  · exact FacP15.primeP882601925771

private theorem hprime_12729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (544897, 1), (182838367, 1), (903657554881639009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP544897
  · exact FacP10.primeP182838367
  · exact FacP21.primeP903657554881639009

private theorem hprime_12730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (11778268637, 1), (5154620852545560148079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP13.primeP11778268637
  · exact FacP24.primeP5154620852545560148079

private theorem hprime_12731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1249, 1), (95401, 1), (2163533539, 1), (10125657745485199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1249
  · exact FacP3.primeP95401
  · exact FacP12.primeP2163533539
  · exact FacP19.primeP10125657745485199

private theorem hprime_12732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (2619433301, 1), (27244231601, 1), (232941400577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP12.primeP2619433301
  · exact FacP13.primeP27244231601
  · exact FacP14.primeP232941400577

private theorem hprime_12733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1637, 1), (129097, 1), (28284973, 1), (436601721645147547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1637
  · exact FacP3.primeP129097
  · exact FacP8.primeP28284973
  · exact FacP21.primeP436601721645147547

private theorem hprime_12734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (11971, 1), (816763, 1), (51275904331, 1), (179486267567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP11971
  · exact FacP5.primeP816763
  · exact FacP14.primeP51275904331
  · exact FacP14.primeP179486267567

private theorem hprime_12735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (172423, 1), (8995309907, 1), (88548642726197501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP172423
  · exact FacP13.primeP8995309907
  · exact FacP20.primeP88548642726197501

private theorem hprime_12736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (62011, 1), (169943, 1), (247601127922286829626393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP62011
  · exact FacP4.primeP169943
  · exact FacP25.primeP247601127922286829626393

private theorem hprime_12737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (659, 1), (59092833137957399287180240453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP659
  · exact FacP28.primeP59092833137957399287180240453

private theorem hprime_12738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (6871504597, 1), (6223036188544804328327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP12.primeP6871504597
  · exact FacP24.primeP6223036188544804328327

private theorem hprime_12739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (859, 1), (69191, 1), (528720472866899325480067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP859
  · exact FacP3.primeP69191
  · exact FacP25.primeP528720472866899325480067

private theorem hprime_12740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1487, 1), (71902970826233, 1), (155359464599837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1487
  · exact FacP17.primeP71902970826233
  · exact FacP18.primeP155359464599837

private theorem hprime_12741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (372541725784232824387746461596487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP372541725784232824387746461596487

private theorem hprime_12742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7665693053, 1), (340120409925516515671213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP7665693053
  · exact FacP25.primeP340120409925516515671213

private theorem hprime_12743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (924595328403511, 1), (4786939029967771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP924595328403511
  · exact FacP19.primeP4786939029967771

private theorem hprime_12744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (347, 1), (84402162001734364886772197633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP347
  · exact FacP28.primeP84402162001734364886772197633

private theorem hprime_12745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4567, 1), (172969, 1), (7023118681, 1), (36137939094931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4567
  · exact FacP4.primeP172969
  · exact FacP12.primeP7023118681
  · exact FacP17.primeP36137939094931

private theorem hprime_12746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12619, 1), (206539766636786480877845368661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12619
  · exact FacP28.primeP206539766636786480877845368661

private theorem hprime_12747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (79330961504159, 1), (32849340893519808521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP79330961504159
  · exact FacP22.primeP32849340893519808521

private theorem hprime_12748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (48180241, 1), (249849721641178554425353199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP48180241
  · exact FacP26.primeP249849721641178554425353199

private theorem hprime_12749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2683, 1), (23167, 1), (191664221921, 1), (218700100402739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2683
  · exact FacP1.primeP23167
  · exact FacP14.primeP191664221921
  · exact FacP18.primeP218700100402739

private theorem hprime_12750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (499, 1), (1709, 1), (4101059764799, 1), (106419579269503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP1709
  · exact FacP16.primeP4101059764799
  · exact FacP17.primeP106419579269503

private theorem hprime_12751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6977852932664903, 1), (373361098476898513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP6977852932664903
  · exact FacP21.primeP373361098476898513

private theorem hprime_12752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3449, 1), (755302023845923470760101511661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3449
  · exact FacP28.primeP755302023845923470760101511661

private theorem hprime_12753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (8219, 1), (223045454593262208649583141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8219
  · exact FacP26.primeP223045454593262208649583141

private theorem hprime_12754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (2287, 1), (244669, 1), (5344214852392021825903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP2287
  · exact FacP4.primeP244669
  · exact FacP24.primeP5344214852392021825903

private theorem hprime_12755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (31, 1), (53, 1), (2339, 1), (156619, 1), (101429854932389861869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2339
  · exact FacP3.primeP156619
  · exact FacP23.primeP101429854932389861869

private theorem hprime_12756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35141, 1), (74095580186709464122073011849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35141
  · exact FacP28.primeP74095580186709464122073011849

private theorem hprime_12757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (176774629, 1), (14728694615398086398876771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP176774629
  · exact FacP26.primeP14728694615398086398876771

private theorem hprime_12758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (134699, 1), (56046643, 1), (14994347143912181869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP134699
  · exact FacP9.primeP56046643
  · exact FacP22.primeP14994347143912181869

private theorem hprime_12759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (212633, 1), (991951117, 1), (649661942310593071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP212633
  · exact FacP11.primeP991951117
  · exact FacP21.primeP649661942310593071

private theorem hprime_12760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (971, 1), (34939, 1), (10962747347371339587209123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP2.primeP34939
  · exact FacP26.primeP10962747347371339587209123

private theorem hprime_12761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2251, 1), (23333, 1), (2915115866167997295449549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2251
  · exact FacP1.primeP23333
  · exact FacP25.primeP2915115866167997295449549

private theorem hprime_12762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (665102953, 1), (977258383, 1), (4002899393162141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP665102953
  · exact FacP11.primeP977258383
  · exact FacP19.primeP4002899393162141

private theorem hprime_12763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (59, 1), (61, 1), (733, 1), (90611273, 1), (49501703437044029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP59
  · exact FacP0.primeP61
  · exact FacP0.primeP733
  · exact FacP9.primeP90611273
  · exact FacP20.primeP49501703437044029

private theorem hprime_12764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7025775287, 1), (370251790645181220123947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP7025775287
  · exact FacP25.primeP370251790645181220123947

private theorem hprime_12765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (108929, 1), (7658089, 1), (3117889952180116909739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP108929
  · exact FacP7.primeP7658089
  · exact FacP24.primeP3117889952180116909739

private theorem hprime_12766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26227, 1), (7872367, 1), (434832427, 1), (349030461181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP26227
  · exact FacP7.primeP7872367
  · exact FacP11.primeP434832427
  · exact FacP15.primeP349030461181

private theorem hprime_12767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (107, 1), (109, 1), (13711, 1), (391733, 1), (121036552279847917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP109
  · exact FacP1.primeP13711
  · exact FacP5.primeP391733
  · exact FacP20.primeP121036552279847917

private theorem hprime_12768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3464429, 1), (65547431325151280824181053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3464429
  · exact FacP26.primeP65547431325151280824181053

private theorem hprime_12769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (1330867, 1), (983372483473847614246871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1987
  · exact FacP6.primeP1330867
  · exact FacP25.primeP983372483473847614246871

private theorem hprime_12770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2716424411934161, 1), (957278099509501499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2716424411934161
  · exact FacP21.primeP957278099509501499

private theorem hprime_12771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (626236585614583, 1), (9724382276196149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP18.primeP626236585614583
  · exact FacP19.primeP9724382276196149

private theorem hprime_12772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4840049, 1), (508506122459, 1), (1056314932813499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4840049
  · exact FacP15.primeP508506122459
  · exact FacP18.primeP1056314932813499

private theorem hprime_12773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (9884651712730018281098915526493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP29.primeP9884651712730018281098915526493

private theorem hprime_12774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2599530249108304369335237120825389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2599530249108304369335237120825389

private theorem hprime_12775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4276383176939, 1), (31990983110800975979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP4276383176939
  · exact FacP22.primeP31990983110800975979

private theorem hprime_12776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (29202719738246420903146833644951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP29202719738246420903146833644951

private theorem hprime_12777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27242736749, 1), (95386829493406673673511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP27242736749
  · exact FacP24.primeP95386829493406673673511

private theorem hprime_12778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2598110180329730230798087530921709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2598110180329730230798087530921709

private theorem hprime_12779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1861, 1), (48138321421064648565216136031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1861
  · exact FacP28.primeP48138321421064648565216136031

private theorem hprime_12780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (866750473, 1), (2310849068919967453439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1297
  · exact FacP11.primeP866750473
  · exact FacP23.primeP2310849068919967453439

private theorem hprime_12781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (257, 1), (67836588629859824639722869413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP257
  · exact FacP28.primeP67836588629859824639722869413

private theorem hprime_12782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (2713531, 1), (1373412484440565358263687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP6.primeP2713531
  · exact FacP25.primeP1373412484440565358263687

private theorem hprime_12783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2412531089, 1), (153811986095500529914093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2412531089
  · exact FacP25.primeP153811986095500529914093

private theorem hprime_12784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (147443223736709, 1), (765938057470031437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP18.primeP147443223736709
  · exact FacP21.primeP765938057470031437

private theorem hprime_12785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (66103, 1), (81083, 1), (1368591583, 1), (354078213575267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP66103
  · exact FacP3.primeP81083
  · exact FacP11.primeP1368591583
  · exact FacP18.primeP354078213575267

private theorem hprime_12786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (331, 1), (631, 1), (114074420047117191321614891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP331
  · exact FacP0.primeP631
  · exact FacP26.primeP114074420047117191321614891

private theorem hprime_12787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (218774197, 1), (20221606954571767670851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP10.primeP218774197
  · exact FacP24.primeP20221606954571767670851

private theorem hprime_12788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (207978495672257, 1), (1783564740997054111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP207978495672257
  · exact FacP21.primeP1783564740997054111

private theorem hprime_12789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2596379996078365325077766673011239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2596379996078365325077766673011239

private theorem hprime_12790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (227, 1), (398591, 1), (116331732023578825081577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP227
  · exact FacP5.primeP398591
  · exact FacP25.primeP116331732023578825081577

private theorem hprime_12791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1447, 1), (2789, 1), (13063, 1), (15058159, 1), (3270444062156749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1447
  · exact FacP0.primeP2789
  · exact FacP1.primeP13063
  · exact FacP8.primeP15058159
  · exact FacP19.primeP3270444062156749

private theorem hprime_12792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (157, 1), (27241, 1), (230006117954553859808423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP27241
  · exact FacP25.primeP230006117954553859808423

private theorem hprime_12793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (105983, 1), (185737, 1), (1772989, 1), (74369355480604361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP105983
  · exact FacP4.primeP185737
  · exact FacP6.primeP1772989
  · exact FacP20.primeP74369355480604361

private theorem hprime_12794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (9202861, 1), (67407162671, 1), (8958534249557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP8.primeP9202861
  · exact FacP14.primeP67407162671
  · exact FacP16.primeP8958534249557

private theorem hprime_12795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (992851253, 1), (38626188893, 1), (67669728942671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP992851253
  · exact FacP13.primeP38626188893
  · exact FacP17.primeP67669728942671

private theorem hprime_12796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2594783414424093595268377521728959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2594783414424093595268377521728959

private theorem hprime_12797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 2), (53, 1), (67, 1), (571, 1), (1873, 1), (7714589209344833499883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP571
  · exact FacP0.primeP1873
  · exact FacP24.primeP7714589209344833499883

private theorem hprime_12798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (1657, 1), (4231, 1), (14411, 1), (33587, 1), (111642330827873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1657
  · exact FacP0.primeP4231
  · exact FacP1.primeP14411
  · exact FacP2.primeP33587
  · exact FacP18.primeP111642330827873

private theorem hprime_12799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (42881358351709, 1), (1406505527625913357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP17.primeP42881358351709
  · exact FacP21.primeP1406505527625913357

def facTablePart_31 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2385426376043, Q := 2209381574400, lo := 714550, hi := 1429097, k := 11284340810015, N0 := 65015386972185433575580044519579573985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (86969543748283338004829071076869, 1)], hprime := hprime_12400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2385246412529, Q := 2209214891520, lo := 714711, hi := 1429420, k := 11280939871565, N0 := 65005577421336925732366510569037370035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (281589150753689, 1), (1367569467208674383, 1)], hprime := hprime_12401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384986465231, Q := 2208974127360, lo := 714945, hi := 1429886, k := 11276027404915, N0 := 64991409376690928970160496326913318285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (11768827747083603035701473439571, 1)], hprime := hprime_12402, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384826497663, Q := 2208825964800, lo := 715088, hi := 1430174, k := 11273004348515, N0 := 64982691347487018773497146697685699485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (89, 1), (581197, 1), (24349149887, 1), (4561843809961, 1)], hprime := hprime_12403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384806501717, Q := 2208807444480, lo := 715106, hi := 1430210, k := 11272626466465, N0 := 64981601634952672065704164403745296735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (253447, 1), (17988018127, 1), (657465520375519, 1)], hprime := hprime_12404, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384706521987, Q := 2208714842880, lo := 715196, hi := 1430390, k := 11270737056215, N0 := 64976153209334745416039040966420114985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2111, 1), (1810979, 1), (22735441306109878256401, 1)], hprime := hprime_12405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384506562527, Q := 2208529639680, lo := 715376, hi := 1430749, k := 11266958235715, N0 := 64965257043367926563207734253653911485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (15919, 1), (26728638667, 1), (3186422829940289, 1)], hprime := hprime_12406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384326599013, Q := 2208362956800, lo := 715538, hi := 1431073, k := 11263557297265, N0 := 64955451275204488864668349996712270735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3607316910074099, 1), (746696370709798711, 1)], hprime := hprime_12407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384286607121, Q := 2208325916160, lo := 715574, hi := 1431145, k := 11262801533165, N0 := 64953272316118738872701664718912694035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (193, 1), (4548433002181, 1), (180486921284461469, 1)], hprime := hprime_12408, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384226619283, Q := 2208270355200, lo := 715628, hi := 1431254, k := 11261667887015, N0 := 64950003946017017329401530818401744985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (569, 1), (1217, 1), (134119236671391121589794967, 1)], hprime := hprime_12409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384146635499, Q := 2208196273920, lo := 715700, hi := 1431398, k := 11260156358815, N0 := 64945646247131608368347821114605522785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (645857, 1), (1043921, 1), (307266645375589929719, 1)], hprime := hprime_12410, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834138144823, Q := 1698776352000, lo := 7157963, hi := 14315923, k := 866132691515, N0 := 38436838306893310014653259858173228485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821968056694739, 1), (1939123413534593501, 1)], hprime := hprime_12411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2384026659823, Q := 2208085152000, lo := 715808, hi := 1431614, k := 11257889066515, N0 := 64939109972911108705366832623664853485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (241, 1), (863, 1), (131449, 1), (615289, 1), (8425606822483387, 1)], hprime := hprime_12412, heq := rfl },
  { C := 3380195, D := 1824768, P := 192306317549, Q := 178114083840, lo := 715870, hi := 1431738, k := 908033556185, N0 := 422543300292770594141652243952927015, pe := [(5, 1), (7, 2), (53, 1), (1097, 1), (104822141, 1), (282989037845165518387, 1)], hprime := hprime_12413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383906684147, Q := 2207974030080, lo := 715917, hi := 1431830, k := 11255621774215, N0 := 64932574027619745576705335410428580985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (8221, 1), (1334677313953, 1), (247628582549633, 1)], hprime := hprime_12414, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383746716579, Q := 2207825867520, lo := 716061, hi := 1432119, k := 11252598717815, N0 := 64923859945565473791875881113653723785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3677, 1), (28843, 1), (41808005849, 1), (607188521599381, 1)], hprime := hprime_12415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383686728741, Q := 2207770306560, lo := 716115, hi := 1432227, k := 11251465071665, N0 := 64920592315554309450794602587977667535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2692124914598976133145121401118709, 1)], hprime := hprime_12416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383486769281, Q := 2207585103360, lo := 716295, hi := 1432588, k := 11247686251165, N0 := 64909700809416924834156088976023752035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (107, 1), (28942054463389, 1), (12972820358879749, 1)], hprime := hprime_12417, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383246817929, Q := 2207362859520, lo := 716512, hi := 1433021, k := 11243151666565, N0 := 64896632208125563920028007326595175035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (14379191, 1), (8137155305459341688172713, 1)], hprime := hprime_12418, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383206826037, Q := 2207325818880, lo := 716548, hi := 1433094, k := 11242395902465, N0 := 64894454235827223531019795881908788735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (149, 1), (1123, 1), (5189, 1), (112526021, 1), (331848277842241, 1)], hprime := hprime_12419, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383146838199, Q := 2207270257920, lo := 716603, hi := 1433202, k := 11241262256315, N0 := 64891187345906616392157372731067625285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (991, 1), (5881, 1), (101581, 1), (649326454031864175187, 1)], hprime := hprime_12420, heq := rfl },
  { C := 3380195, D := 1824768, P := 2383126842253, Q := 2207251737600, lo := 716621, hi := 1433238, k := 11240884374265, N0 := 64890098400873588264443203418437481735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (37309, 1), (25909679, 1), (2783655746780353895599, 1)], hprime := hprime_12421, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382906886847, Q := 2207048014080, lo := 716820, hi := 1433636, k := 11236727671715, N0 := 64878120608547029172506408321963963485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (289049, 1), (112301614657, 1), (82880721432519623, 1)], hprime := hprime_12422, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382826903063, Q := 2206973932800, lo := 716892, hi := 1433781, k := 11235216143515, N0 := 64873765321808621463128967987999984485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (331, 1), (3581, 1), (50527, 1), (325231, 1), (2061385771695331, 1)], hprime := hprime_12423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382726923333, Q := 2206881331200, lo := 716982, hi := 1433962, k := 11233326733265, N0 := 64868321418966322160356849619110258735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (134471, 1), (211199, 1), (13530905520629023908763, 1)], hprime := hprime_12424, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382646939549, Q := 2206807249920, lo := 717055, hi := 1434107, k := 11231815205065, N0 := 64863966461157050985298900562850676535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1593966339778789, 1), (1687474000214840681, 1)], hprime := hprime_12425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382586951711, Q := 2206751688960, lo := 717109, hi := 1434215, k := 11230681558915, N0 := 64860700338737762426515290393319772285, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (43, 1), (53, 1), (13549903, 1), (2984004075329986257193, 1)], hprime := hprime_12426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382426984143, Q := 2206603526400, lo := 717254, hi := 1434505, k := 11227658502515, N0 := 64851991080977493145038374836209401485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27426913, 1), (3501944382631, 1), (27999474128713, 1)], hprime := hprime_12427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382187032791, Q := 2206381282560, lo := 717472, hi := 1434940, k := 11223123917915, N0 := 64838928290767544337221305759558501285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2749, 1), (8803, 1), (39749, 1), (174799, 1), (15991086368945747, 1)], hprime := hprime_12428, heq := rfl },
  { C := 3380195, D := 1824768, P := 2382127044953, Q := 2206325721600, lo := 717526, hi := 1435049, k := 11221990271765, N0 := 64835662798795767469216720538961024235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67194993848243, 1), (2105892360748784417, 1)], hprime := hprime_12429, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834018169147, Q := 1698665230080, lo := 7176280, hi := 14352558, k := 863865399215, N0 := 38431809953477729183660118790088955985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (36599, 1), (1012665226159975171894961927, 1)], hprime := hprime_12430, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381987073331, Q := 2206196079360, lo := 717653, hi := 1435303, k := 11219345097415, N0 := 64828043637320504185572193766446185785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (20599, 1), (685519, 1), (3110073679, 1), (32200100041, 1)], hprime := hprime_12431, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381887093601, Q := 2206103477760, lo := 717744, hi := 1435485, k := 11217455687165, N0 := 64822601653231501332997107850832108035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (6079, 1), (63169728130703408871349957753, 1)], hprime := hprime_12432, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381807109817, Q := 2206029396480, lo := 717816, hi := 1435630, k := 11215944158965, N0 := 64818248230424867318096784757193044235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (206760070273608406252402063054253, 1)], hprime := hprime_12433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381747121979, Q := 2205973835520, lo := 717871, hi := 1435739, k := 11214810512815, N0 := 64814983259257556629431394059627528785, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (20208612946192213884108382315823, 1)], hprime := hprime_12434, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833998173201, Q := 1698646709760, lo := 7179343, hi := 14358682, k := 863487517165, N0 := 38430971926554353985997879152962838035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911413, 1), (1867302669049, 1), (936405950662757, 1)], hprime := hprime_12435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381647142249, Q := 2205881233920, lo := 717962, hi := 1435921, k := 11212921102565, N0 := 64809541823383781334055460273520779035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3701, 1), (244481, 1), (1278905021, 1), (80085003007021, 1)], hprime := hprime_12436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381587154411, Q := 2205825672960, lo := 718016, hi := 1436030, k := 11211787456415, N0 := 64806277071502561668269730427758194785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (7700242102996513443316882443991, 1)], hprime := hprime_12437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381527166573, Q := 2205770112000, lo := 718071, hi := 1436139, k := 11210653810265, N0 := 64803012401853626136063873401421709735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2571731, 1), (4777769, 1), (218704258908262464151, 1)], hprime := hprime_12438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381327207113, Q := 2205584908800, lo := 718253, hi := 1436502, k := 11206874989765, N0 := 64792130763590337549010098120599698235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (151, 1), (197, 1), (4129, 1), (210131, 1), (1303741, 1), (393341211631, 1)], hprime := hprime_12439, heq := rfl },
  { C := 3380195, D := 1824768, P := 192287802523, Q := 178096934400, lo := 718254, hi := 1436504, k := 904933206415, N0 := 422461938307634082159196338639017585, pe := [(5, 1), (7, 1), (283, 1), (24659, 1), (59771, 1), (32299773313, 1), (895916738401, 1)], hprime := hprime_12440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381227227383, Q := 2205492307200, lo := 718344, hi := 1436684, k := 11204985579515, N0 := 64786690287093210478732680561130772485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1334057, 1), (118460952516665108836195231, 1)], hprime := hprime_12441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381147243599, Q := 2205418225920, lo := 718416, hi := 1436830, k := 11203474051315, N0 := 64782338070360077089670492152407830285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (337, 1), (125659, 1), (263226015114058322599853, 1)], hprime := hprime_12442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381107251707, Q := 2205381185280, lo := 718453, hi := 1436902, k := 11202718287215, N0 := 64780162016815033150859313160997091985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (89, 1), (797, 1), (456276753907091025991363301, 1)], hprime := hprime_12443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381087255761, Q := 2205362664960, lo := 718471, hi := 1436939, k := 11202340405165, N0 := 64779074003747891870383702468529406035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (7727, 1), (11214369546488176662593275057, 1)], hprime := hprime_12444, heq := rfl },
  { C := 3380195, D := 1824768, P := 2381027267923, Q := 2205307104000, lo := 718526, hi := 1437048, k := 11201206759015, N0 := 64775810019367990784676785604077080985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3329, 1), (62068098233793014430148643407, 1)], hprime := hprime_12445, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380927288193, Q := 2205214502400, lo := 718617, hi := 1437230, k := 11199317348765, N0 := 64770370228139898160898308206492315235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49873145004211, 1), (53854544564201945899, 1)], hprime := hprime_12446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380607353057, Q := 2204918177280, lo := 718908, hi := 1437813, k := 11193271235965, N0 := 64752964431212638924964806496841583235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (859, 1), (2053, 1), (80137663336062495760619453, 1)], hprime := hprime_12447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380547365219, Q := 2204862616320, lo := 718963, hi := 1437923, k := 11192137589815, N0 := 64749701104691010907896872187798051785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (34403, 1), (115719269, 1), (39673414833100052461, 1)], hprime := hprime_12448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380507373327, Q := 2204825575680, lo := 718999, hi := 1437996, k := 11191381825715, N0 := 64747525599361194526284845325894641485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (3385811084359135308000825454423, 1)], hprime := hprime_12449, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380447385489, Q := 2204770014720, lo := 719054, hi := 1438105, k := 11190248179565, N0 := 64744262409893373398516699049227942035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1279, 1), (55711, 1), (37679273702738190176506561, 1)], hprime := hprime_12450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380327409813, Q := 2204658892800, lo := 719164, hi := 1438324, k := 11187980887265, N0 := 64737736277654583543720024954172840735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21299232866077, 1), (126039386653815694057, 1)], hprime := hprime_12451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2380307413867, Q := 2204640372480, lo := 719182, hi := 1438361, k := 11187603005215, N0 := 64736648620927340175423863145884917985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1394573, 1), (32185035338189, 1), (59809160041187, 1)], hprime := hprime_12452, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379907494947, Q := 2204269966080, lo := 719547, hi := 1439091, k := 11180045364215, N0 := 64714897405135769259697659433402110985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1517012529704994200220834135131, 1)], hprime := hprime_12453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379887499001, Q := 2204251445760, lo := 719565, hi := 1439128, k := 11179667482165, N0 := 64713809940283855536421200870441753035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (109, 1), (167, 1), (128076151759, 1), (13868208784477799, 1)], hprime := hprime_12454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379827511163, Q := 2204195884800, lo := 719620, hi := 1439237, k := 11178533836015, N0 := 64710547600549637122311740394511411985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20173, 1), (4225604081, 1), (31479550101504789703, 1)], hprime := hprime_12455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379707535487, Q := 2204084762880, lo := 719730, hi := 1439457, k := 11176266543715, N0 := 64704023167778052694832437900929027485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1933, 1), (2591, 1), (484129, 1), (30492281951, 1), (36290564747, 1)], hprime := hprime_12456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379607555757, Q := 2203992161280, lo := 719821, hi := 1439640, k := 11174377133465, N0 := 64698586391733711635649297215634565735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (800430317, 1), (3351845530482341219112017, 1)], hprime := hprime_12457, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379527571973, Q := 2203918080000, lo := 719894, hi := 1439786, k := 11172865605265, N0 := 64694237135362807055462530306251194735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (301831, 1), (568831759, 1), (919140134188970173, 1)], hprime := hprime_12458, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379487580081, Q := 2203881039360, lo := 719931, hi := 1439859, k := 11172109841165, N0 := 64692062561998877521089062064510242035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (367, 1), (5431, 1), (15122648502723242603564753, 1)], hprime := hprime_12459, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379287620621, Q := 2203695836160, lo := 720114, hi := 1440225, k := 11168331020665, N0 := 64681190243394457406420872985312806535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (43970449141167464238244255147169, 1)], hprime := hprime_12460, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379247628729, Q := 2203658795520, lo := 720151, hi := 1440298, k := 11167575256565, N0 := 64679015889316618894927065595374785035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2682107231570251664728470478763209, 1)], hprime := hprime_12461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379227632783, Q := 2203640275200, lo := 720169, hi := 1440335, k := 11167197374515, N0 := 64677928725983080328110140703643457485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (485314751, 1), (9390862289, 1), (2711940392153, 1)], hprime := hprime_12462, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379187640891, Q := 2203603234560, lo := 720206, hi := 1440408, k := 11166441610415, N0 := 64675754426726764572336248526656168785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5807, 1), (24799, 1), (377789, 1), (13696357, 1), (211721491643, 1)], hprime := hprime_12463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2379107657107, Q := 2203529153280, lo := 720279, hi := 1440555, k := 11164930082215, N0 := 64671405937857178572228294598583056985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1709, 1), (66615330446149, 1), (1024190989972373, 1)], hprime := hprime_12464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378807717917, Q := 2203251348480, lo := 720554, hi := 1441105, k := 11159261851465, N0 := 64655100406607396520171453675888791735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (131, 1), (11071, 1), (22343, 1), (207481, 1), (850285390344707, 1)], hprime := hprime_12465, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378627754403, Q := 2203084665600, lo := 720719, hi := 1441435, k := 11155860913015, N0 := 64645318074644936891895822955385422985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (151477, 1), (8456797, 1), (533620979, 1), (4267257031, 1)], hprime := hprime_12466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378527774673, Q := 2202992064000, lo := 720811, hi := 1441619, k := 11153971502765, N0 := 64639883765569119840108866852873937235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (129757, 1), (19980000701, 1), (147702880633130111, 1)], hprime := hprime_12467, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378347811159, Q := 2202825381120, lo := 720976, hi := 1441949, k := 11150570564315, N0 := 64630102584858638081951455604335957285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (298369, 1), (219083678127176049408085871, 1)], hprime := hprime_12468, heq := rfl },
  { C := 3380195, D := 1824768, P := 131917697017, Q := 122181998400, lo := 7210158, hi := 14420313, k := 61844364085, N0 := 198833561688337640345955897496691915, pe := [(5, 1), (7, 1), (23, 1), (269, 1), (183761, 1), (4996756500517472752996667, 1)], hprime := hprime_12469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378287823321, Q := 2202769820160, lo := 721031, hi := 1442060, k := 11149436918165, N0 := 64626842355753045763058730827008829035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (4142984396407, 1), (15043327746116809309, 1)], hprime := hprime_12470, heq := rfl },
  { C := 3380195, D := 1824768, P := 57452744491, Q := 53212723200, lo := 721105, hi := 1442206, k := 269311679455, N0 := 37714267004707180308793699508544545, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (683, 1), (6883, 1), (158187059, 1), (3843499703081681, 1)], hprime := hprime_12471, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378107859807, Q := 2202603137280, lo := 721197, hi := 1442391, k := 11146035979715, N0 := 64617062161829973607859793411584039485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (113, 1), (911, 1), (2169692599, 1), (244832368788155623, 1)], hprime := hprime_12472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378087863861, Q := 2202584616960, lo := 721215, hi := 1442427, k := 11145658097665, N0 := 64615975519300901220382063042884673535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4423, 1), (33729187, 1), (17960971614968738616209, 1)], hprime := hprime_12473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2378027876023, Q := 2202529056000, lo := 721270, hi := 1442538, k := 11144524451515, N0 := 64612715646535206813668787149737308485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1321, 1), (38269434181609811940211836403, 1)], hprime := hprime_12474, heq := rfl },
  { C := 3380195, D := 1824768, P := 2377727936833, Q := 2202251251200, lo := 721546, hi := 1443090, k := 11138856220765, N0 := 64596417516190996783800499975391971235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (52879, 1), (8508809, 1), (444648553, 1), (582135974921, 1)], hprime := hprime_12475, heq := rfl },
  { C := 3380195, D := 1824768, P := 2377427997643, Q := 2201973446400, lo := 721823, hi := 1443642, k := 11133187990015, N0 := 64580121441653890093429033286699113985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (27867527, 1), (284145119, 1), (7865104635488921, 1)], hprime := hprime_12476, heq := rfl },
  { C := 3380195, D := 1824768, P := 2377328017913, Q := 2201880844800, lo := 721915, hi := 1443827, k := 11131298579765, N0 := 64574689873654210827637837831724268235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (52101257209, 1), (51395708805231583493521, 1)], hprime := hprime_12477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2377188046291, Q := 2201751202560, lo := 722044, hi := 1444085, k := 11128653405415, N0 := 64567086062205319145569570685414613785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (981473, 1), (3950209349, 1), (36347274465960893, 1)], hprime := hprime_12478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2377148054399, Q := 2201714161920, lo := 722081, hi := 1444158, k := 11127897641315, N0 := 64564913626880777084272795748752240285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (43731893, 1), (3601323292189503762269539, 1)], hprime := hprime_12479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2377008082777, Q := 2201584519680, lo := 722210, hi := 1444417, k := 11125252466965, N0 := 64557310391057874337263638338425280235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (92312425934720662253803453764541, 1)], hprime := hprime_12480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376888107101, Q := 2201473397760, lo := 722321, hi := 1444638, k := 11122985174665, N0 := 64550793688120998466292380870896220535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7283, 1), (3975976798921, 1), (92440049386181863, 1)], hprime := hprime_12481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376848115209, Q := 2201436357120, lo := 722358, hi := 1444712, k := 11122229410565, N0 := 64548621526904070183595181998987511035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (203746271, 1), (30766788201519414304277, 1)], hprime := hprime_12482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376588167911, Q := 2201195592960, lo := 722598, hi := 1445192, k := 11117316943915, N0 := 64534503369843781126512011542030307285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2676114591326717027846237260710359, 1)], hprime := hprime_12483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376528180073, Q := 2201140032000, lo := 722653, hi := 1445303, k := 11116183297765, N0 := 64531245552885190059295556134535422235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (428956793, 1), (6238342742094903970006273, 1)], hprime := hprime_12484, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376428200343, Q := 2201047430400, lo := 722746, hi := 1445488, k := 11114293887515, N0 := 64525816040692614133001181165213056485, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (29, 1), (53, 1), (191, 1), (7516409, 1), (483228821638889066033, 1)], hprime := hprime_12485, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376408204397, Q := 2201028910080, lo := 722764, hi := 1445525, k := 11113916005465, N0 := 64524730165664860325602263777823949735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (397, 1), (6102108596321, 1), (3183017431019651, 1)], hprime := hprime_12486, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376348216559, Q := 2200973349120, lo := 722820, hi := 1445636, k := 11112782359315, N0 := 64521472595403121659125426828607362285, pe := [(5, 1), (7, 1), (13, 3), (23, 1), (53, 1), (587, 1), (1172639077629273450447501011, 1)], hprime := hprime_12487, heq := rfl },
  { C := 3380195, D := 1824768, P := 2376248236829, Q := 2200880747520, lo := 722912, hi := 1445821, k := 11110892949065, N0 := 64516043494371966400730415956415492535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4741577, 1), (9249703617968523058865897, 1)], hprime := hprime_12488, heq := rfl },
  { C := 3380195, D := 1824768, P := 2375828321963, Q := 2200491820800, lo := 723301, hi := 1446599, k := 11102957426015, N0 := 64493243764420399700727512482467981985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (229, 1), (3037, 1), (5711, 1), (16553, 1), (3129064048761336817, 1)], hprime := hprime_12489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2375708346287, Q := 2200380698880, lo := 723412, hi := 1446821, k := 11100690133715, N0 := 64486730295953366417231252579032157485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (62189152072630049247772304778973, 1)], hprime := hprime_12490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2375588370611, Q := 2200269576960, lo := 723523, hi := 1447044, k := 11098422841415, N0 := 64480217156415469668054483953300729785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (381980493210600809620890873808837, 1)], hprime := hprime_12491, heq := rfl },
  { C := 3380195, D := 1824768, P := 2375328423313, Q := 2200028812800, lo := 723765, hi := 1447526, k := 11093510374765, N0 := 64466106482493036766739740064118553235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (651018780113389, 1), (4106299838327546501, 1)], hprime := hprime_12492, heq := rfl },
  { C := 3380195, D := 1824768, P := 2375228443583, Q := 2199936211200, lo := 723857, hi := 1447712, k := 11091620964515, N0 := 64460679711376598626441125742332827485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (642799, 1), (18319202558373885734053643, 1)], hprime := hprime_12493, heq := rfl },
  { C := 3380195, D := 1824768, P := 2375148459799, Q := 2199862129920, lo := 723932, hi := 1447860, k := 11090109436315, N0 := 64456338458948016381361979923756445285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1233458351, 1), (2166974871338473062426409, 1)], hprime := hprime_12494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2374988492231, Q := 2199713967360, lo := 724080, hi := 1448158, k := 11087086379915, N0 := 64447656392663033936963009990209543285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (4798048875817068493016370911987, 1)], hprime := hprime_12495, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833598254281, Q := 1698276303360, lo := 7241155, hi := 14482307, k := 855929876165, N0 := 38414213306840146482950118863716127035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1979, 1), (765899, 1), (61821346399236068916737, 1)], hprime := hprime_12496, heq := rfl },
  { C := 3380195, D := 1824768, P := 2374608569257, Q := 2199362081280, lo := 724434, hi := 1448864, k := 11079906620965, N0 := 64427038828856298438541831751679478235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (349, 1), (947, 1), (1154801817400941491151251209, 1)], hprime := hprime_12497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2374388613851, Q := 2199158357760, lo := 724638, hi := 1449274, k := 11075749918415, N0 := 64415103852139011563858817969728276785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (277, 1), (2141681, 1), (90736993, 1), (205903849839839, 1)], hprime := hprime_12498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2374188654391, Q := 2198973154560, lo := 724825, hi := 1449646, k := 11071971097915, N0 := 64404254832681762630154594394592281285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (54504356110543241043261746981591, 1)], hprime := hprime_12499, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833518270497, Q := 1698202222080, lo := 7253649, hi := 14507294, k := 854418347965, N0 := 38410862021469487028099888509472647235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5233, 1), (18128699532403, 1), (883681576862969, 1)], hprime := hprime_12500, heq := rfl },
  { C := 3380195, D := 1824768, P := 2373608771957, Q := 2198436065280, lo := 725366, hi := 1450728, k := 11061012518465, N0 := 64372797843184260449014354847304460735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8269, 1), (1131047, 1), (285418076495723420596223, 1)], hprime := hprime_12501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2373528788173, Q := 2198361984000, lo := 725440, hi := 1450877, k := 11059500990265, N0 := 64368459551117907012810630528067649735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (10955851, 1), (8401207946259765709153891, 1)], hprime := hprime_12502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2373308832767, Q := 2198158260480, lo := 725646, hi := 1451288, k := 11055344287715, N0 := 64356530001731372954399222828238995485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (1613, 1), (2443893730637234232394369039, 1)], hprime := hprime_12503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2373248844929, Q := 2198102699520, lo := 725702, hi := 1451401, k := 11054210641565, N0 := 64353276680137647856215814882704200035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (307, 1), (1283, 1), (81628210230347135993606083, 1)], hprime := hprime_12504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2373128869253, Q := 2197991577600, lo := 725814, hi := 1451625, k := 11051943349265, N0 := 64346770283647050060588617449912906735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (10449403, 1), (181131359, 1), (1425469965634213, 1)], hprime := hprime_12505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372948905739, Q := 2197824894720, lo := 725982, hi := 1451962, k := 11048542410815, N0 := 64337011305653284368996867446421710785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1657, 1), (72460559009, 1), (766216375968501967, 1)], hprime := hprime_12506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372828930063, Q := 2197713772800, lo := 726095, hi := 1452186, k := 11046275118515, N0 := 64330505731485527909168398207891409485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9625751, 1), (277137360419561863864108889, 1)], hprime := hprime_12507, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372708954387, Q := 2197602650880, lo := 726207, hi := 1452411, k := 11044007826215, N0 := 64324000486246907983659420247065504985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (193, 1), (15259, 1), (1863982649, 1), (37378096470000581, 1)], hprime := hprime_12508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372648966549, Q := 2197547089920, lo := 726263, hi := 1452523, k := 11042874180065, N0 := 64320747986976024221274740495791701535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (18536386213, 1), (20556099460112770071799, 1)], hprime := hprime_12509, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833458282659, Q := 1698146661120, lo := 7263048, hi := 14526093, k := 853284701815, N0 := 38408348653379157259472067366453819785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (281, 1), (6893363, 1), (13479415649618585696573, 1)], hprime := hprime_12510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372528990873, Q := 2197435968000, lo := 726376, hi := 1452748, k := 11040606887765, N0 := 64314243235131109097244999451522392235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (899291, 1), (28443465784651, 1), (104264661401729, 1)], hprime := hprime_12511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372389019251, Q := 2197306325760, lo := 726507, hi := 1453011, k := 11037961713415, N0 := 64306654773708589016752991931417921785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (13121, 1), (620239, 1), (19274970601314713392733, 1)], hprime := hprime_12512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372349027359, Q := 2197269285120, lo := 726544, hi := 1453086, k := 11037205949315, N0 := 64304486724105867413049434030814172285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (94002473, 1), (130898539, 1), (216710488662482597, 1)], hprime := hprime_12513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372289039521, Q := 2197213724160, lo := 726601, hi := 1453198, k := 11036072303165, N0 := 64301234718228688452143991196096964035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1177093, 1), (272464441, 1), (8314027142803328293, 1)], hprime := hprime_12514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372229051683, Q := 2197158163200, lo := 726657, hi := 1453311, k := 11034938657015, N0 := 64297982794583793624818421180805854985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (7237, 1), (7518919397073480519357974503, 1)], hprime := hprime_12515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2372089080061, Q := 2197028520960, lo := 726788, hi := 1453573, k := 11032293482665, N0 := 64290395292537921769424929887339208535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (99909832544233, 1), (3811997074887171539, 1)], hprime := hprime_12516, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371849128709, Q := 2196806277120, lo := 727013, hi := 1454024, k := 11027758898065, N0 := 64277389187782502376000191001746023535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (3038459, 1), (250432799, 1), (4871890108614271, 1)], hprime := hprime_12517, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371689161141, Q := 2196658114560, lo := 727164, hi := 1454325, k := 11024735841665, N0 := 64268719182232526189982567917360337535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (227, 1), (536694368524903, 1), (705663719191919, 1)], hprime := hprime_12518, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833398294821, Q := 1698091100160, lo := 7272472, hi := 14544942, k := 852151055665, N0 := 38405835367521111624424119042861091535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5276793915249599, 1), (301814302521097291, 1)], hprime := hprime_12519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371549189519, Q := 2196528472320, lo := 727295, hi := 1454588, k := 11022090667315, N0 := 64261133407064621139766405831841774285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2664778495005789804676193482556159, 1)], hprime := hprime_12520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371309238167, Q := 2196306228480, lo := 727521, hi := 1455039, k := 11017556082715, N0 := 64248130262671430555217088445588160485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (59723, 1), (8210527727, 1), (3723962064139001, 1)], hprime := hprime_12521, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371249250329, Q := 2196250667520, lo := 727578, hi := 1455152, k := 11016422436565, N0 := 64244879682153843243029441147590005035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (229, 1), (14803471, 1), (3363899797, 1), (4767745704767, 1)], hprime := hprime_12522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371149270599, Q := 2196158065920, lo := 727672, hi := 1455340, k := 11014533026315, N0 := 64239462230696273575116413027428855285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (73127040803, 1), (33760991013284506507, 1)], hprime := hprime_12523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371129274653, Q := 2196139545600, lo := 727690, hi := 1455378, k := 11014155144265, N0 := 64238378767815521019393765009871991735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (3101088366005996249509409101271, 1)], hprime := hprime_12524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371089282761, Q := 2196102504960, lo := 727728, hi := 1455453, k := 11013399380165, N0 := 64236211869464777285808426581233631035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (11000861, 1), (1848394564372459843240399, 1)], hprime := hprime_12525, heq := rfl },
  { C := 3380195, D := 1824768, P := 2371029294923, Q := 2196046944000, lo := 727785, hi := 1455566, k := 11012265734015, N0 := 64232961590465565130080312954464505985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1951, 1), (5009, 1), (16032950723208473217761413, 1)], hprime := hprime_12526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370949311139, Q := 2195972862720, lo := 727860, hi := 1455717, k := 11010754205815, N0 := 64228628013050168685789296948990715785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (195203, 1), (8739967, 1), (11917188325999209989, 1)], hprime := hprime_12527, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833358302929, Q := 1698054059520, lo := 7278769, hi := 14557535, k := 851395291565, N0 := 38404159889300350164158749504591550035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (197, 1), (74164876654624033377683727233, 1)], hprime := hprime_12528, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370889323301, Q := 2195917301760, lo := 727917, hi := 1455830, k := 11009620559665, N0 := 64225377925926286175080886567549155535, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (7064445060821658176925319335517, 1)], hprime := hprime_12529, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370429416543, Q := 2195491334400, lo := 728350, hi := 1456698, k := 11000929272515, N0 := 64200463323249070919692181755208711485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (507206847853, 1), (58976063484593884067, 1)], hprime := hprime_12530, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370409420597, Q := 2195472814080, lo := 728369, hi := 1456735, k := 11000551390465, N0 := 64199380189297454898289025015356244735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3139337683, 1), (121145558326230141295169, 1)], hprime := hprime_12531, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370249453029, Q := 2195324651520, lo := 728520, hi := 1457037, k := 10997528334065, N0 := 64190715446613663261383262374240907535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2661858405416282946771024771894709, 1)], hprime := hprime_12532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370229457083, Q := 2195306131200, lo := 728539, hi := 1457075, k := 10997150452015, N0 := 64189632394894331373559978453814539985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3079, 1), (306271150039, 1), (2822681286896255819, 1)], hprime := hprime_12533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370189465191, Q := 2195269090560, lo := 728577, hi := 1457151, k := 10996394687915, N0 := 64187466318866428975773368219437171285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53017, 1), (115067, 1), (436311868841391926276381, 1)], hprime := hprime_12534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2370049493569, Q := 2195139448320, lo := 728709, hi := 1457415, k := 10993749513565, N0 := 64179885340581765051049787267107728035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (91772734584400559175573633905221, 1)], hprime := hprime_12535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2369949513839, Q := 2195046846720, lo := 728804, hi := 1457604, k := 10991860103315, N0 := 64174470630200333169132519794483218285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2661184765921639360113312037921759, 1)], hprime := hprime_12536, heq := rfl },
  { C := 3380195, D := 1824768, P := 2369709562487, Q := 2194824602880, lo := 729031, hi := 1458058, k := 10987325518715, N0 := 64161476257250783499769636480346852485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (380092273672289230175466582626977, 1)], hprime := hprime_12537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2369629578703, Q := 2194750521600, lo := 729106, hi := 1458210, k := 10985813990515, N0 := 64157145091982388307154889844705305485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2660466311091950582921620976351039, 1)], hprime := hprime_12538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2369449615189, Q := 2194583838720, lo := 729277, hi := 1458550, k := 10982413052065, N0 := 64147400504638345992040883240781469535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (5508018815119, 1), (20997546148169792557, 1)], hprime := hprime_12539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2369349635459, Q := 2194491237120, lo := 729371, hi := 1458740, k := 10980523641815, N0 := 64141987164794983003121496091925279785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2591, 1), (884535850686949, 1), (1160572542433001, 1)], hprime := hprime_12540, heq := rfl },
  { C := 3380195, D := 1824768, P := 2369329639513, Q := 2194472716800, lo := 729390, hi := 1458778, k := 10980145759765, N0 := 64140904524237071783197576268629408235, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (41, 1), (53, 1), (14683, 1), (156151, 1), (6738451, 1), (18999931718003, 1)], hprime := hprime_12541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368989708431, Q := 2194157871360, lo := 729713, hi := 1459422, k := 10973721764915, N0 := 64122501032701411315348777202843278285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (109, 1), (151, 1), (157, 1), (2753, 1), (1525261, 1), (626747997133331, 1)], hprime := hprime_12542, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833238327253, Q := 1697942937600, lo := 7297727, hi := 14595451, k := 849127999265, N0 := 38399133673924156806242301741585856735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (125269, 1), (506476769, 1), (25097532166621369649, 1)], hprime := hprime_12543, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368689769241, Q := 2193880066560, lo := 729997, hi := 1459992, k := 10968053534165, N0 := 64106264850677915248984680662826005035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (263, 1), (11551, 1), (1332193, 1), (27776699, 1), (762831118429, 1)], hprime := hprime_12544, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368609785457, Q := 2193805985280, lo := 730073, hi := 1460144, k := 10966542005965, N0 := 64101935549341293750847051267509373235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107885339, 1), (24638907457620726131538451, 1)], hprime := hprime_12545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368489809781, Q := 2193694863360, lo := 730187, hi := 1460372, k := 10964274713665, N0 := 64095441871443975282240183239288089535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (25315027, 1), (504938915471, 1), (3923257125509, 1)], hprime := hprime_12546, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368449817889, Q := 2193657822720, lo := 730225, hi := 1460448, k := 10963518949565, N0 := 64093277385240232800331114180481972035, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (28087, 1), (1202561, 1), (3734565979, 1), (158423997041, 1)], hprime := hprime_12547, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368429821943, Q := 2193639302400, lo := 730244, hi := 1460486, k := 10963141067515, N0 := 64092195155843742248306558454316596485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (13523, 1), (87337, 1), (4818697697972280771767, 1)], hprime := hprime_12548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368329842213, Q := 2193546700800, lo := 730339, hi := 1460676, k := 10961251657265, N0 := 64086784145915096377483567855866550735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (20286630425747838799607975098919, 1)], hprime := hprime_12549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368309846267, Q := 2193528180480, lo := 730358, hi := 1460714, k := 10960873775215, N0 := 64085701971340128581178927342651907985, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (29, 1), (53, 1), (61, 1), (149, 1), (12103605967270674971787943, 1)], hprime := hprime_12550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368209866537, Q := 2193435578880, lo := 730453, hi := 1460904, k := 10958984364965, N0 := 64080291235519096488955512808955526235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2657279337985448745136036193612089, 1)], hprime := hprime_12551, heq := rfl },
  { C := 3380195, D := 1824768, P := 2368189870591, Q := 2193417058560, lo := 730472, hi := 1460942, k := 10958606482915, N0 := 64079209115765651448370787508691616285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13332378957803, 1), (199306850869635507853, 1)], hprime := hprime_12552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367649980049, Q := 2192917009920, lo := 730986, hi := 1461970, k := 10948403667565, N0 := 64049995336178568962937862817462214035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24517, 1), (108333932726751617045486940077, 1)], hprime := hprime_12553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367589992211, Q := 2192861448960, lo := 731044, hi := 1462084, k := 10947270021415, N0 := 64046749771830313799122457504456109785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (541434859869443, 1), (4905277880242427713, 1)], hprime := hprime_12554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367350040859, Q := 2192639205120, lo := 731272, hi := 1462542, k := 10942735436815, N0 := 64033768336760134479659564446692684785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (785839043504487805634152330121, 1)], hprime := hprime_12555, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367310048967, Q := 2192602164480, lo := 731311, hi := 1462618, k := 10941979672715, N0 := 64031604892165324356428884433950490485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (751, 1), (883, 1), (2521, 1), (17518497779, 1), (4771810310723, 1)], hprime := hprime_12556, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367250061129, Q := 2192546603520, lo := 731368, hi := 1462733, k := 10940846026565, N0 := 64028359793800012616232758431025615035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (281, 1), (6053, 1), (40111, 1), (26867579, 1), (111422459414429, 1)], hprime := hprime_12557, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367230065183, Q := 2192528083200, lo := 731387, hi := 1462771, k := 10940468144515, N0 := 64027278112618749621407354834367567485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2655080991607661191018343555229839, 1)], hprime := hprime_12558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2367010109777, Q := 2192324359680, lo := 731597, hi := 1463191, k := 10936311441965, N0 := 64015380222661606991246982613587105235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2654587610311491063290357976926689, 1)], hprime := hprime_12559, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833118351577, Q := 1697831815680, lo := 7316786, hi := 14633569, k := 846860706965, N0 := 38394107787477099982645345256284560235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (865339, 1), (59351177872827848590012021, 1)], hprime := hprime_12560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366890134101, Q := 2192213237760, lo := 731712, hi := 1463420, k := 10934044149665, N0 := 64008890930486108980233331621424445535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2654318512564217664533830877935909, 1)], hprime := hprime_12561, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366810150317, Q := 2192139156480, lo := 731788, hi := 1463573, k := 10932532621465, N0 := 64004564918440852825290615003151781735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (113, 1), (3833, 1), (84719, 1), (663588883333697751271, 1)], hprime := hprime_12562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366750162479, Q := 2192083595520, lo := 731845, hi := 1463688, k := 10931398975315, N0 := 64001320505344575531593429162111066285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1458713, 1), (168589363157, 1), (161074518644297, 1)], hprime := hprime_12563, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366650182749, Q := 2191990993920, lo := 731941, hi := 1463879, k := 10929509565065, N0 := 63995913332922522561164503470212316535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (5653, 1), (185923, 1), (3075457390083727477991, 1)], hprime := hprime_12564, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366590194911, Q := 2191935432960, lo := 731998, hi := 1463994, k := 10928375918915, N0 := 63992669139112336290346978480974532285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (134917, 1), (27628696477, 1), (711894909844307551, 1)], hprime := hprime_12565, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366530207073, Q := 2191879872000, lo := 732056, hi := 1464108, k := 10927242272765, N0 := 63989425027534434153109326311162847235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (4093, 1), (56523641, 1), (68680365298448579659, 1)], hprime := hprime_12566, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366510211127, Q := 2191861351680, lo := 732075, hi := 1464147, k := 10926864390715, N0 := 63988343675282307692603413992209196485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (2515714783248673, 1), (3022224859921907, 1)], hprime := hprime_12567, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366330247613, Q := 2191694668800, lo := 732247, hi := 1464491, k := 10923463452265, N0 := 63978611916174590215949567218756835735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (13567, 1), (563552326903653337471980361, 1)], hprime := hprime_12568, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366110292207, Q := 2191490945280, lo := 732458, hi := 1464912, k := 10919306749715, N0 := 63966718548993074932682200066411829485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1301, 1), (209911692540607, 1), (313322212921667, 1)], hprime := hprime_12569, heq := rfl },
  { C := 3380195, D := 1824768, P := 2366050304369, Q := 2191435384320, lo := 732515, hi := 1465027, k := 10918173103565, N0 := 63963475095273445864083530452008938035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (8645261, 1), (7483121876078745436434109, 1)], hprime := hprime_12570, heq := rfl },
  { C := 3380195, D := 1824768, P := 2365930328693, Q := 2191324262400, lo := 732630, hi := 1465257, k := 10915905811265, N0 := 63956988434531040127625809681481452735, pe := [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (1311006535653401600598422099443, 1)], hprime := hprime_12571, heq := rfl },
  { C := 3380195, D := 1824768, P := 1833058363739, Q := 1697776254720, lo := 7326354, hi := 14652705, k := 845727060815, N0 := 38391594967601997771216676242773060785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (2551, 1), (19478965049, 1), (352071734295895151, 1)], hprime := hprime_12572, heq := rfl },
  { C := 3380195, D := 1824768, P := 2365790357071, Q := 2191194620160, lo := 732764, hi := 1465526, k := 10913260636915, N0 := 63949421079394780999301159147409110285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (113, 1), (3780389308349, 1), (46674829515370079, 1)], hprime := hprime_12573, heq := rfl },
  { C := 3380195, D := 1824768, P := 192176712367, Q := 177994037760, lo := 732905, hi := 1465806, k := 886331107795, N0 := 421973930910854715317214109372290605, pe := [(5, 1), (7, 2), (223, 1), (3467, 1), (2227721172653300984949647669, 1)], hprime := hprime_12574, heq := rfl },
  { C := 3380195, D := 1824768, P := 2365610393557, Q := 2191027937280, lo := 732937, hi := 1465871, k := 10909859698465, N0 := 63939692280649292331522733873296320735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3323, 1), (8951, 1), (85027, 1), (1048393985992533067859, 1)], hprime := hprime_12575, heq := rfl },
  { C := 3380195, D := 1824768, P := 2365250466529, Q := 2190694571520, lo := 733283, hi := 1466562, k := 10903057821565, N0 := 63920236903429986602622449449575420035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (11449100248841, 1), (153017401822942273, 1)], hprime := hprime_12576, heq := rfl },
  { C := 3380195, D := 1824768, P := 2365150486799, Q := 2190601969920, lo := 733379, hi := 1466755, k := 10901168411315, N0 := 63914833157353105864688224567097470285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (13453899127036820367862584120947, 1)], hprime := hprime_12577, heq := rfl },
  { C := 3380195, D := 1824768, P := 2365010515177, Q := 2190472327680, lo := 733513, hi := 1467024, k := 10898523236965, N0 := 63907268296596132121619716222283470235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2650104428637616923973448734077689, 1)], hprime := hprime_12578, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364790559771, Q := 2190268604160, lo := 733725, hi := 1467447, k := 10894366534415, N0 := 63895381562818870280462089836977132785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (3223189, 1), (1034453520613, 1), (1069539020309, 1)], hprime := hprime_12579, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364710575987, Q := 2190194522880, lo := 733802, hi := 1467601, k := 10892855006215, N0 := 63891059388280207025913438125255764985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2957, 1), (10427, 1), (2299697491513, 1), (37365552948677, 1)], hprime := hprime_12580, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364590600311, Q := 2190083400960, lo := 733918, hi := 1467832, k := 10890587713915, N0 := 63884576400579825922690036622427377285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40247493226321, 1), (65821824652987969079, 1)], hprime := hprime_12581, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364550608419, Q := 2190046360320, lo := 733956, hi := 1467909, k := 10889831949815, N0 := 63882415477775062562575456405418891785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (21727, 1), (85889, 1), (12562564616870101170781, 1)], hprime := hprime_12582, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364310657067, Q := 2189824116480, lo := 734187, hi := 1468372, k := 10885297365215, N0 := 63869450708447800981966788084678237985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (236771, 1), (1484542643, 1), (7535025552507459763, 1)], hprime := hprime_12583, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364290661121, Q := 2189805596160, lo := 734207, hi := 1468410, k := 10884919483165, N0 := 63868370370393845502279307205313144035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2648491410756535164929683068849809, 1)], hprime := hprime_12584, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364230673283, Q := 2189750035200, lo := 734264, hi := 1468526, k := 10883785837015, N0 := 63865129411053501818936779780168594985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (107, 1), (1153, 1), (2588461, 1), (4535371, 1), (107562299772167, 1)], hprime := hprime_12585, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364130693553, Q := 2189657433600, lo := 734361, hi := 1468719, k := 10881896426765, N0 := 63859727994891338199098951448096789235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (953, 1), (7621897277633, 1), (28044031986741997, 1)], hprime := hprime_12586, heq := rfl },
  { C := 3380195, D := 1824768, P := 2364010717877, Q := 2189546311680, lo := 734477, hi := 1468950, k := 10879629134465, N0 := 63853246597015117011753091120839652735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44269, 1), (59813057865240479578308274681, 1)], hprime := hprime_12587, heq := rfl },
  { C := 3380195, D := 1824768, P := 2363810758417, Q := 2189361108480, lo := 734670, hi := 1469336, k := 10875850313965, N0 := 63842444998175051775775526748087529235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (3463, 1), (15823, 1), (6339911, 1), (4459187162789339, 1)], hprime := hprime_12588, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832918392117, Q := 1697646612480, lo := 7348779, hi := 14697556, k := 843081886465, N0 := 38385732041018975352915953953458836735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (3779, 1), (1050139, 1), (9682472567, 1), (348117330853, 1)], hprime := hprime_12589, heq := rfl },
  { C := 3380195, D := 1824768, P := 2363590803011, Q := 2189157384960, lo := 734882, hi := 1469761, k := 10871693611415, N0 := 63830564294765293063808573787361799785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (63892691, 1), (128887266727, 1), (7839644458207, 1)], hprime := hprime_12590, heq := rfl },
  { C := 3380195, D := 1824768, P := 2363510819227, Q := 2189083303680, lo := 734960, hi := 1469916, k := 10870182083215, N0 := 63826244313087540038056530593669743985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (971, 1), (3583, 1), (54011, 1), (13752961, 1), (53903126423327, 1)], hprime := hprime_12591, heq := rfl },
  { C := 3380195, D := 1824768, P := 2363390843551, Q := 2188972181760, lo := 735076, hi := 1470148, k := 10867914790915, N0 := 63819764614678524278028041867885324285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (7330571, 1), (534162709, 1), (10087458450381043, 1)], hprime := hprime_12592, heq := rfl },
  { C := 3380195, D := 1824768, P := 2363330855713, Q := 2188916620800, lo := 735134, hi := 1470264, k := 10866781144765, N0 := 63816524888822442598383606734132263235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (991, 1), (2087, 1), (32812674509, 1), (140775922441769, 1)], hprime := hprime_12593, heq := rfl },
  { C := 3380195, D := 1824768, P := 2363290863821, Q := 2188879580160, lo := 735172, hi := 1470341, k := 10866025380665, N0 := 63814365117269657108387245989089166535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (31882553286221222659689013231823, 1)], hprime := hprime_12594, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362910940847, Q := 2188527694080, lo := 735540, hi := 1471077, k := 10858845621715, N0 := 63793849110333826581108999741791613485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1848737914530587, 1), (1430922763516785997, 1)], hprime := hprime_12595, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362850953009, Q := 2188472133120, lo := 735598, hi := 1471193, k := 10857711975565, N0 := 63790610042336017970103547163447346035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (3629947, 1), (13560439, 1), (92495227153993633, 1)], hprime := hprime_12596, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362810961117, Q := 2188435092480, lo := 735637, hi := 1471271, k := 10856956211465, N0 := 63788450709355414525866508122010111735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (61515751278375819861098233871623, 1)], hprime := hprime_12597, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362750973279, Q := 2188379531520, lo := 735695, hi := 1471387, k := 10855822565315, N0 := 63785211778411412804160843576042676285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (139212789110100533199822874114261, 1)], hprime := hprime_12598, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362491025981, Q := 2188138767360, lo := 735947, hi := 1471891, k := 10850910098665, N0 := 63771177361227133109248160901329824535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (383, 1), (222728966087537689106343541933, 1)], hprime := hprime_12599, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362451034089, Q := 2188101726720, lo := 735986, hi := 1471969, k := 10850154334565, N0 := 63769018357175666199330613137596987035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (2024939033797, 1), (11980750258120497433, 1)], hprime := hprime_12600, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362391046251, Q := 2188046165760, lo := 736044, hi := 1472085, k := 10849020688415, N0 := 63765779919625369279104185508186146785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (26249, 1), (114397183871, 1), (28406035105701091, 1)], hprime := hprime_12601, heq := rfl },
  { C := 3380195, D := 1824768, P := 2362131098953, Q := 2187805401600, lo := 736297, hi := 1472590, k := 10844108221765, N0 := 63751747640480477057268196138551874235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (2879, 1), (1584779359, 1), (10932474873254119733, 1)], hprime := hprime_12602, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832818412387, Q := 1697554010880, lo := 7364884, hi := 14729765, k := 841192476215, N0 := 38381544510424430261300728382988054985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (167, 1), (173491, 1), (503982273734997822569843, 1)], hprime := hprime_12603, heq := rfl },
  { C := 3380195, D := 1824768, P := 2361831159763, Q := 2187527596800, lo := 736588, hi := 1473173, k := 10838439991015, N0 := 63735558467912744020731394703787976985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (371797, 1), (7108674817980105279497530487, 1)], hprime := hprime_12604, heq := rfl },
  { C := 3380195, D := 1824768, P := 2361711184087, Q := 2187416474880, lo := 736705, hi := 1473407, k := 10836172698715, N0 := 63729083374511639741175783865865112485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7089517, 1), (42522701813, 1), (8766230917079959, 1)], hprime := hprime_12605, heq := rfl },
  { C := 3380195, D := 1824768, P := 2361611204357, Q := 2187323873280, lo := 736802, hi := 1473601, k := 10834283288465, N0 := 63723687714609365471929052893620250735, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (29, 1), (53, 1), (61, 1), (227, 1), (11587, 1), (29569, 1), (11513881, 1), (4620865861, 1)], hprime := hprime_12606, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832798416441, Q := 1697535490560, lo := 7368113, hi := 14736224, k := 840814594165, N0 := 38380707031716282620837640875369265035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (122428450315686957115225572578093, 1)], hprime := hprime_12607, heq := rfl },
  { C := 3380195, D := 1824768, P := 2361591208411, Q := 2187305352960, lo := 736822, hi := 1473640, k := 10833905406415, N0 := 63722608610039671995939664305646644785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (40890433, 1), (9231803044543144113740189, 1)], hprime := hprime_12608, heq := rfl },
  { C := 3380195, D := 1824768, P := 2361191289491, Q := 2186934946560, lo := 737211, hi := 1474419, k := 10826347765415, N0 := 63701028437399098926348924999450173785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (11359951, 1), (2801590313971201209357023, 1)], hprime := hprime_12609, heq := rfl },
  { C := 3380195, D := 1824768, P := 2361051317869, Q := 2186805304320, lo := 737348, hi := 1474692, k := 10823702591065, N0 := 63693476240413881754580830846255450535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (7979573736923199918139081910039, 1)], hprime := hprime_12610, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360951338139, Q := 2186712702720, lo := 737445, hi := 1474887, k := 10821813180815, N0 := 63688082088103483267631768230155740785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (533111, 1), (12058841, 1), (13185409, 1), (18338368999, 1)], hprime := hprime_12611, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360811366517, Q := 2186583060480, lo := 737582, hi := 1475160, k := 10819168006465, N0 := 63680530658619584675942487058271276735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (236947, 1), (102244909566000624886317443, 1)], hprime := hprime_12612, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360631403003, Q := 2186416377600, lo := 737757, hi := 1475512, k := 10815767068015, N0 := 63670822335712845269552393821257187985, pe := [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (158621, 1), (21865841, 1), (792141809003771159, 1)], hprime := hprime_12613, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360591411111, Q := 2186379336960, lo := 737796, hi := 1475590, k := 10815011303915, N0 := 63668665031128583786952217658997067285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (254027, 1), (29226005912867, 1), (355622417966551, 1)], hprime := hprime_12614, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360391451651, Q := 2186194133760, lo := 737992, hi := 1475980, k := 10811232483415, N0 := 63657879056422503931150488977203791785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2161690649, 1), (20018960359382145210631, 1)], hprime := hprime_12615, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360291471921, Q := 2186101532160, lo := 738089, hi := 1476176, k := 10809343073165, N0 := 63652486411703981226499094717249234035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (1123, 1), (10531, 1), (12583, 1), (15619, 1), (62171, 1), (48196361501, 1)], hprime := hprime_12616, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360211488137, Q := 2186027450880, lo := 738168, hi := 1476332, k := 10807831544965, N0 := 63648172460393731329937724948137786235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2639360251312201174784894254536089, 1)], hprime := hprime_12617, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360151500299, Q := 2185971889920, lo := 738226, hi := 1476450, k := 10806697898815, N0 := 63644937092848708730026549243967982785, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (14851, 1), (28393, 1), (21657671993763170782817, 1)], hprime := hprime_12618, heq := rfl },
  { C := 3380195, D := 1824768, P := 2360051520569, Q := 2185879288320, lo := 738324, hi := 1476645, k := 10804808488565, N0 := 63639544996345413582574307113520753035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (2399017, 1), (2345490247209143212911133, 1)], hprime := hprime_12619, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832698436711, Q := 1697442888960, lo := 7384305, hi := 14768607, k := 838925183915, N0 := 38376519775229351307821991369652147285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17450942924663123, 1), (91192563288097133, 1)], hprime := hprime_12620, heq := rfl },
  { C := 3380195, D := 1824768, P := 2359731585433, Q := 2185582963200, lo := 738637, hi := 1477272, k := 10798762375765, N0 := 63622291822537506270884758258710136235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (2027891647887484635445572920389, 1)], hprime := hprime_12621, heq := rfl },
  { C := 3380195, D := 1824768, P := 2359691593541, Q := 2185545922560, lo := 738677, hi := 1477350, k := 10798006611665, N0 := 63620135340276086124083310290711007535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1453, 1), (49209569, 1), (895031953, 1), (41224330069529, 1)], hprime := hprime_12622, heq := rfl },
  { C := 3380195, D := 1824768, P := 2359491634081, Q := 2185360719360, lo := 738872, hi := 1477742, k := 10794227791165, N0 := 63609353477184212947275222580222692035, pe := [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (229, 1), (5733479923393765549788152869, 1)], hprime := hprime_12623, heq := rfl },
  { C := 3380195, D := 1824768, P := 2359311670567, Q := 2185194036480, lo := 739049, hi := 1478095, k := 10790826852715, N0 := 63599650581608226357156735425331150485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1237771317649, 1), (2130723268577574755111, 1)], hprime := hprime_12624, heq := rfl },
  { C := 3380195, D := 1824768, P := 2359191694891, Q := 2185082914560, lo := 739167, hi := 1478330, k := 10788559560415, N0 := 63593182395718989298310441419200618785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (15156782387, 1), (13383599286278620717789, 1)], hprime := hprime_12625, heq := rfl },
  { C := 3380195, D := 1824768, P := 2359031727323, Q := 2184934752000, lo := 739324, hi := 1478645, k := 10785536504015, N0 := 63584558659534218939901258065233415985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359, 1), (397, 1), (637942361482433581406719717, 1)], hprime := hprime_12626, heq := rfl },
  { C := 3380195, D := 1824768, P := 17724783481, Q := 16416691200, lo := 739336, hi := 1478668, k := 81036724405, N0 := 3589599324986167677174341139019595, pe := [(5, 1), (7, 1), (13, 2), (797, 1), (761435120710731107497227269, 1)], hprime := hprime_12627, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832638448873, Q := 1697387328000, lo := 7394055, hi := 14788107, k := 837791537765, N0 := 38374007530980238031452432092123342235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227327434205030881973000989852927, 1)], hprime := hprime_12628, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358791775971, Q := 2184712508160, lo := 739559, hi := 1479116, k := 10781001919415, N0 := 63571624151687518516685787293297267785, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (8447, 1), (11237579, 1), (233374729417657442897, 1)], hprime := hprime_12629, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358711792187, Q := 2184638426880, lo := 739638, hi := 1479273, k := 10779490391215, N0 := 63567312941453406406120178171722459985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (2029, 1), (668639054738283870495277537, 1)], hprime := hprime_12630, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832618452927, Q := 1697368807680, lo := 7397311, hi := 14794618, k := 837413655715, N0 := 38373170134504374524569217403930651485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (345435031, 1), (2205137095411437003521, 1)], hprime := hprime_12631, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358531828673, Q := 2184471744000, lo := 739815, hi := 1479627, k := 10776089452765, N0 := 63557613252936501025616730974448787235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (129625678183201, 1), (20332429362119088689, 1)], hprime := hprime_12632, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358431848943, Q := 2184379142400, lo := 739913, hi := 1479824, k := 10774200042515, N0 := 63552224856885991889258765718176021485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (732908051, 1), (21539008849, 1), (166943027711861, 1)], hprime := hprime_12633, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358411852997, Q := 2184360622080, lo := 739933, hi := 1479863, k := 10773822160465, N0 := 63551147205086651439847130273396834735, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (2647459, 1), (3081082049, 1), (1080519063020021, 1)], hprime := hprime_12634, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358291877321, Q := 2184249500160, lo := 740051, hi := 1480099, k := 10771554868165, N0 := 63544681486165938388397020850049279035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55529, 1), (47453919413495694524447806321, 1)], hprime := hprime_12635, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358231889483, Q := 2184193939200, lo := 740110, hi := 1480218, k := 10770421222015, N0 := 63541448750054008063041775367514649985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (922494661441, 1), (408044891168861178797, 1)], hprime := hprime_12636, heq := rfl },
  { C := 3380195, D := 1824768, P := 2358011934077, Q := 2183990215680, lo := 740327, hi := 1480651, k := 10766264519465, N0 := 63529596087853138901811453831088747735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2599774884134599, 1), (1013335095436414411, 1)], hprime := hprime_12637, heq := rfl },
  { C := 3380195, D := 1824768, P := 192121167289, Q := 177942589440, lo := 740463, hi := 1480923, k := 877030058485, N0 := 421730032971490556572992910706824715, pe := [(5, 1), (7, 1), (131, 1), (87131227, 1), (26650359607, 1), (39611226182111, 1)], hprime := hprime_12638, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357652007049, Q := 2183656849920, lo := 740682, hi := 1481361, k := 10759462642565, N0 := 63510203207169774693614512171203239035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (31380473, 1), (1951768457165969562405731, 1)], hprime := hprime_12639, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357632011103, Q := 2183638329600, lo := 740702, hi := 1481400, k := 10759084760515, N0 := 63509125911710332156382325610603815485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (202584174904576890082401076925003, 1)], hprime := hprime_12640, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357452047589, Q := 2183471646720, lo := 740879, hi := 1481756, k := 10755683822065, N0 := 63499430663736769989192010662339499535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2928119, 1), (15958277, 1), (56351806539993510743, 1)], hprime := hprime_12641, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357412055697, Q := 2183434606080, lo := 740919, hi := 1481835, k := 10754928057965, N0 := 63497276264693214559747340786468217235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21584063318470859, 1), (121992919226965571, 1)], hprime := hprime_12642, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357392059751, Q := 2183416085760, lo := 740939, hi := 1481874, k := 10754550175915, N0 := 63496199078876817533954984651770259285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (376151174899302849642812621970737, 1)], hprime := hprime_12643, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357352067859, Q := 2183379045120, lo := 740978, hi := 1481953, k := 10753794411815, N0 := 63494044734654784860230229988849709785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1567, 1), (13457, 1), (124861480035379723536408461, 1)], hprime := hprime_12644, heq := rfl },
  { C := 3380195, D := 1824768, P := 2357032132723, Q := 2183082720000, lo := 741294, hi := 1482586, k := 10747748299015, N0 := 63476811296595069607710157796302900985, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (41, 1), (53, 1), (54013, 1), (574237567, 1), (3912896915685481, 1)], hprime := hprime_12645, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356992140831, Q := 2183045679360, lo := 741334, hi := 1482665, k := 10746992534915, N0 := 63474657281302173468304894411086748285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3187, 1), (825906786873484820028505738357, 1)], hprime := hprime_12646, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832518473197, Q := 1697276206080, lo := 7413634, hi := 14827265, k := 835524245465, N0 := 38368983289178863879452931995344029735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (4139, 1), (2783346523, 1), (223120600873986623, 1)], hprime := hprime_12647, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356752189479, Q := 2182823435520, lo := 741571, hi := 1483140, k := 10742457950315, N0 := 63461733957046115211952127081100091285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (941, 1), (1455819993790310878931262419, 1)], hprime := hprime_12648, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356512238127, Q := 2182601191680, lo := 741809, hi := 1483615, k := 10737923365715, N0 := 63448811948506603092877324861931021485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (2109109, 1), (7470002242835639800924613, 1)], hprime := hprime_12649, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356312278667, Q := 2182415988480, lo := 742007, hi := 1484011, k := 10734144545215, N0 := 63438044613118260181846768583386897985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (21943558238521, 1), (146019989555847079, 1)], hprime := hprime_12650, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356252290829, Q := 2182360427520, lo := 742067, hi := 1484130, k := 10733010899065, N0 := 63434814590671706264627326141913542535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2161, 1), (6561769997, 1), (185508852173923423777, 1)], hprime := hprime_12651, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356152311099, Q := 2182267825920, lo := 742166, hi := 1484328, k := 10731121488815, N0 := 63429431402665858921661306115960392785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (25679, 1), (244462034491037650511217559, 1)], hprime := hprime_12652, heq := rfl },
  { C := 3380195, D := 1824768, P := 2356132315153, Q := 2182249305600, lo := 742186, hi := 1484368, k := 10730743606765, N0 := 63428354792475450830928059717245129235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (296473, 1), (43703376800635182132246331, 1)], hprime := hprime_12653, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832458485359, Q := 1697220645120, lo := 7423464, hi := 14846924, k := 834390599315, N0 := 38366471291626603003822991176093522285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15511, 1), (50227, 1), (3658693, 1), (54117617, 1), (10313900087, 1)], hprime := hprime_12654, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355732396233, Q := 2181878899200, lo := 742583, hi := 1485162, k := 10723185965765, N0 := 63406824507420585466460164196215506235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1337326541, 1), (18808532893, 1), (6149041601809, 1)], hprime := hprime_12655, heq := rfl },
  { C := 3380195, D := 1824768, P := 19372135841, Q := 17942468544, lo := 742666, hi := 1485330, k := 88171126589, N0 := 4287845281155308121378953979191491, pe := [(7, 1), (13, 1), (23, 1), (311, 1), (947, 1), (1543981, 1), (2110709, 1), (2134465778659, 1)], hprime := hprime_12656, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355592424611, Q := 2181749256960, lo := 742722, hi := 1485440, k := 10720540791415, N0 := 63399289771090365991485065367829179785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (483907163673607, 1), (15656893602777871, 1)], hprime := hprime_12657, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355532436773, Q := 2181693696000, lo := 742781, hi := 1485560, k := 10719407145265, N0 := 63396060735431221677224096759469014735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157, 1), (741341, 1), (39010254091, 1), (30473683636093, 1)], hprime := hprime_12658, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355432457043, Q := 2181601094400, lo := 742881, hi := 1485758, k := 10717517735015, N0 := 63390679192071057005855533122037848985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (375526075602446947696191067338277, 1)], hprime := hprime_12659, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355292485421, Q := 2181471452160, lo := 743020, hi := 1486037, k := 10714872560665, N0 := 63383145415117485755978950520289346535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (439, 1), (1033, 1), (63691325481872118670604777, 1)], hprime := hprime_12660, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355112521907, Q := 2181304769280, lo := 743199, hi := 1486395, k := 10711471622215, N0 := 63373459788321167217633755444878636985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (1112991629329981, 1), (9797408373273359, 1)], hprime := hprime_12661, heq := rfl },
  { C := 3380195, D := 1824768, P := 2355052534069, Q := 2181249208320, lo := 743259, hi := 1486515, k := 10710337976065, N0 := 63370231410520295972011769391927265535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (479, 1), (9241, 1), (547893880657, 1), (2056063285229, 1)], hprime := hprime_12662, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354932558393, Q := 2181138086400, lo := 743378, hi := 1486754, k := 10708070683765, N0 := 63363774901615405881507415744302820235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55849405596011, 1), (47047355920347196699, 1)], hprime := hprime_12663, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354892566501, Q := 2181101045760, lo := 743418, hi := 1486833, k := 10707314919665, N0 := 63361622805075806192299184812362315535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2169575553917, 1), (19853378015787228557, 1)], hprime := hprime_12664, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354752594879, Q := 2180971403520, lo := 743558, hi := 1487112, k := 10704669745315, N0 := 63354090755000201747599931418561896285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (16481107, 1), (268810558886096948575909, 1)], hprime := hprime_12665, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354712602987, Q := 2180934362880, lo := 743598, hi := 1487192, k := 10703913981215, N0 := 63351938822925170325551446125473589985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (13931, 1), (209298232656789606198695069, 1)], hprime := hprime_12666, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354652615149, Q := 2180878801920, lo := 743657, hi := 1487312, k := 10702780335065, N0 := 63348710993339526637128612202029546535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (110357913695053, 1), (820822091790421157, 1)], hprime := hprime_12667, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354452655689, Q := 2180693598720, lo := 743857, hi := 1487711, k := 10699001514565, N0 := 63337952155287210862684913930849007035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (863, 1), (434778355611437201808685050049, 1)], hprime := hprime_12668, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354412663797, Q := 2180656558080, lo := 743897, hi := 1487790, k := 10698245750465, N0 := 63335800497319793219236004702514364735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (8783, 1), (1431698777, 1), (2346807428864542811, 1)], hprime := hprime_12669, heq := rfl },
  { C := 3380195, D := 1824768, P := 2354352675959, Q := 2180600997120, lo := 743957, hi := 1487910, k := 10697112104315, N0 := 63332573078895570198712534876200817285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20303899423, 1), (234227576017, 1), (552233043049, 1)], hprime := hprime_12670, heq := rfl },
  { C := 3380195, D := 1824768, P := 2353992748931, Q := 2180267631360, lo := 744316, hi := 1488629, k := 10690310227415, N0 := 63313210295228198880749045126267615785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (8093, 1), (133436860301, 1), (187015826671116151, 1)], hprime := hprime_12671, heq := rfl },
  { C := 3380195, D := 1824768, P := 2353932761093, Q := 2180212070400, lo := 744376, hi := 1488749, k := 10689176581265, N0 := 63309983452429964795284685035936762735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2026151, 1), (11378461, 1), (113875317327246292799, 1)], hprime := hprime_12672, heq := rfl },
  { C := 3380195, D := 1824768, P := 2353912765147, Q := 2180193550080, lo := 744396, hi := 1488789, k := 10688798699215, N0 := 63308907856437727685369870076810055985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1667, 1), (3793, 1), (5413, 1), (15497177, 1), (4949581643504669, 1)], hprime := hprime_12673, heq := rfl },
  { C := 3380195, D := 1824768, P := 2353492850281, Q := 2179804623360, lo := 744816, hi := 1489630, k := 10680863176165, N0 := 63286322451229374472375491633752427035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3167, 1), (357282377, 1), (79976968267537482619, 1)], hprime := hprime_12674, heq := rfl },
  { C := 3380195, D := 1824768, P := 2353212907037, Q := 2179545338880, lo := 745097, hi := 1490190, k := 10675572827465, N0 := 63271267752969318188942443867202263735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (10019312603, 1), (20143641843601512939251, 1)], hprime := hprime_12675, heq := rfl },
  { C := 3380195, D := 1824768, P := 2353012947577, Q := 2179360135680, lo := 745297, hi := 1490591, k := 10671794006965, N0 := 63260515493499733100888571150109660235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (39983, 1), (3859412169864581434979789399, 1)], hprime := hprime_12676, heq := rfl },
  { C := 3380195, D := 1824768, P := 2352892971901, Q := 2179249013760, lo := 745418, hi := 1490832, k := 10669526714665, N0 := 63254064576390164093815569223459960535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (138883, 1), (1184881, 1), (1446881, 1), (1957847, 1), (2947541, 1)], hprime := hprime_12677, heq := rfl },
  { C := 3380195, D := 1824768, P := 192084137237, Q := 177908290560, lo := 745592, hi := 1491180, k := 870829358945, N0 := 421567473515257237660834302695735455, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (9277, 1), (701737343, 1), (7490657718659528689, 1)], hprime := hprime_12678, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832258525899, Q := 1697035441920, lo := 7456422, hi := 14912842, k := 830611778815, N0 := 38358098560352229938688936585558102785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (10675384743504552414170059456591, 1)], hprime := hprime_12679, heq := rfl },
  { C := 3380195, D := 1824768, P := 2352613028657, Q := 2178989729280, lo := 745699, hi := 1491394, k := 10664236365965, N0 := 63239013715636700710776586363461093235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (114876691, 1), (174258755761653034875209, 1)], hprime := hprime_12680, heq := rfl },
  { C := 3380195, D := 1824768, P := 2352593032711, Q := 2178971208960, lo := 745719, hi := 1491434, k := 10663858483915, N0 := 63237938722681213913780838746792447285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (397, 1), (22668393079879, 1), (5497982180222881, 1)], hprime := hprime_12681, heq := rfl },
  { C := 3380195, D := 1824768, P := 2352413069197, Q := 2178804526080, lo := 745900, hi := 1491796, k := 10660457545465, N0 := 63228264197243253408718474293905129735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34549, 1), (75890691763417906457669759561, 1)], hprime := hprime_12682, heq := rfl },
  { C := 3380195, D := 1824768, P := 2352253101629, Q := 2178656363520, lo := 746060, hi := 1492118, k := 10657434489065, N0 := 63219665240386768635710967193669152535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (9049, 1), (33521, 1), (31200934534707953230673, 1)], hprime := hprime_12683, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832218534007, Q := 1696998401280, lo := 7463050, hi := 14926098, k := 829856014715, N0 := 38356424123740400837101956093352484485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (167737912642219, 1), (1354632751813350883, 1)], hprime := hprime_12684, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351953162439, Q := 2178378558720, lo := 746362, hi := 1492722, k := 10651766258315, N0 := 63203543772399638913269453753060263285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (84545883999919256403482578442089, 1)], hprime := hprime_12685, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351933166493, Q := 2178360038400, lo := 746382, hi := 1492762, k := 10651388376265, N0 := 63202469080962527272733239807620647735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1013, 1), (5431, 1), (19687, 1), (2644745351, 1), (1307061693257, 1)], hprime := hprime_12686, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351833186763, Q := 2178267436800, lo := 746483, hi := 1492963, k := 10649498966015, N0 := 63197095760830775959351958112799401985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34564771123, 1), (75818671234573468915993, 1)], hprime := hprime_12687, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351633227303, Q := 2178082233600, lo := 746685, hi := 1493366, k := 10645720145515, N0 := 63186349805836307779088334885041070485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (295081, 1), (1445711123, 1), (142838334165113071, 1)], hprime := hprime_12688, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351513251627, Q := 2177971111680, lo := 746806, hi := 1493608, k := 10643452853215, N0 := 63179902671411808916689482651991933985, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (934593916186019, 1), (17411767550261321, 1)], hprime := hprime_12689, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351333288113, Q := 2177804428800, lo := 746987, hi := 1493971, k := 10640051914765, N0 := 63170232586517191624940250448113973235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 2), (8971, 1), (108499, 1), (8434253, 1), (2292982256083, 1)], hprime := hprime_12690, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351293296221, Q := 2177767388160, lo := 747027, hi := 1494052, k := 10639296150665, N0 := 63168083779268957278926932293217436535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (281, 1), (937, 1), (1064179, 1), (219313931, 1), (1039680180533, 1)], hprime := hprime_12691, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351233308383, Q := 2177711827200, lo := 747088, hi := 1494173, k := 10638162504515, N0 := 63164860636923509204556849077061047485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (61, 1), (83, 1), (2384078848946539753866867809, 1)], hprime := hprime_12692, heq := rfl },
  { C := 3380195, D := 1824768, P := 76562197757, Q := 70911892480, lo := 747129, hi := 1494256, k := 346386666665, N0 := 66975023471879077241718240035400535, pe := [(5, 1), (13, 1), (23, 1), (163, 1), (211, 1), (3517, 1), (24408340741, 1), (15173682635833, 1)], hprime := hprime_12693, heq := rfl },
  { C := 3380195, D := 1824768, P := 2351113332707, Q := 2177600705280, lo := 747209, hi := 1494415, k := 10635895212215, N0 := 63158414598929465456556301103026566985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (102231934681, 1), (25618716863169681766219, 1)], hprime := hprime_12694, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350693417841, Q := 2177211778560, lo := 747633, hi := 1495264, k := 10627959689165, N0 := 63135856056267262546320377005828010035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (659, 1), (13751, 1), (64730965619, 1), (9940556174671, 1)], hprime := hprime_12695, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350633430003, Q := 2177156217600, lo := 747694, hi := 1495385, k := 10626826043015, N0 := 63132633736244655807749021983932612985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (12260837, 1), (48422993, 1), (4252224020890067, 1)], hprime := hprime_12696, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350513454327, Q := 2177045095680, lo := 747816, hi := 1495628, k := 10624558750715, N0 := 63126189342896294731345930398420116485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2617714673145191570862364934622439, 1)], hprime := hprime_12697, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350433470543, Q := 2176971014400, lo := 747896, hi := 1495790, k := 10623047222515, N0 := 63121893263402463199476920051247561485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (4519, 1), (3887443951736700227911897669, 1)], hprime := hprime_12698, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350213515137, Q := 2176767290880, lo := 748119, hi := 1496235, k := 10618890519965, N0 := 63110079798590364377985975774595611235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (631, 1), (1621, 1), (111121, 1), (2246574641, 1), (539421800921, 1)], hprime := hprime_12699, heq := rfl },
  { C := 3380195, D := 1824768, P := 192065622211, Q := 177891141120, lo := 748184, hi := 1496364, k := 867729009175, N0 := 421486205538143414279951656019957225, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (1423, 1), (1794852333594734903152843943, 1)], hprime := hprime_12700, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350093539461, Q := 2176656168960, lo := 748241, hi := 1496479, k := 10616623227665, N0 := 63103636556493981171701103661048503535, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (491, 1), (569, 1), (202715263, 1), (114652061387586739, 1)], hprime := hprime_12701, heq := rfl },
  { C := 3380195, D := 1824768, P := 1832098558331, Q := 1696887279360, lo := 7483006, hi := 14966010, k := 827588722415, N0 := 38351401033191004555220675468538560785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3919, 1), (6581, 1), (61663307177516783508576881, 1)], hprime := hprime_12702, heq := rfl },
  { C := 3380195, D := 1824768, P := 2350033551623, Q := 2176600608000, lo := 748302, hi := 1496600, k := 10615489581515, N0 := 63100415058794215768928476833414098485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6199, 1), (426167051, 1), (990474830727810221411, 1)], hprime := hprime_12703, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349953567839, Q := 2176526526720, lo := 748383, hi := 1496762, k := 10613978053315, N0 := 63096119856444748328578109893453268285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1439, 1), (106956127731819221143143500993, 1)], hprime := hprime_12704, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349653628649, Q := 2176248721920, lo := 748687, hi := 1497371, k := 10608309822565, N0 := 63080014149645410875612220176180059035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (883, 1), (48413, 1), (51673, 1), (28882466873728525247, 1)], hprime := hprime_12705, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349613636757, Q := 2176211681280, lo := 748728, hi := 1497452, k := 10607554058465, N0 := 63077866877399813689756527983904040735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (804331852641841, 1), (191295847544531237, 1)], hprime := hprime_12706, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349593640811, Q := 2176193160960, lo := 748748, hi := 1497493, k := 10607176176415, N0 := 63076793254982395785758660691003714785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (383, 1), (2243, 1), (2971, 1), (4817, 1), (14461, 1), (41677529041481, 1)], hprime := hprime_12707, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349553648919, Q := 2176156120320, lo := 748788, hi := 1497574, k := 10606420412315, N0 := 63074646037558321355622883711678429285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (193, 1), (1936030553006736667692046291009, 1)], hprime := hprime_12708, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349413677297, Q := 2176026478080, lo := 748931, hi := 1497858, k := 10603775237965, N0 := 63067131064387055317677219152031277235, pe := [(5, 1), (7, 2), (13, 1), (53, 3), (61, 1), (2180400107766832031678156123, 1)], hprime := hprime_12709, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349313697567, Q := 2175933876480, lo := 749032, hi := 1498061, k := 10601885827715, N0 := 63061763500515193354887034817036975485, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (15473627600615687246855129530231, 1)], hprime := hprime_12710, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349293701621, Q := 2175915356160, lo := 749053, hi := 1498102, k := 10601507945665, N0 := 63060690015151582340188955556513481535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15288754433, 1), (171040653488759938923973, 1)], hprime := hprime_12711, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349193721891, Q := 2175822754560, lo := 749154, hi := 1498305, k := 10599618535415, N0 := 63055322725387334155998347286272843785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (33926736113, 1), (77071250530879485770243, 1)], hprime := hprime_12712, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349133734053, Q := 2175767193600, lo := 749215, hi := 1498427, k := 10598484889265, N0 := 63052102461171830756923812750029926735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (262079, 1), (705169, 1), (2021104790213491036877, 1)], hprime := hprime_12713, heq := rfl },
  { C := 3380195, D := 1824768, P := 2349113738107, Q := 2175748673280, lo := 749236, hi := 1498468, k := 10598107007215, N0 := 63051029058040503875805606308932531985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (733, 1), (1522321974317, 1), (3390910869755089, 1)], hprime := hprime_12714, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348993762431, Q := 2175637551360, lo := 749358, hi := 1498712, k := 10595839714915, N0 := 63044588831127872234116070907675728285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (172519873, 1), (48415368577, 1), (196976438611, 1)], hprime := hprime_12715, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348833794863, Q := 2175489388800, lo := 749520, hi := 1499038, k := 10592816658515, N0 := 63036002373578575765249232360206829485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (303112813, 1), (210335823049568108982083, 1)], hprime := hprime_12716, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348693823241, Q := 2175359746560, lo := 749663, hi := 1499323, k := 10590171484165, N0 := 63028489702911265467540006744490455035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (307, 1), (661, 1), (1902671, 1), (92330011, 1), (3858776387353, 1)], hprime := hprime_12717, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348593843511, Q := 2175267144960, lo := 749765, hi := 1499527, k := 10588282073915, N0 := 63023123783685086176347278798018137285, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (29, 1), (53, 1), (16301, 1), (330838316009, 1), (57821155924871, 1)], hprime := hprime_12718, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348453871889, Q := 2175137502720, lo := 749907, hi := 1499812, k := 10585636899565, N0 := 63015611880519094458716866163612022035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1187, 1), (3467, 1), (34369, 1), (18475212174007077565409, 1)], hprime := hprime_12719, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348213920537, Q := 2174915258880, lo := 750152, hi := 1500301, k := 10581102314965, N0 := 63002735373843469587171690693551176235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (140319019069, 1), (18618967731449832447581, 1)], hprime := hprime_12720, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348153932699, Q := 2174859697920, lo := 750213, hi := 1500424, k := 10579968668815, N0 := 62999516452755273703235078874601212785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4494058900527029, 1), (83044935034366153, 1)], hprime := hprime_12721, heq := rfl },
  { C := 3380195, D := 1824768, P := 2348033957023, Q := 2174748576000, lo := 750336, hi := 1500669, k := 10577701376515, N0 := 62993078857275734336101473694979583485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1979, 1), (31319089694993, 1), (42145445065971437, 1)], hprime := hprime_12722, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347993965131, Q := 2174711535360, lo := 750377, hi := 1500750, k := 10576945612415, N0 := 62990933065211251554683492252373350785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (227, 1), (29873, 1), (6718303, 1), (13769339, 1), (62149637111, 1)], hprime := hprime_12723, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347853993509, Q := 2174581893120, lo := 750520, hi := 1501036, k := 10574300438065, N0 := 62983423080798556287250112071242883535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1429773185957, 1), (12097479610338760087, 1)], hprime := hprime_12724, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347634038103, Q := 2174378169600, lo := 750744, hi := 1501486, k := 10570143735515, N0 := 62971622581276589193519115657439240485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (3779, 1), (31177, 1), (58479976945520284676927, 1)], hprime := hprime_12725, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347614042157, Q := 2174359649280, lo := 750765, hi := 1501527, k := 10569765853465, N0 := 62970549863414296758899849378226005735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (701, 1), (757481, 1), (158634908966341581644999, 1)], hprime := hprime_12726, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347554054319, Q := 2174304088320, lo := 750826, hi := 1501649, k := 10568632207315, N0 := 62967331764648942210761965753537034285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (137427745920641099579344513141061, 1)], hprime := hprime_12727, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347514062427, Q := 2174267047680, lo := 750867, hi := 1501731, k := 10567876443215, N0 := 62965186411156641475103306014536663985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (1860721, 1), (391502110789, 1), (882601925771, 1)], hprime := hprime_12728, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347434078643, Q := 2174192966400, lo := 750949, hi := 1501895, k := 10566364915015, N0 := 62960895813815085515225816962437388985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (544897, 1), (182838367, 1), (903657554881639009, 1)], hprime := hprime_12729, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347334098913, Q := 2174100364800, lo := 751051, hi := 1502100, k := 10564475504765, N0 := 62955532772718850899328637695878543235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (11778268637, 1), (5154620852545560148079, 1)], hprime := hprime_12730, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347214123237, Q := 2173989242880, lo := 751174, hi := 1502345, k := 10562208212465, N0 := 62949097424921744516711556247236958735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1249, 1), (95401, 1), (2163533539, 1), (10125657745485199, 1)], hprime := hprime_12731, heq := rfl },
  { C := 3380195, D := 1824768, P := 2347014163777, Q := 2173804039680, lo := 751379, hi := 1502755, k := 10558429391965, N0 := 62938372576213537288615290005510755235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (2619433301, 1), (27244231601, 1), (232941400577, 1)], hprime := hprime_12732, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346954175939, Q := 2173748478720, lo := 751440, hi := 1502878, k := 10557295745815, N0 := 62935155299771024076276134575082775785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1637, 1), (129097, 1), (28284973, 1), (436601721645147547, 1)], hprime := hprime_12733, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346854196209, Q := 2173655877120, lo := 751543, hi := 1503083, k := 10555406335565, N0 := 62929793355105244574777259567538586035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (11971, 1), (816763, 1), (51275904331, 1), (179486267567, 1)], hprime := hprime_12734, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346794208371, Q := 2173600316160, lo := 751604, hi := 1503206, k := 10554272689415, N0 := 62926576297948822385317764988913537785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (172423, 1), (8995309907, 1), (88548642726197501, 1)], hprime := hprime_12735, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346734220533, Q := 2173544755200, lo := 751666, hi := 1503329, k := 10553139043265, N0 := 62923359323024684329438143229714588735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (62011, 1), (169943, 1), (247601127922286829626393, 1)], hprime := hprime_12736, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346654236749, Q := 2173470673920, lo := 751748, hi := 1503493, k := 10551627515065, N0 := 62919070151042720018278449714334366535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (659, 1), (59092833137957399287180240453, 1)], hprime := hprime_12737, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346354297559, Q := 2173192869120, lo := 752056, hi := 1504109, k := 10545959284315, N0 := 62902987058121519299777585339238437285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (6871504597, 1), (6223036188544804328327, 1)], hprime := hprime_12738, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346254317829, Q := 2173100267520, lo := 752159, hi := 1504314, k := 10544069874065, N0 := 62897626483993808691276590655462567535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (859, 1), (69191, 1), (528720472866899325480067, 1)], hprime := hprime_12739, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346114346207, Q := 2172970625280, lo := 752302, hi := 1504602, k := 10541424699715, N0 := 62890122063965673129414604588831479485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1487, 1), (71902970826233, 1), (155359464599837, 1)], hprime := hprime_12740, heq := rfl },
  { C := 3380195, D := 1824768, P := 2346054358369, Q := 2172915064320, lo := 752364, hi := 1504725, k := 10540291053565, N0 := 62886906021007421920773541449794988035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (372541725784232824387746461596487, 1)], hprime := hprime_12741, heq := rfl },
  { C := 3380195, D := 1824768, P := 2345814407017, Q := 2172692820480, lo := 752611, hi := 1505219, k := 10535756468965, N0 := 62874042671497258422008017087910014235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7665693053, 1), (340120409925516515671213, 1)], hprime := hprime_12742, heq := rfl },
  { C := 3380195, D := 1824768, P := 2345654439449, Q := 2172544657920, lo := 752776, hi := 1505548, k := 10532733412565, N0 := 62865467836110786165763203685996469035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (924595328403511, 1), (4786939029967771, 1)], hprime := hprime_12743, heq := rfl },
  { C := 3380195, D := 1824768, P := 2345514467827, Q := 2172415015680, lo := 752920, hi := 1505837, k := 10530088238215, N0 := 62857965334835947054098250072641028985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (347, 1), (84402162001734364886772197633, 1)], hprime := hprime_12744, heq := rfl },
  { C := 3380195, D := 1824768, P := 2345414488097, Q := 2172322414080, lo := 753023, hi := 1506043, k := 10528198827965, N0 := 62852606679461532895794287842140807235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4567, 1), (172969, 1), (7023118681, 1), (36137939094931, 1)], hprime := hprime_12745, heq := rfl },
  { C := 3380195, D := 1824768, P := 2345394492151, Q := 2172303893760, lo := 753043, hi := 1506084, k := 10527820945915, N0 := 62851534975797411441993453002516129285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12619, 1), (206539766636786480877845368661, 1)], hprime := hprime_12746, heq := rfl },
  { C := 3380195, D := 1824768, P := 2345234524583, Q := 2172155731200, lo := 753208, hi := 1506414, k := 10524797889515, N0 := 62842961675413576345906265563223102485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (79330961504159, 1), (32849340893519808521, 1)], hprime := hprime_12747, heq := rfl },
  { C := 3380195, D := 1824768, P := 192028592159, Q := 177856842240, lo := 753423, hi := 1506843, k := 861528309635, N0 := 421323693085921439668579677327933565, pe := [(5, 1), (7, 1), (48180241, 1), (249849721641178554425353199, 1)], hprime := hprime_12748, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344994573231, Q := 2171933487360, lo := 753456, hi := 1506909, k := 10520263304915, N0 := 62830102821268278816173788663298218285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2683, 1), (23167, 1), (191664221921, 1), (218700100402739, 1)], hprime := hprime_12749, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344934585393, Q := 2171877926400, lo := 753518, hi := 1507033, k := 10519129658765, N0 := 62826888313312664767690351486882245235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (499, 1), (1709, 1), (4101059764799, 1), (106419579269503, 1)], hprime := hprime_12750, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344914589447, Q := 2171859406080, lo := 753538, hi := 1507074, k := 10518751776715, N0 := 62825816828934634336769177499060498485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6977852932664903, 1), (373361098476898513, 1)], hprime := hprime_12751, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344814609717, Q := 2171766804480, lo := 753642, hi := 1507280, k := 10516862366465, N0 := 62820459544098289071463095592328596735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3449, 1), (755302023845923470760101511661, 1)], hprime := hprime_12752, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344794613771, Q := 2171748284160, lo := 753662, hi := 1507322, k := 10516484484415, N0 := 62819388114541781396261836817457582785, pe := [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (8219, 1), (223045454593262208649583141, 1)], hprime := hprime_12753, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344634646203, Q := 2171600121600, lo := 753828, hi := 1507652, k := 10513461428015, N0 := 62810817007018856528971257896193867985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (2287, 1), (244669, 1), (5344214852392021825903, 1)], hprime := hprime_12754, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344514670527, Q := 2171488999680, lo := 753952, hi := 1507900, k := 10511194135715, N0 := 62804389060127322168542730195901211485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (31, 1), (53, 1), (2339, 1), (156619, 1), (101429854932389861869, 1)], hprime := hprime_12755, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344254723229, Q := 2171248235520, lo := 754221, hi := 1508438, k := 10506281669065, N0 := 62790462970272007776182508311836372535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35141, 1), (74095580186709464122073011849, 1)], hprime := hprime_12756, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344194735391, Q := 2171192674560, lo := 754283, hi := 1508562, k := 10505148022915, N0 := 62787249476514564708517502575008956285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (176774629, 1), (14728694615398086398876771, 1)], hprime := hprime_12757, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344154743499, Q := 2171155633920, lo := 754324, hi := 1508645, k := 10504392258815, N0 := 62785107193027538293174094761249622785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (134699, 1), (56046643, 1), (14994347143912181869, 1)], hprime := hprime_12758, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344134747553, Q := 2171137113600, lo := 754345, hi := 1508687, k := 10504014376765, N0 := 62784036064989405774432369657607639235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (212633, 1), (991951117, 1), (649661942310593071, 1)], hprime := hprime_12759, heq := rfl },
  { C := 3380195, D := 1824768, P := 2344094755661, Q := 2171100072960, lo := 754386, hi := 1508769, k := 10503258612665, N0 := 62781893836323902114808877056799038535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (971, 1), (34939, 1), (10962747347371339587209123, 1)], hprime := hprime_12760, heq := rfl },
  { C := 3380195, D := 1824768, P := 2343834808363, Q := 2170859308800, lo := 754655, hi := 1509308, k := 10498346146015, N0 := 62767970240847873107704797361992541985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2251, 1), (23333, 1), (2915115866167997295449549, 1)], hprime := hprime_12761, heq := rfl },
  { C := 3380195, D := 1824768, P := 2343354905659, Q := 2170414821120, lo := 755153, hi := 1510304, k := 10489276976815, N0 := 62742269198300195787094068299165544785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (665102953, 1), (977258383, 1), (4002899393162141, 1)], hprime := hprime_12762, heq := rfl },
  { C := 3380195, D := 1824768, P := 57432374789, Q := 53193853440, lo := 755358, hi := 1510712, k := 257008099985, N0 := 37687526410102450482037547962703215, pe := [(5, 1), (7, 2), (13, 1), (59, 1), (61, 1), (733, 1), (90611273, 1), (49501703437044029, 1)], hprime := hprime_12763, heq := rfl },
  { C := 3380195, D := 1824768, P := 2343134950253, Q := 2170211097600, lo := 755382, hi := 1510761, k := 10485120274265, N0 := 62730491312656365427828097227539181735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7025775287, 1), (370251790645181220123947, 1)], hprime := hprime_12764, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342954986739, Q := 2170044414720, lo := 755569, hi := 1511135, k := 10481719335815, N0 := 62720855683088800106045576363196785785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (108929, 1), (7658089, 1), (3117889952180116909739, 1)], hprime := hprime_12765, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342934990793, Q := 2170025894400, lo := 755590, hi := 1511176, k := 10481341453765, N0 := 62719785103265895144503003389062130235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26227, 1), (7872367, 1), (434832427, 1), (349030461181, 1)], hprime := hprime_12766, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342835011063, Q := 2169933292800, lo := 755694, hi := 1511384, k := 10479452043515, N0 := 62714432341205177226089926550765684485, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (107, 1), (109, 1), (13711, 1), (391733, 1), (121036552279847917, 1)], hprime := hprime_12767, heq := rfl },
  { C := 3380195, D := 1824768, P := 1831658647519, Q := 1696479832320, lo := 7557123, hi := 15114244, k := 819275317315, N0 := 38332985848681386315278294109025124285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3464429, 1), (65547431325151280824181053, 1)], hprime := hprime_12768, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342755027279, Q := 2169859211520, lo := 755777, hi := 1511551, k := 10477940515315, N0 := 62710150296021171158519210718980726285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (1330867, 1), (983372483473847614246871, 1)], hprime := hprime_12769, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342715035387, Q := 2169822170880, lo := 755818, hi := 1511634, k := 10477184751215, N0 := 62708009328250690880453768016038979985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2716424411934161, 1), (957278099509501499, 1)], hprime := hprime_12770, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342695039441, Q := 2169803650560, lo := 755839, hi := 1511675, k := 10476806869165, N0 := 62706938858070831430351025467805790035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (626236585614583, 1), (9724382276196149, 1)], hprime := hprime_12771, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342455088089, Q := 2169581406720, lo := 756089, hi := 1512175, k := 10472272284565, N0 := 62694093928592313853477012657367037035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4840049, 1), (508506122459, 1), (1056314932813499, 1)], hprime := hprime_12772, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342395100251, Q := 2169525845760, lo := 756152, hi := 1512300, k := 10471138638415, N0 := 62690882901803394793208191503322596785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (9884651712730018281098915526493, 1)], hprime := hprime_12773, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342335112413, Q := 2169470284800, lo := 756214, hi := 1512425, k := 10470004992265, N0 := 62687671957246759866519243168704255735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2599530249108304369335237120825389, 1)], hprime := hprime_12774, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342235132683, Q := 2169377683200, lo := 756318, hi := 1512634, k := 10468115582015, N0 := 62682320565724110841104046654176129985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4276383176939, 1), (31990983110800975979, 1)], hprime := hprime_12775, heq := rfl },
  { C := 3380195, D := 1824768, P := 2342115157007, Q := 2169266561280, lo := 756443, hi := 1512884, k := 10465848289715, N0 := 62675899197415307167065344507971409485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (29202719738246420903146833644951, 1)], hprime := hprime_12776, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341915197547, Q := 2169081358080, lo := 756652, hi := 1513301, k := 10462069469215, N0 := 62665197647854271119933043770306645985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27242736749, 1), (95386829493406673673511, 1)], hprime := hprime_12777, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341695242141, Q := 2168877634560, lo := 756882, hi := 1513760, k := 10457912766665, N0 := 62653426998651444515695880808177012535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2598110180329730230798087530921709, 1)], hprime := hprime_12778, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341635254303, Q := 2168822073600, lo := 756944, hi := 1513886, k := 10456779120515, N0 := 62650217013471457814105448700196495485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1861, 1), (48138321421064648565216136031, 1)], hprime := hprime_12779, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341555270519, Q := 2168747992320, lo := 757028, hi := 1514053, k := 10455267592315, N0 := 62645937161148361975331341386440849285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (866750473, 1), (2310849068919967453439, 1)], hprime := hprime_12780, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341495282681, Q := 2168692431360, lo := 757091, hi := 1514178, k := 10454133946165, N0 := 62642727367843704918760612523787897035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (257, 1), (67836588629859824639722869413, 1)], hprime := hprime_12781, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341455290789, Q := 2168655390720, lo := 757132, hi := 1514262, k := 10453378182065, N0 := 62640587551325202510813389292811539535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (2713531, 1), (1373412484440565358263687, 1)], hprime := hprime_12782, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341435294843, Q := 2168636870400, lo := 757153, hi := 1514304, k := 10453000300015, N0 := 62639517656771331995769756480561043985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2412531089, 1), (153811986095500529914093, 1)], hprime := hprime_12783, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341395302951, Q := 2168599829760, lo := 757195, hi := 1514387, k := 10452244535915, N0 := 62637377895074352343542448462535419285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (147443223736709, 1), (765938057470031437, 1)], hprime := hprime_12784, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341335315113, Q := 2168544268800, lo := 757258, hi := 1514513, k := 10451110889765, N0 := 62634168321055786309851380451685398235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (66103, 1), (81083, 1), (1368591583, 1), (354078213575267, 1)], hprime := hprime_12785, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341195343491, Q := 2168414626560, lo := 757404, hi := 1514806, k := 10448465715415, N0 := 62626679634804681639605060501914623785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (331, 1), (631, 1), (114074420047117191321614891, 1)], hprime := hprime_12786, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341135355653, Q := 2168359065600, lo := 757467, hi := 1514931, k := 10447332069265, N0 := 62623470334893729384513568555818266735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (218774197, 1), (20221606954571767670851, 1)], hprime := hprime_12787, heq := rfl },
  { C := 3380195, D := 1824768, P := 2341015379977, Q := 2168247943680, lo := 757593, hi := 1515182, k := 10445064776965, N0 := 62617051981768677275070203121903850235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (207978495672257, 1), (1783564740997054111, 1)], hprime := hprime_12788, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340915400247, Q := 2168155342080, lo := 757697, hi := 1515392, k := 10443175366715, N0 := 62611703605429779814250343319666028485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2596379996078365325077766673011239, 1)], hprime := hprime_12789, heq := rfl },
  { C := 3380195, D := 1824768, P := 1831538671843, Q := 1696368710400, lo := 7577599, hi := 15155195, k := 817008025015, N0 := 38327964293134627193554639446831718985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (227, 1), (398591, 1), (116331732023578825081577, 1)], hprime := hprime_12790, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340835416463, Q := 2168081260800, lo := 757781, hi := 1515559, k := 10441663838515, N0 := 62607425068823230112754201116727969485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1447, 1), (2789, 1), (13063, 1), (15058159, 1), (3270444062156749, 1)], hprime := hprime_12791, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340735436733, Q := 2167988659200, lo := 757886, hi := 1515769, k := 10439774428265, N0 := 62602077103645753319833705411620643735, pe := [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (157, 1), (27241, 1), (230006117954553859808423, 1)], hprime := hprime_12792, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340555473219, Q := 2167821976320, lo := 758075, hi := 1516146, k := 10436373489815, N0 := 62592451341952284027635922878410151785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (105983, 1), (185737, 1), (1772989, 1), (74369355480604361, 1)], hprime := hprime_12793, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340415501597, Q := 2167692334080, lo := 758221, hi := 1516440, k := 10433728315465, N0 := 62584965150080464742645745117897719735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (9202861, 1), (67407162671, 1), (8958534249557, 1)], hprime := hprime_12794, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340355513759, Q := 2167636773120, lo := 758284, hi := 1516566, k := 10432594669315, N0 := 62581756919189206224092599824340652285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (992851253, 1), (38626188893, 1), (67669728942671, 1)], hprime := hprime_12795, heq := rfl },
  { C := 3380195, D := 1824768, P := 2340195546191, Q := 2167488610560, lo := 758452, hi := 1516902, k := 10429571612915, N0 := 62573202038837017049896923936493846285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2594783414424093595268377521728959, 1)], hprime := hprime_12796, heq := rfl },
  { C := 3380195, D := 1824768, P := 2339955594839, Q := 2167266366720, lo := 758704, hi := 1517406, k := 10425037028315, N0 := 62560370814739188403001714363738293285, pe := [(5, 1), (7, 1), (13, 2), (19, 2), (53, 1), (67, 1), (571, 1), (1873, 1), (7714589209344833499883, 1)], hprime := hprime_12797, heq := rfl },
  { C := 3380195, D := 1824768, P := 2339815623217, Q := 2167136724480, lo := 758852, hi := 1517700, k := 10422391853965, N0 := 62552886541620665568208569056501509235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (1657, 1), (4231, 1), (14411, 1), (33587, 1), (111642330827873, 1)], hprime := hprime_12798, heq := rfl },
  { C := 3380195, D := 1824768, P := 2339595667811, Q := 2166933000960, lo := 759083, hi := 1518163, k := 10418235151415, N0 := 62541126445560969440055084587387939785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (42881358351709, 1), (1406505527625913357, 1)], hprime := hprime_12799, heq := rfl }]
