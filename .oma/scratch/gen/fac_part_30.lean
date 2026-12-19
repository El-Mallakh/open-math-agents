-- fac_part_30.lean (t387): gap-table entries 12000..12399 (400 entries).
-- hprime_12000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_12000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (37875713, 1), (73883544595384334722601593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP37875713
  · exact FacP26.primeP73883544595384334722601593

private theorem hprime_12001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (354083447, 1), (7902938857630442294294147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP354083447
  · exact FacP26.primeP7902938857630442294294147

private theorem hprime_12002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (3416891, 1), (121356121, 1), (8318221608120659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP7.primeP3416891
  · exact FacP10.primeP121356121
  · exact FacP19.primeP8318221608120659

private theorem hprime_12003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (1693, 1), (12421214736893416410109343231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1693
  · exact FacP27.primeP12421214736893416410109343231

private theorem hprime_12004 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (3227314933, 1), (230576454007, 1), (651069558493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP3227314933
  · exact FacP14.primeP230576454007
  · exact FacP15.primeP651069558493

private theorem hprime_12005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (1553, 1), (2593, 1), (97441, 1), (1908631, 1), (12920944336789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1553
  · exact FacP0.primeP2593
  · exact FacP3.primeP97441
  · exact FacP6.primeP1908631
  · exact FacP16.primeP12920944336789

private theorem hprime_12006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (69032251, 1), (40508111437761260086866739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP69032251
  · exact FacP26.primeP40508111437761260086866739

private theorem hprime_12007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (721321, 1), (24934303, 1), (155454707156494502353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP721321
  · exact FacP8.primeP24934303
  · exact FacP23.primeP155454707156494502353

private theorem hprime_12008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (8338751, 1), (4970931367, 1), (44683834740179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP7.primeP8338751
  · exact FacP12.primeP4970931367
  · exact FacP17.primeP44683834740179

private theorem hprime_12009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (347, 1), (3613, 1), (4451, 1), (1096559, 1), (2837000854963481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP3613
  · exact FacP0.primeP4451
  · exact FacP6.primeP1096559
  · exact FacP19.primeP2837000854963481

private theorem hprime_12010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (79035259, 1), (35362030470845242879053301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP79035259
  · exact FacP26.primeP35362030470845242879053301

private theorem hprime_12011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (41641, 1), (2314174045548961788604251551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP41641
  · exact FacP27.primeP2314174045548961788604251551

private theorem hprime_12012 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (23, 1), (7367993138325703329950702520649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP7367993138325703329950702520649

private theorem hprime_12013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (109, 1), (41171903, 1), (9292383026606861383451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP109
  · exact FacP9.primeP41171903
  · exact FacP24.primeP9292383026606861383451

private theorem hprime_12014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1453, 1), (8397387286353857489174286023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1453
  · exact FacP27.primeP8397387286353857489174286023

private theorem hprime_12015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2793696845604068185298136058291709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2793696845604068185298136058291709

private theorem hprime_12016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (229, 1), (61923587758438103687074286743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP229
  · exact FacP28.primeP61923587758438103687074286743

private theorem hprime_12017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (1102829370602355190330726136623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP1102829370602355190330726136623

private theorem hprime_12018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (89, 1), (419, 1), (23831, 1), (19764414274431377323369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP419
  · exact FacP1.primeP23831
  · exact FacP24.primeP19764414274431377323369

private theorem hprime_12019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41678428191722661241970159246117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP41678428191722661241970159246117

private theorem hprime_12020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1447, 1), (803059, 1), (423948589, 1), (5668073757139697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1447
  · exact FacP5.primeP803059
  · exact FacP11.primeP423948589
  · exact FacP19.primeP5668073757139697

private theorem hprime_12021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (16831, 1), (77003, 1), (837309187985731447331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP16831
  · exact FacP3.primeP77003
  · exact FacP23.primeP837309187985731447331

private theorem hprime_12022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (1476440351226171396918653453899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1476440351226171396918653453899

private theorem hprime_12023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (241, 1), (311, 1), (855838074029, 1), (1892264945336317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP311
  · exact FacP15.primeP855838074029
  · exact FacP19.primeP1892264945336317

private theorem hprime_12024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (2579, 1), (424019, 1), (4566616811173758498721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP2579
  · exact FacP5.primeP424019
  · exact FacP24.primeP4566616811173758498721

private theorem hprime_12025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (331, 1), (353, 1), (2447, 1), (214940801, 1), (6488853970307747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP353
  · exact FacP0.primeP2447
  · exact FacP10.primeP214940801
  · exact FacP19.primeP6488853970307747

private theorem hprime_12026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (3063445564758052656624613696969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP29.primeP3063445564758052656624613696969

private theorem hprime_12027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3229, 1), (18545533793587, 1), (6656805515498599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3229
  · exact FacP17.primeP18545533793587
  · exact FacP19.primeP6656805515498599

private theorem hprime_12028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2676539, 1), (9225971649426403903253927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP6.primeP2676539
  · exact FacP26.primeP9225971649426403903253927

private theorem hprime_12029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (619, 1), (6378978103, 1), (4231054764857040311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP619
  · exact FacP12.primeP6378978103
  · exact FacP21.primeP4231054764857040311

private theorem hprime_12030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (43624394189, 1), (9134684180395301343743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP43624394189
  · exact FacP24.primeP9134684180395301343743

private theorem hprime_12031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3463, 1), (292975041419, 1), (2749218370281103537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3463
  · exact FacP15.primeP292975041419
  · exact FacP21.primeP2749218370281103537

private theorem hprime_12032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1249, 1), (20870450339971584253271851163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP1249
  · exact FacP27.primeP20870450339971584253271851163

private theorem hprime_12033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (241, 1), (397, 1), (198829, 1), (4783721, 1), (408416029320191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP397
  · exact FacP4.primeP198829
  · exact FacP7.primeP4783721
  · exact FacP18.primeP408416029320191

private theorem hprime_12034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (1814364403493, 1), (690190336751092049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP16.primeP1814364403493
  · exact FacP21.primeP690190336751092049

private theorem hprime_12035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (13736453352533020470331474486553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP13736453352533020470331474486553

private theorem hprime_12036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (593, 1), (71161, 1), (209953, 1), (7676077286903058491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP3.primeP71161
  · exact FacP4.primeP209953
  · exact FacP22.primeP7676077286903058491

private theorem hprime_12037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13903, 1), (28454932389157, 1), (1006830623036897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13903
  · exact FacP17.primeP28454932389157
  · exact FacP18.primeP1006830623036897

private theorem hprime_12038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (45893, 1), (60751886626542137910104076773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP45893
  · exact FacP28.primeP60751886626542137910104076773

private theorem hprime_12039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 2), (659, 1), (953, 1), (1264573, 1), (7640047, 1), (9643257551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP0.primeP953
  · exact FacP6.primeP1264573
  · exact FacP7.primeP7640047
  · exact FacP13.primeP9643257551

private theorem hprime_12040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (5591, 1), (61583, 1), (6310826888492623128791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP0.primeP5591
  · exact FacP2.primeP61583
  · exact FacP24.primeP6310826888492623128791

private theorem hprime_12041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (31333, 1), (385001, 1), (651869, 1), (512992390205237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP2.primeP31333
  · exact FacP4.primeP385001
  · exact FacP5.primeP651869
  · exact FacP18.primeP512992390205237

private theorem hprime_12042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (43051, 1), (853739, 1), (80335657, 1), (7932434489597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP43051
  · exact FacP5.primeP853739
  · exact FacP9.primeP80335657
  · exact FacP16.primeP7932434489597

private theorem hprime_12043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (74772487, 1), (240139803535866137102873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP9.primeP74772487
  · exact FacP25.primeP240139803535866137102873

private theorem hprime_12044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (943421, 1), (116649149, 1), (377889672233222473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP943421
  · exact FacP10.primeP116649149
  · exact FacP21.primeP377889672233222473

private theorem hprime_12045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4591, 1), (358867549, 1), (1690911962335040930851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4591
  · exact FacP10.primeP358867549
  · exact FacP23.primeP1690911962335040930851

private theorem hprime_12046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (10607, 1), (259397, 1), (3363531407724431566291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP10607
  · exact FacP4.primeP259397
  · exact FacP24.primeP3363531407724431566291

private theorem hprime_12047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (1869929, 1), (21495286231, 1), (64227725648459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP6.primeP1869929
  · exact FacP13.primeP21495286231
  · exact FacP17.primeP64227725648459

private theorem hprime_12048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (5779, 1), (1122868562143, 1), (2733979489289641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP5779
  · exact FacP15.primeP1122868562143
  · exact FacP19.primeP2733979489289641

private theorem hprime_12049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4231, 1), (10790440855547944293752895829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP4231
  · exact FacP27.primeP10790440855547944293752895829

private theorem hprime_12050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (6197, 1), (72607919, 1), (22024780409867789173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP6197
  · exact FacP9.primeP72607919
  · exact FacP22.primeP22024780409867789173

private theorem hprime_12051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (857, 1), (6949, 1), (3515720083906687615781531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP0.primeP6949
  · exact FacP25.primeP3515720083906687615781531

private theorem hprime_12052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (1949, 1), (2129, 1), (101044369, 1), (22210343375493809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1949
  · exact FacP0.primeP2129
  · exact FacP9.primeP101044369
  · exact FacP20.primeP22210343375493809

private theorem hprime_12053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1663, 1), (2753, 1), (2608329137, 1), (587252080443779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP1663
  · exact FacP0.primeP2753
  · exact FacP12.primeP2608329137
  · exact FacP18.primeP587252080443779

private theorem hprime_12054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9221, 1), (13186870483, 1), (22895062387440599723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9221
  · exact FacP13.primeP13186870483
  · exact FacP22.primeP22895062387440599723

private theorem hprime_12055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (227655667, 1), (4737922567367495454917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP10.primeP227655667
  · exact FacP24.primeP4737922567367495454917

private theorem hprime_12056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (4507, 1), (58824832483, 1), (42509668921012427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP4507
  · exact FacP14.primeP58824832483
  · exact FacP20.primeP42509668921012427

private theorem hprime_12057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (326707, 1), (4891023107289519237374335637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP326707
  · exact FacP27.primeP4891023107289519237374335637

private theorem hprime_12058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131791687, 1), (21118647099964969653558697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP131791687
  · exact FacP26.primeP21118647099964969653558697

private theorem hprime_12059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1437646339, 1), (10585576217, 1), (509414845477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP11.primeP1437646339
  · exact FacP13.primeP10585576217
  · exact FacP15.primeP509414845477

private theorem hprime_12060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (247060080765474916471679819534521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP247060080765474916471679819534521

private theorem hprime_12061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2302043, 1), (51510345793, 1), (23467917352160161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2302043
  · exact FacP14.primeP51510345793
  · exact FacP20.primeP23467917352160161

private theorem hprime_12062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (281, 1), (883, 1), (1013, 1), (124593021979, 1), (2167239470569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP883
  · exact FacP0.primeP1013
  · exact FacP14.primeP124593021979
  · exact FacP16.primeP2167239470569

private theorem hprime_12063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (2969367971008417473962718666757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP29.primeP2969367971008417473962718666757

private theorem hprime_12064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32147419135340237, 1), (86543807076959147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP32147419135340237
  · exact FacP20.primeP86543807076959147

private theorem hprime_12065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2579, 1), (109987, 1), (20839784629, 1), (16227365272913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2579
  · exact FacP3.primeP109987
  · exact FacP13.primeP20839784629
  · exact FacP17.primeP16227365272913

private theorem hprime_12066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (255361, 1), (473531825448846751571153963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP255361
  · exact FacP27.primeP473531825448846751571153963

private theorem hprime_12067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (83, 1), (1187, 1), (20489867, 1), (22581984422283507007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP0.primeP1187
  · exact FacP8.primeP20489867
  · exact FacP22.primeP22581984422283507007

private theorem hprime_12068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2780048312833699291528893123717539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2780048312833699291528893123717539

private theorem hprime_12069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (599, 1), (5361069881, 1), (29850701664552969559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP12.primeP5361069881
  · exact FacP22.primeP29850701664552969559

private theorem hprime_12070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8543, 1), (99689, 1), (712660046401, 1), (4579813065407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8543
  · exact FacP3.primeP99689
  · exact FacP15.primeP712660046401
  · exact FacP16.primeP4579813065407

private theorem hprime_12071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26876387, 1), (1319493677, 1), (78378196939837891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP26876387
  · exact FacP11.primeP1319493677
  · exact FacP20.primeP78378196939837891

private theorem hprime_12072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (257, 1), (39341, 1), (45265661479, 1), (40755817868617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP257
  · exact FacP2.primeP39341
  · exact FacP14.primeP45265661479
  · exact FacP17.primeP40755817868617

private theorem hprime_12073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (396979297534304878397592800976937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP396979297534304878397592800976937

private theorem hprime_12074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2778258563741841580693148167584989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2778258563741841580693148167584989

private theorem hprime_12075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (16963, 1), (25636325543, 1), (120538007172104017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16963
  · exact FacP13.primeP25636325543
  · exact FacP20.primeP120538007172104017

private theorem hprime_12076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13591, 1), (288689, 1), (2848421, 1), (5507309, 1), (45128091719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13591
  · exact FacP4.primeP288689
  · exact FacP6.primeP2848421
  · exact FacP7.primeP5507309
  · exact FacP14.primeP45128091719

private theorem hprime_12077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (13502680781, 1), (4198063343647449904531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP13502680781
  · exact FacP24.primeP4198063343647449904531

private theorem hprime_12078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31623821, 1), (87824332399286732078794409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP31623821
  · exact FacP26.primeP87824332399286732078794409

private theorem hprime_12079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (587, 1), (719, 1), (25884811, 1), (6199877898882497953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP0.primeP719
  · exact FacP8.primeP25884811
  · exact FacP22.primeP6199877898882497953

private theorem hprime_12080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (6862949410847, 1), (4445925942232046257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP6862949410847
  · exact FacP22.primeP4445925942232046257

private theorem hprime_12081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1323649, 1), (5209307, 1), (402648190711458113273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1323649
  · exact FacP7.primeP5209307
  · exact FacP23.primeP402648190711458113273

private theorem hprime_12082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (32869, 1), (11842659162349, 1), (1018779510785167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32869
  · exact FacP16.primeP11842659162349
  · exact FacP18.primeP1018779510785167

private theorem hprime_12083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2187111799, 1), (1269153868711859959158791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2187111799
  · exact FacP25.primeP1269153868711859959158791

private theorem hprime_12084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41426150596603609649444079164677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP41426150596603609649444079164677

private theorem hprime_12085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39089, 1), (70997750529267352325174703001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP39089
  · exact FacP28.primeP70997750529267352325174703001

private theorem hprime_12086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (53082653847439, 1), (7468142552915332543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP53082653847439
  · exact FacP22.primeP7468142552915332543

private theorem hprime_12087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (839, 1), (7880225105213, 1), (805596891694447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP0.primeP839
  · exact FacP16.primeP7880225105213
  · exact FacP18.primeP805596891694447

private theorem hprime_12088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (118548289, 1), (1405091651, 1), (330716736911719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP118548289
  · exact FacP11.primeP1405091651
  · exact FacP18.primeP330716736911719

private theorem hprime_12089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (95650189059301210694036302275841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP95650189059301210694036302275841

private theorem hprime_12090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1117, 1), (38851, 1), (369829, 1), (4705417, 1), (36725857787239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP2.primeP38851
  · exact FacP4.primeP369829
  · exact FacP7.primeP4705417
  · exact FacP17.primeP36725857787239

private theorem hprime_12091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2773213658482264908722988885903889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2773213658482264908722988885903889

private theorem hprime_12092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16901, 1), (9651944774362622058296391467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP16901
  · exact FacP27.primeP9651944774362622058296391467

private theorem hprime_12093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (191, 1), (1019, 1), (1095982729180102515761952617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP1019
  · exact FacP27.primeP1095982729180102515761952617

private theorem hprime_12094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2953, 1), (536339760119, 1), (1750714290293636537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2953
  · exact FacP15.primeP536339760119
  · exact FacP21.primeP1750714290293636537

private theorem hprime_12095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (193, 1), (229, 1), (106441, 1), (144667, 1), (140477389484155049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP229
  · exact FacP3.primeP106441
  · exact FacP3.primeP144667
  · exact FacP20.primeP140477389484155049

private theorem hprime_12096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89427453592514625753494589867169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP89427453592514625753494589867169

private theorem hprime_12097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (1286773, 1), (4387533093360548933373073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP6.primeP1286773
  · exact FacP26.primeP4387533093360548933373073

private theorem hprime_12098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (281, 1), (108727, 1), (1859629, 1), (2292491, 1), (5909723173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP281
  · exact FacP3.primeP108727
  · exact FacP6.primeP1859629
  · exact FacP6.primeP2292491
  · exact FacP12.primeP5909723173

private theorem hprime_12099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (277, 1), (38485193, 1), (464356171, 1), (1860242653369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP9.primeP38485193
  · exact FacP11.primeP464356171
  · exact FacP16.primeP1860242653369

private theorem hprime_12100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (21429893, 1), (503227702619269334179859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP8.primeP21429893
  · exact FacP25.primeP503227702619269334179859

private theorem hprime_12101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (10534987979, 1), (304830532168253012767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP13.primeP10534987979
  · exact FacP23.primeP304830532168253012767

private theorem hprime_12102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10160752315547, 1), (272712863419296840997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP10160752315547
  · exact FacP23.primeP272712863419296840997

private theorem hprime_12103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (17, 1), (31, 2), (53, 1), (557, 1), (25409, 1), (34938217553746430923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP1.primeP25409
  · exact FacP22.primeP34938217553746430923

private theorem hprime_12104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1061, 1), (19934663009477593936175092699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1061
  · exact FacP27.primeP19934663009477593936175092699

private theorem hprime_12105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (467, 1), (2447, 1), (3301, 1), (816992303208910480109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP2447
  · exact FacP0.primeP3301
  · exact FacP23.primeP816992303208910480109

private theorem hprime_12106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2770463824313526542613041831535289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2770463824313526542613041831535289

private theorem hprime_12107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2770143099176763105106656844222259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2770143099176763105106656844222259

private theorem hprime_12108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (28784791771, 1), (4183358426521153545223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP13.primeP28784791771
  · exact FacP24.primeP4183358426521153545223

private theorem hprime_12109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1617247, 1), (8777533, 1), (15007290021814819643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1617247
  · exact FacP8.primeP8777533
  · exact FacP22.primeP15007290021814819643

private theorem hprime_12110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (20771, 1), (966480811799, 1), (1662050314546177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP20771
  · exact FacP15.primeP966480811799
  · exact FacP19.primeP1662050314546177

private theorem hprime_12111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5479, 1), (154577999, 1), (226273571, 1), (2064323138407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5479
  · exact FacP10.primeP154577999
  · exact FacP10.primeP226273571
  · exact FacP16.primeP2064323138407

private theorem hprime_12112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1899753819159401, 1), (208215413604172987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1899753819159401
  · exact FacP20.primeP208215413604172987

private theorem hprime_12113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (16073, 1), (147779, 1), (6414039433, 1), (421651601999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP1.primeP16073
  · exact FacP3.primeP147779
  · exact FacP12.primeP6414039433
  · exact FacP15.primeP421651601999

private theorem hprime_12114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3434383301, 1), (806150949577244483719189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3434383301
  · exact FacP25.primeP806150949577244483719189

private theorem hprime_12115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2857, 1), (968989269798191409799431756127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2857
  · exact FacP28.primeP968989269798191409799431756127

private theorem hprime_12116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (631, 1), (2749, 1), (3319, 1), (28254372947, 1), (100677055993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP0.primeP2749
  · exact FacP0.primeP3319
  · exact FacP13.primeP28254372947
  · exact FacP14.primeP100677055993

private theorem hprime_12117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (58063997, 1), (72891121819, 1), (3319122870929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP9.primeP58063997
  · exact FacP14.primeP72891121819
  · exact FacP16.primeP3319122870929

private theorem hprime_12118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (6774894527, 1), (2445651746619162943171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP12.primeP6774894527
  · exact FacP23.primeP2445651746619162943171

private theorem hprime_12119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2039, 1), (12379, 1), (3535715144439239060621149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2039
  · exact FacP1.primeP12379
  · exact FacP25.primeP3535715144439239060621149

private theorem hprime_12120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (26189, 1), (231019, 1), (729173, 1), (58505569, 1), (824498029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26189
  · exact FacP4.primeP231019
  · exact FacP5.primeP729173
  · exact FacP9.primeP58505569
  · exact FacP11.primeP824498029

private theorem hprime_12121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2766295845651297289141004885730539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2766295845651297289141004885730539

private theorem hprime_12122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (367, 1), (1361, 1), (14926479765696297653465867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP1361
  · exact FacP26.primeP14926479765696297653465867

private theorem hprime_12123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (68059, 1), (40640173672621878418669800001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP68059
  · exact FacP28.primeP40640173672621878418669800001

private theorem hprime_12124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (2392631777, 1), (4395075827046622238089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP12.primeP2392631777
  · exact FacP24.primeP4395075827046622238089

private theorem hprime_12125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2320091, 1), (62735102382261865532942071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP6.primeP2320091
  · exact FacP26.primeP62735102382261865532942071

private theorem hprime_12126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (23, 1), (53, 1), (821, 1), (71983, 1), (55336913, 1), (308952723506233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP3.primeP71983
  · exact FacP9.primeP55336913
  · exact FacP18.primeP308952723506233

private theorem hprime_12127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (228161605679026967335990601877487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP228161605679026967335990601877487

private theorem hprime_12128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (86722926091, 1), (1099242517208700569681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP14.primeP86722926091
  · exact FacP23.primeP1099242517208700569681

private theorem hprime_12129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (654697, 1), (1768673, 1), (2387428376480858601469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP654697
  · exact FacP6.primeP1768673
  · exact FacP23.primeP2387428376480858601469

private theorem hprime_12130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (2287, 1), (1318160724683078449939544771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP2287
  · exact FacP27.primeP1318160724683078449939544771

private theorem hprime_12131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2764235916703734426586690891376489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2764235916703734426586690891376489

private theorem hprime_12132 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (797, 1), (21121, 1), (71948011, 1), (37059940492344487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP1.primeP21121
  · exact FacP9.primeP71948011
  · exact FacP20.primeP37059940492344487

private theorem hprime_12133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (157, 1), (1240199809, 1), (1609087499, 1), (14976479513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP11.primeP1240199809
  · exact FacP11.primeP1609087499
  · exact FacP13.primeP14976479513

private theorem hprime_12134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (467, 1), (379199, 1), (294451992305672101387661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP4.primeP379199
  · exact FacP25.primeP294451992305672101387661

private theorem hprime_12135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3863, 1), (715389449707867353025725018853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3863
  · exact FacP28.primeP715389449707867353025725018853

private theorem hprime_12136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8627, 1), (320294814005115340062498208817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8627
  · exact FacP28.primeP320294814005115340062498208817

private theorem hprime_12137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (241, 1), (409589, 1), (1646546044873994750471473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP5.primeP409589
  · exact FacP25.primeP1646546044873994750471473

private theorem hprime_12138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2848627087, 1), (3575618701, 1), (271224804028907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2848627087
  · exact FacP12.primeP3575618701
  · exact FacP18.primeP271224804028907

private theorem hprime_12139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2134306403, 1), (184904299908376844173529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2134306403
  · exact FacP25.primeP184904299908376844173529

private theorem hprime_12140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1029323, 1), (14051075931711961333783223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP6.primeP1029323
  · exact FacP26.primeP14051075931711961333783223

private theorem hprime_12141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (7937, 1), (82529, 1), (194767979533, 1), (503461796347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP7937
  · exact FacP3.primeP82529
  · exact FacP14.primeP194767979533
  · exact FacP15.primeP503461796347

private theorem hprime_12142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (162440619898564552717811698876417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP162440619898564552717811698876417

private theorem hprime_12143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1693, 1), (6933202343, 1), (9712967743, 1), (24220282087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1693
  · exact FacP12.primeP6933202343
  · exact FacP13.primeP9712967743
  · exact FacP13.primeP24220282087

private theorem hprime_12144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (593, 1), (1543660201, 1), (12211883429182116479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP11.primeP1543660201
  · exact FacP22.primeP12211883429182116479

private theorem hprime_12145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (28871, 1), (141251262811367007246412567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP2.primeP28871
  · exact FacP26.primeP141251262811367007246412567

private theorem hprime_12146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (431, 1), (31551960902523522862218581173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP28.primeP31551960902523522862218581173

private theorem hprime_12147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3851, 1), (257785122930703, 1), (2780606363409613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3851
  · exact FacP18.primeP257785122930703
  · exact FacP19.primeP2780606363409613

private theorem hprime_12148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (107, 1), (257, 1), (59077, 1), (94007, 1), (229267, 1), (299213, 1), (4318399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP107
  · exact FacP0.primeP257
  · exact FacP2.primeP59077
  · exact FacP3.primeP94007
  · exact FacP4.primeP229267
  · exact FacP4.primeP299213
  · exact FacP7.primeP4318399

private theorem hprime_12149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (944326159132711, 1), (2922408478314393149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP944326159132711
  · exact FacP21.primeP2922408478314393149

private theorem hprime_12150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (12799, 1), (105309681756098592479818303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP12799
  · exact FacP26.primeP105309681756098592479818303

private theorem hprime_12151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (353, 1), (6317581, 1), (6625039, 1), (1713225473768323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP353
  · exact FacP7.primeP6317581
  · exact FacP7.primeP6625039
  · exact FacP19.primeP1713225473768323

private theorem hprime_12152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (241, 1), (499, 1), (1035065496209, 1), (141157881876877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP241
  · exact FacP0.primeP499
  · exact FacP15.primeP1035065496209
  · exact FacP18.primeP141157881876877

private theorem hprime_12153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2758472197427216420769372845606909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2758472197427216420769372845606909

private theorem hprime_12154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (197, 1), (73502490043439, 1), (183699164123879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP197
  · exact FacP17.primeP73502490043439
  · exact FacP18.primeP183699164123879

private theorem hprime_12155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2580540016038613, 1), (26069827938750023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP19.primeP2580540016038613
  · exact FacP20.primeP26069827938750023

private theorem hprime_12156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (352931, 1), (7814860270369383863779159919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP352931
  · exact FacP27.primeP7814860270369383863779159919

private theorem hprime_12157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1145792931243184661507168788787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP1145792931243184661507168788787

private theorem hprime_12158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (659, 1), (2963, 1), (6961, 1), (127683164220984732863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP659
  · exact FacP0.primeP2963
  · exact FacP0.primeP6961
  · exact FacP23.primeP127683164220984732863

private theorem hprime_12159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (1637, 1), (51487, 1), (449989, 1), (369052921029595357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP1637
  · exact FacP2.primeP51487
  · exact FacP5.primeP449989
  · exact FacP21.primeP369052921029595357

private theorem hprime_12160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (61, 1), (3319, 1), (54563, 1), (4641209, 1), (179842941449137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP3319
  · exact FacP2.primeP54563
  · exact FacP7.primeP4641209
  · exact FacP18.primeP179842941449137

private theorem hprime_12161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (14549, 1), (13077611, 1), (36736801, 1), (56342239254193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14549
  · exact FacP8.primeP13077611
  · exact FacP9.primeP36736801
  · exact FacP17.primeP56342239254193

private theorem hprime_12162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2756689408156711255507769479715639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2756689408156711255507769479715639

private theorem hprime_12163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (10501, 1), (8592533, 1), (20625841, 1), (9434155943029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP10501
  · exact FacP8.primeP8592533
  · exact FacP8.primeP20625841
  · exact FacP16.primeP9434155943029

private theorem hprime_12164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (985451, 1), (24753599294072551593855103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP5.primeP985451
  · exact FacP26.primeP24753599294072551593855103

private theorem hprime_12165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (244597, 1), (50769209, 1), (7652975140999800617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP244597
  · exact FacP9.primeP50769209
  · exact FacP22.primeP7652975140999800617

private theorem hprime_12166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (18413, 1), (15628746745737641434128139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP18413
  · exact FacP26.primeP15628746745737641434128139

private theorem hprime_12167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (64189, 1), (42927934726168156895152362031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP64189
  · exact FacP28.primeP42927934726168156895152362031

private theorem hprime_12168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (43249021, 1), (111694523, 1), (7686718964610331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP9.primeP43249021
  · exact FacP10.primeP111694523
  · exact FacP19.primeP7686718964610331

private theorem hprime_12169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46055145503, 1), (49442543617, 1), (1209860260709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP46055145503
  · exact FacP14.primeP49442543617
  · exact FacP15.primeP1209860260709

private theorem hprime_12170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (393545116453457470900484412264187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP393545116453457470900484412264187

private theorem hprime_12171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (41149, 1), (83184229, 1), (818672036487932323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP2.primeP41149
  · exact FacP9.primeP83184229
  · exact FacP21.primeP818672036487932323

private theorem hprime_12172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (17341, 1), (145070313799, 1), (84210619855313767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17341
  · exact FacP14.primeP145070313799
  · exact FacP20.primeP84210619855313767

private theorem hprime_12173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (3455048548321973914750023510847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP29.primeP3455048548321973914750023510847

private theorem hprime_12174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4178976401, 1), (57077129293, 1), (11543683528613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4178976401
  · exact FacP14.primeP57077129293
  · exact FacP16.primeP11543683528613

private theorem hprime_12175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1121215853, 1), (50107724625876800973197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1121215853
  · exact FacP24.primeP50107724625876800973197

private theorem hprime_12176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (185161, 1), (228751, 1), (9283868776424276724707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP185161
  · exact FacP4.primeP228751
  · exact FacP24.primeP9283868776424276724707

private theorem hprime_12177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3703597, 1), (743155674868419481243224037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3703597
  · exact FacP27.primeP743155674868419481243224037

private theorem hprime_12178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49201, 1), (55939990223827757820141701159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP49201
  · exact FacP28.primeP55939990223827757820141701159

private theorem hprime_12179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (16229, 1), (335567, 1), (958943624815143244549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP16229
  · exact FacP4.primeP335567
  · exact FacP23.primeP958943624815143244549

private theorem hprime_12180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (39983, 1), (65990129238716904774998131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP39983
  · exact FacP26.primeP65990129238716904774998131

private theorem hprime_12181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (1317325253850952066565781082901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP28.primeP1317325253850952066565781082901

private theorem hprime_12182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (2243, 1), (175009524169, 1), (77029284882849097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2243
  · exact FacP14.primeP175009524169
  · exact FacP20.primeP77029284882849097

private theorem hprime_12183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (7246513, 1), (366137614428576984557339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP7246513
  · exact FacP25.primeP366137614428576984557339

private theorem hprime_12184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19952856379, 1), (137878531659477934280171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP19952856379
  · exact FacP25.primeP137878531659477934280171

private theorem hprime_12185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (99403529, 1), (74115151597, 1), (677616010243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP99403529
  · exact FacP14.primeP74115151597
  · exact FacP15.primeP677616010243

private theorem hprime_12186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (3061, 1), (2103995107621575339323657797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP3061
  · exact FacP27.primeP2103995107621575339323657797

private theorem hprime_12187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (19, 1), (53, 1), (1777, 1), (51659, 1), (42726618149, 1), (166966474123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP2.primeP51659
  · exact FacP14.primeP42726618149
  · exact FacP14.primeP166966474123

private theorem hprime_12188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (17283683, 1), (335318081099, 1), (67778844363611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP17283683
  · exact FacP15.primeP335318081099
  · exact FacP17.primeP67778844363611

private theorem hprime_12189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41036906308078979047888585700377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP41036906308078979047888585700377

private theorem hprime_12190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55529, 1), (185959, 1), (266197642646431654881419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55529
  · exact FacP4.primeP185959
  · exact FacP25.primeP266197642646431654881419

private theorem hprime_12191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (18201778926472385924749340130089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP18201778926472385924749340130089

private theorem hprime_12192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (1321, 1), (5432097506500752535656938263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP1321
  · exact FacP27.primeP5432097506500752535656938263

private theorem hprime_12193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (480084923971, 1), (43039119867192886513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP15.primeP480084923971
  · exact FacP22.primeP43039119867192886513

private theorem hprime_12194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (7289278251007657448035866309757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP7289278251007657448035866309757

private theorem hprime_12195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (31644461, 1), (100292111446883458100423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP9.primeP31644461
  · exact FacP24.primeP100292111446883458100423

private theorem hprime_12196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (185111203, 1), (46719967457, 1), (45388865989237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP185111203
  · exact FacP14.primeP46719967457
  · exact FacP17.primeP45388865989237

private theorem hprime_12197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (337, 1), (11023363993, 1), (8910958156065157013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP337
  · exact FacP13.primeP11023363993
  · exact FacP22.primeP8910958156065157013

private theorem hprime_12198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (1879, 1), (4003, 1), (3587957, 1), (4043401, 1), (50055350767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP1879
  · exact FacP0.primeP4003
  · exact FacP7.primeP3587957
  · exact FacP7.primeP4043401
  · exact FacP14.primeP50055350767

private theorem hprime_12199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (392449329352725816479120080342027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP392449329352725816479120080342027

private theorem hprime_12200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (2131, 1), (7573, 1), (9974339, 1), (14749233876803761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP2131
  · exact FacP0.primeP7573
  · exact FacP8.primeP9974339
  · exact FacP19.primeP14749233876803761

private theorem hprime_12201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (131, 1), (277, 1), (11472317, 1), (3326100793, 1), (86239848419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP277
  · exact FacP8.primeP11472317
  · exact FacP12.primeP3326100793
  · exact FacP14.primeP86239848419

private theorem hprime_12202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (281, 1), (1050451, 1), (82330806359402209600403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP281
  · exact FacP6.primeP1050451
  · exact FacP24.primeP82330806359402209600403

private theorem hprime_12203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (229, 1), (677, 1), (14440771451458787154719471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP677
  · exact FacP26.primeP14440771451458787154719471

private theorem hprime_12204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6367, 1), (588389, 1), (38571713242365037981637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP6367
  · exact FacP5.primeP588389
  · exact FacP24.primeP38571713242365037981637

private theorem hprime_12205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (2645977, 1), (543876811, 1), (3424983448586321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP6.primeP2645977
  · exact FacP11.primeP543876811
  · exact FacP19.primeP3424983448586321

private theorem hprime_12206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (33022267, 1), (1267066861, 1), (139877822687753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP9.primeP33022267
  · exact FacP11.primeP1267066861
  · exact FacP18.primeP139877822687753

private theorem hprime_12207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (972581, 1), (3396049, 1), (18335490781, 1), (45323289551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP972581
  · exact FacP7.primeP3396049
  · exact FacP13.primeP18335490781
  · exact FacP14.primeP45323289551

private theorem hprime_12208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2128387, 1), (532900810241, 1), (83444375140663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP2128387
  · exact FacP15.primeP532900810241
  · exact FacP17.primeP83444375140663

private theorem hprime_12209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2744545240733806136897600951711059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2744545240733806136897600951711059

private theorem hprime_12210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (733, 1), (505663, 1), (8763983, 1), (36732206226610049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP5.primeP505663
  · exact FacP8.primeP8763983
  · exact FacP20.primeP36732206226610049

private theorem hprime_12211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (281, 1), (103085141, 1), (29968937225144415139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP281
  · exact FacP9.primeP103085141
  · exact FacP22.primeP29968937225144415139

private theorem hprime_12212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (257, 1), (217895054070372905801965397473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP28.primeP217895054070372905801965397473

private theorem hprime_12213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2743405249825693454855681152806809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2743405249825693454855681152806809

private theorem hprime_12214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (228022471010965683210586260733127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP228022471010965683210586260733127

private theorem hprime_12215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (491, 1), (1049, 1), (117539, 1), (24193342967, 1), (267542085431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP1049
  · exact FacP3.primeP117539
  · exact FacP13.primeP24193342967
  · exact FacP15.primeP267542085431

private theorem hprime_12216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (702460201293007, 1), (5198743288618277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP18.primeP702460201293007
  · exact FacP19.primeP5198743288618277

private theorem hprime_12217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1877, 1), (3919, 1), (231271, 1), (5508229, 1), (41807403514181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1877
  · exact FacP0.primeP3919
  · exact FacP4.primeP231271
  · exact FacP7.primeP5508229
  · exact FacP17.primeP41807403514181

private theorem hprime_12218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4019, 1), (1785727, 1), (1749620627, 1), (218382633469709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4019
  · exact FacP6.primeP1785727
  · exact FacP11.primeP1749620627
  · exact FacP18.primeP218382633469709

private theorem hprime_12219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 3), (1487, 1), (31372291, 1), (20923212208799195903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP9.primeP31372291
  · exact FacP22.primeP20923212208799195903

private theorem hprime_12220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6997, 1), (3954403505557, 1), (55045101777912371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6997
  · exact FacP16.primeP3954403505557
  · exact FacP20.primeP55045101777912371

private theorem hprime_12221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (7589, 1), (1097574002093, 1), (1251509956456789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP7589
  · exact FacP15.primeP1097574002093
  · exact FacP19.primeP1251509956456789

private theorem hprime_12222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (9862389269, 1), (429272701596642313393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP13.primeP9862389269
  · exact FacP23.primeP429272701596642313393

private theorem hprime_12223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (165133, 1), (57843764895615164332646459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP4.primeP165133
  · exact FacP26.primeP57843764895615164332646459

private theorem hprime_12224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (224633, 1), (264269, 1), (12667877, 1), (2498539334869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1459
  · exact FacP4.primeP224633
  · exact FacP4.primeP264269
  · exact FacP8.primeP12667877
  · exact FacP16.primeP2498539334869

private theorem hprime_12225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (151, 1), (22391, 1), (270631, 1), (179439737, 1), (147734622089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP151
  · exact FacP1.primeP22391
  · exact FacP4.primeP270631
  · exact FacP10.primeP179439737
  · exact FacP14.primeP147734622089

private theorem hprime_12226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1001783, 1), (12069750440619539812115548331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP1001783
  · exact FacP27.primeP12069750440619539812115548331

private theorem hprime_12227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (161207854295233098123683139826867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP161207854295233098123683139826867

private theorem hprime_12228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (108301, 1), (114468924205989412564184129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP108301
  · exact FacP26.primeP114468924205989412564184129

private theorem hprime_12229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61723, 1), (4047066977, 1), (10967206785779801059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP61723
  · exact FacP12.primeP4047066977
  · exact FacP22.primeP10967206785779801059

private theorem hprime_12230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (197, 1), (937, 1), (25196526199062836231001979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP937
  · exact FacP26.primeP25196526199062836231001979

private theorem hprime_12231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (887, 1), (15569, 1), (363361, 1), (530980900457115167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP0.primeP887
  · exact FacP1.primeP15569
  · exact FacP4.primeP363361
  · exact FacP21.primeP530980900457115167

private theorem hprime_12232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (10369, 1), (1547786477, 1), (1875552074639549833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10369
  · exact FacP11.primeP1547786477
  · exact FacP21.primeP1875552074639549833

private theorem hprime_12233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (149, 1), (301341534982215940833858637051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP149
  · exact FacP28.primeP301341534982215940833858637051

private theorem hprime_12234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4261, 1), (107839, 1), (66969342485375376688639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP4261
  · exact FacP3.primeP107839
  · exact FacP24.primeP66969342485375376688639

private theorem hprime_12235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (4735752622318687126851416565797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP29.primeP4735752622318687126851416565797

private theorem hprime_12236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (125029, 1), (25552406402325747968059453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP3.primeP125029
  · exact FacP26.primeP25552406402325747968059453

private theorem hprime_12237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (845913238633, 1), (19380574310325592619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP15.primeP845913238633
  · exact FacP22.primeP19380574310325592619

private theorem hprime_12238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (991, 1), (3413, 1), (8477017, 1), (1536261277, 1), (8878701641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP3413
  · exact FacP7.primeP8477017
  · exact FacP11.primeP1536261277
  · exact FacP13.primeP8878701641

private theorem hprime_12239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (229, 1), (241, 1), (839, 1), (1367, 1), (2311333, 1), (86200260523207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP241
  · exact FacP0.primeP839
  · exact FacP0.primeP1367
  · exact FacP6.primeP2311333
  · exact FacP17.primeP86200260523207

private theorem hprime_12240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (63637992204801384187448749522973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP63637992204801384187448749522973

private theorem hprime_12241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51151, 1), (5729009609, 1), (9336545096260372051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51151
  · exact FacP12.primeP5729009609
  · exact FacP22.primeP9336545096260372051

private theorem hprime_12242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13789, 1), (45348640240109, 1), (4375305495801689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13789
  · exact FacP17.primeP45348640240109
  · exact FacP19.primeP4375305495801689

private theorem hprime_12243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (128803723, 1), (1249455685798940795428549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP10.primeP128803723
  · exact FacP25.primeP1249455685798940795428549

private theorem hprime_12244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (10301, 1), (115993597, 1), (149546641, 1), (228513384571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP10301
  · exact FacP10.primeP115993597
  · exact FacP10.primeP149546641
  · exact FacP14.primeP228513384571

private theorem hprime_12245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2735249832688223929300017789877339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2735249832688223929300017789877339

private theorem hprime_12246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (599, 1), (41614007, 1), (52862521, 1), (15841482045313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP599
  · exact FacP9.primeP41614007
  · exact FacP9.primeP52862521
  · exact FacP17.primeP15841482045313

private theorem hprime_12247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (971, 1), (216622863554354215255344542633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP28.primeP216622863554354215255344542633

private theorem hprime_12248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1391969, 1), (18020524776349828771460759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP6.primeP1391969
  · exact FacP26.primeP18020524776349828771460759

private theorem hprime_12249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2733975223001360521821887404437059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2733975223001360521821887404437059

private theorem hprime_12250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (277, 1), (359, 1), (65413, 1), (340411013, 1), (53679738387179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP359
  · exact FacP2.primeP65413
  · exact FacP10.primeP340411013
  · exact FacP17.primeP53679738387179

private theorem hprime_12251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (7841, 1), (96822949402353237035890549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP7841
  · exact FacP26.primeP96822949402353237035890549

private theorem hprime_12252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (692065667, 1), (5547692053, 1), (711770006193739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP692065667
  · exact FacP12.primeP5547692053
  · exact FacP18.primeP711770006193739

private theorem hprime_12253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1091, 1), (80796247875559754577476973379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP28.primeP80796247875559754577476973379

private theorem hprime_12254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (390353340827733092242307861220287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP390353340827733092242307861220287

private theorem hprime_12255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (44785694515958819880142155962069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP44785694515958819880142155962069

private theorem hprime_12256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (390262338198738167240333747357227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP390262338198738167240333747357227

private theorem hprime_12257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (197, 1), (347, 1), (2740667, 1), (175654595951347903861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP197
  · exact FacP0.primeP347
  · exact FacP6.primeP2740667
  · exact FacP23.primeP175654595951347903861

private theorem hprime_12258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4813, 1), (134259197, 1), (63082873580218077797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP4813
  · exact FacP10.primeP134259197
  · exact FacP22.primeP63082873580218077797

private theorem hprime_12259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167993716841, 1), (524399789305396456009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP14.primeP167993716841
  · exact FacP23.primeP524399789305396456009

private theorem hprime_12260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (43, 1), (53, 1), (61, 1), (991503818609, 1), (21427098610012363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP15.primeP991503818609
  · exact FacP20.primeP21427098610012363

private theorem hprime_12261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (107, 1), (197, 1), (719, 1), (7093703, 1), (87879569718739567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP197
  · exact FacP0.primeP719
  · exact FacP7.primeP7093703
  · exact FacP20.primeP87879569718739567

private theorem hprime_12262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (417483443467, 1), (503067325570187454359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP417483443467
  · exact FacP23.primeP503067325570187454359

private theorem hprime_12263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8641, 1), (944873, 1), (4313341, 1), (19959167, 1), (3883932359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8641
  · exact FacP5.primeP944873
  · exact FacP7.primeP4313341
  · exact FacP8.primeP19959167
  · exact FacP12.primeP3883932359

private theorem hprime_12264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (13477, 1), (11494329469733534600751077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP263
  · exact FacP1.primeP13477
  · exact FacP26.primeP11494329469733534600751077

private theorem hprime_12265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (5849, 1), (958121, 1), (596446951, 1), (1894548352111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP5849
  · exact FacP5.primeP958121
  · exact FacP11.primeP596446951
  · exact FacP16.primeP1894548352111

private theorem hprime_12266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (1380873815683801, 1), (11694452247525781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1380873815683801
  · exact FacP19.primeP11694452247525781

private theorem hprime_12267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (781043, 1), (41716771, 1), (4408330190953025137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP5.primeP781043
  · exact FacP9.primeP41716771
  · exact FacP22.primeP4408330190953025137

private theorem hprime_12268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (2129, 1), (7102229, 1), (82902974230348231787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP2129
  · exact FacP7.primeP7102229
  · exact FacP22.primeP82902974230348231787

private theorem hprime_12269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (6654643, 1), (5100742133, 1), (28318360981429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP7.primeP6654643
  · exact FacP12.primeP5100742133
  · exact FacP17.primeP28318360981429

private theorem hprime_12270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113, 1), (778869415726940814834252621403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP28.primeP778869415726940814834252621403

private theorem hprime_12271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (149503013059, 1), (21698870756943448181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP14.primeP149503013059
  · exact FacP22.primeP21698870756943448181

private theorem hprime_12272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (104891, 1), (594211, 1), (4418587, 1), (18797308089991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP104891
  · exact FacP5.primeP594211
  · exact FacP7.primeP4418587
  · exact FacP17.primeP18797308089991

private theorem hprime_12273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (467, 1), (1947285817, 1), (27521149309124293189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP467
  · exact FacP12.primeP1947285817
  · exact FacP22.primeP27521149309124293189

private theorem hprime_12274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2029, 1), (1344243588829969092493181224321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2029
  · exact FacP28.primeP1344243588829969092493181224321

private theorem hprime_12275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22673934918539, 1), (120276962282662188181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP22673934918539
  · exact FacP23.primeP120276962282662188181

private theorem hprime_12276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4118419, 1), (662151091909711016112321011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4118419
  · exact FacP27.primeP662151091909711016112321011

private theorem hprime_12277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2726788350027903064926472475620759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2726788350027903064926472475620759

private theorem hprime_12278 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (109, 1), (1021, 1), (1319, 1), (1801, 1), (68633, 1), (70644515251127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP109
  · exact FacP0.primeP1021
  · exact FacP0.primeP1319
  · exact FacP0.primeP1801
  · exact FacP3.primeP68633
  · exact FacP17.primeP70644515251127

private theorem hprime_12279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (2459, 1), (605221523, 1), (2351745918010286803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP11.primeP605221523
  · exact FacP21.primeP2351745918010286803

private theorem hprime_12280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (503, 1), (145069, 1), (612510913609380504024707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP503
  · exact FacP3.primeP145069
  · exact FacP25.primeP612510913609380504024707

private theorem hprime_12281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (113, 1), (1553, 1), (1144845516053, 1), (33663099355559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1553
  · exact FacP15.primeP1144845516053
  · exact FacP17.primeP33663099355559

private theorem hprime_12282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5437979, 1), (232629737, 1), (2154281659332197393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5437979
  · exact FacP10.primeP232629737
  · exact FacP21.primeP2154281659332197393

private theorem hprime_12283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10079, 1), (247729, 1), (420271, 1), (1577858441, 1), (1645855709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10079
  · exact FacP4.primeP247729
  · exact FacP5.primeP420271
  · exact FacP11.primeP1577858441
  · exact FacP11.primeP1645855709

private theorem hprime_12284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (10024562264909, 1), (14305615780206885779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP10024562264909
  · exact FacP22.primeP14305615780206885779

private theorem hprime_12285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (257, 1), (2262999760859, 1), (114262141447232333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP16.primeP2262999760859
  · exact FacP20.primeP114262141447232333

private theorem hprime_12286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18882119, 1), (144293203067595826795999531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18882119
  · exact FacP26.primeP144293203067595826795999531

private theorem hprime_12287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18410566631, 1), (147981600642928240145689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP18410566631
  · exact FacP25.primeP147981600642928240145689

private theorem hprime_12288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (21383, 1), (28619, 1), (964027, 1), (148955805613573811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP21383
  · exact FacP2.primeP28619
  · exact FacP5.primeP964027
  · exact FacP20.primeP148955805613573811

private theorem hprime_12289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4049, 1), (1099519, 1), (10029150345379933518649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP4049
  · exact FacP6.primeP1099519
  · exact FacP24.primeP10029150345379933518649

private theorem hprime_12290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5774981, 1), (27741537224624008213703467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP5774981
  · exact FacP26.primeP27741537224624008213703467

private theorem hprime_12291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (35323, 1), (117049409, 1), (876982273831086487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP2.primeP35323
  · exact FacP10.primeP117049409
  · exact FacP21.primeP876982273831086487

private theorem hprime_12292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (502441, 1), (186878784112863700789233251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP502441
  · exact FacP26.primeP186878784112863700789233251

private theorem hprime_12293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (571, 1), (797, 1), (6946120133, 1), (37444179976367473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP797
  · exact FacP12.primeP6946120133
  · exact FacP20.primeP37444179976367473

private theorem hprime_12294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (19576619, 1), (426627749017566761437271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP8.primeP19576619
  · exact FacP25.primeP426627749017566761437271

private theorem hprime_12295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (612797, 1), (5099835017791081796414807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP612797
  · exact FacP26.primeP5099835017791081796414807

private theorem hprime_12296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (319699, 1), (1457155807, 1), (5842811886720546523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP319699
  · exact FacP11.primeP1457155807
  · exact FacP22.primeP5842811886720546523

private theorem hprime_12297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (531667, 1), (595961, 1), (23725027, 1), (362025942588341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP531667
  · exact FacP5.primeP595961
  · exact FacP8.primeP23725027
  · exact FacP18.primeP362025942588341

private theorem hprime_12298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 4), (53, 1), (22434315559, 1), (55214586649587616793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP22434315559
  · exact FacP22.primeP55214586649587616793

private theorem hprime_12299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1877363, 1), (37568837, 1), (38581332073644175169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1877363
  · exact FacP9.primeP37568837
  · exact FacP22.primeP38581332073644175169

private theorem hprime_12300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (93825089671170585495450863056241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP93825089671170585495450863056241

private theorem hprime_12301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50527, 1), (10325323, 1), (3057553500270153466579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP50527
  · exact FacP8.primeP10325323
  · exact FacP24.primeP3057553500270153466579

private theorem hprime_12302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (839, 1), (234727, 1), (206182567343551968906689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP839
  · exact FacP4.primeP234727
  · exact FacP25.primeP206182567343551968906689

private theorem hprime_12303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1187, 1), (2291354611704450607485510085247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1187
  · exact FacP28.primeP2291354611704450607485510085247

private theorem hprime_12304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (59289361, 1), (1217449687, 1), (170488057461247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP59289361
  · exact FacP11.primeP1217449687
  · exact FacP18.primeP170488057461247

private theorem hprime_12305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (28900499, 1), (39035597981, 1), (49194383527189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP28900499
  · exact FacP13.primeP39035597981
  · exact FacP17.primeP49194383527189

private theorem hprime_12306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (838908493736099, 1), (3241303440708778061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP838908493736099
  · exact FacP21.primeP3241303440708778061

private theorem hprime_12307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (21845287, 1), (9254370787, 1), (312759437846327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP8.primeP21845287
  · exact FacP13.primeP9254370787
  · exact FacP18.primeP312759437846327

private theorem hprime_12308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2718612299041498761141957061558159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2718612299041498761141957061558159

private theorem hprime_12309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2718430748450917210701892001576039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2718430748450917210701892001576039

private theorem hprime_12310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2161, 1), (24659447443, 1), (7286829689527271519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2161
  · exact FacP13.primeP24659447443
  · exact FacP22.primeP7286829689527271519

private theorem hprime_12311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2717931515585202267586730054407609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2717931515585202267586730054407609

private theorem hprime_12312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (80366263, 1), (43377526103, 1), (779559363706531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP80366263
  · exact FacP14.primeP43377526103
  · exact FacP18.primeP779559363706531

private theorem hprime_12313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1465769762250839, 1), (264855773242162943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1465769762250839
  · exact FacP21.primeP264855773242162943

private theorem hprime_12314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 3), (53, 1), (83, 1), (499, 1), (23395457, 1), (570804381257186287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP499
  · exact FacP8.primeP23395457
  · exact FacP21.primeP570804381257186287

private theorem hprime_12315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1522938876721186517934432108262589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1522938876721186517934432108262589

private theorem hprime_12316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (14831, 1), (108703737319, 1), (1791122106155191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP1.primeP14831
  · exact FacP14.primeP108703737319
  · exact FacP19.primeP1791122106155191

private theorem hprime_12317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (32579, 1), (2690348411620616515747348361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP32579
  · exact FacP27.primeP2690348411620616515747348361

private theorem hprime_12318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (238592183, 1), (730288487, 1), (15592429455296809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP238592183
  · exact FacP11.primeP730288487
  · exact FacP20.primeP15592429455296809

private theorem hprime_12319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7027174013, 1), (13329480164932452030557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP12.primeP7027174013
  · exact FacP24.primeP13329480164932452030557

private theorem hprime_12320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (503, 1), (9323, 1), (144175948703586188183209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP503
  · exact FacP0.primeP9323
  · exact FacP25.primeP144175948703586188183209

private theorem hprime_12321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (113161, 1), (50656577809, 1), (319460072815267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP3.primeP113161
  · exact FacP14.primeP50656577809
  · exact FacP18.primeP319460072815267

private theorem hprime_12322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 2), (53, 2), (61, 1), (113, 1), (42073859, 1), (15012587914927297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP9.primeP42073859
  · exact FacP19.primeP15012587914927297

private theorem hprime_12323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (2044943, 1), (507845713, 1), (415405759055143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3697
  · exact FacP6.primeP2044943
  · exact FacP11.primeP507845713
  · exact FacP18.primeP415405759055143

private theorem hprime_12324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (167, 1), (67205681213779, 1), (362688047288069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP17.primeP67205681213779
  · exact FacP18.primeP362688047288069

private theorem hprime_12325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (10852223, 1), (14716571663745908147921879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP10852223
  · exact FacP26.primeP14716571663745908147921879

private theorem hprime_12326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44207, 1), (541657, 1), (139789041137, 1), (811080544493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44207
  · exact FacP5.primeP541657
  · exact FacP14.primeP139789041137
  · exact FacP15.primeP811080544493

private theorem hprime_12327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7128489941459, 1), (380831799667677552751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP7128489941459
  · exact FacP23.primeP380831799667677552751

private theorem hprime_12328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1698727, 1), (4184062079, 1), (2528893274499983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP6.primeP1698727
  · exact FacP12.primeP4184062079
  · exact FacP19.primeP2528893274499983

private theorem hprime_12329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (227, 1), (419, 1), (217559, 1), (263759, 1), (16041167940925913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP419
  · exact FacP4.primeP217559
  · exact FacP4.primeP263759
  · exact FacP20.primeP16041167940925913

private theorem hprime_12330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6143, 1), (241679, 1), (409787557703, 1), (4460968832549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6143
  · exact FacP4.primeP241679
  · exact FacP15.primeP409787557703
  · exact FacP16.primeP4460968832549

private theorem hprime_12331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (733, 1), (672692983813943, 1), (786129565203973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP18.primeP672692983813943
  · exact FacP18.primeP786129565203973

private theorem hprime_12332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (499, 1), (28013764457719, 1), (14930054137425103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP17.primeP28013764457719
  · exact FacP19.primeP14930054137425103

private theorem hprime_12333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (241, 1), (601, 1), (1630199, 1), (736916879, 1), (25389182579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP601
  · exact FacP6.primeP1630199
  · exact FacP11.primeP736916879
  · exact FacP13.primeP25389182579

private theorem hprime_12334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1949, 1), (87931, 1), (664988701303, 1), (23804432262337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1949
  · exact FacP3.primeP87931
  · exact FacP15.primeP664988701303
  · exact FacP17.primeP23804432262337

private theorem hprime_12335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (3803, 1), (14557574564076122889795375887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3803
  · exact FacP27.primeP14557574564076122889795375887

private theorem hprime_12336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (734837, 1), (3690661960857852843010665457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP734837
  · exact FacP27.primeP3690661960857852843010665457

private theorem hprime_12337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (149, 1), (136842524132552422322246112827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP136842524132552422322246112827

private theorem hprime_12338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (12495350179786155413038797753077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP12495350179786155413038797753077

private theorem hprime_12339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (7215980555060358159726862499459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP7215980555060358159726862499459

private theorem hprime_12340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (991919610247, 1), (591762478820330663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP15.primeP991919610247
  · exact FacP21.primeP591762478820330663

private theorem hprime_12341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1648379, 1), (3101167047637, 1), (530329841498393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1648379
  · exact FacP16.primeP3101167047637
  · exact FacP18.primeP530329841498393

private theorem hprime_12342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (353, 1), (6637296069110275962715709579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP353
  · exact FacP27.primeP6637296069110275962715709579

private theorem hprime_12343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (1822915352950775497361317374007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP28.primeP1822915352950775497361317374007

private theorem hprime_12344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2969, 1), (1900169, 1), (13560980471, 1), (35429859626339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP6.primeP1900169
  · exact FacP13.primeP13560980471
  · exact FacP17.primeP35429859626339

private theorem hprime_12345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5653, 1), (3114673, 1), (2991705793, 1), (4324837508111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5653
  · exact FacP7.primeP3114673
  · exact FacP12.primeP2991705793
  · exact FacP16.primeP4324837508111

private theorem hprime_12346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (270423628819, 1), (204557294282598640169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP270423628819
  · exact FacP23.primeP204557294282598640169

private theorem hprime_12347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (67, 1), (11483, 1), (2762575337, 1), (1788186984564229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP11483
  · exact FacP12.primeP2762575337
  · exact FacP19.primeP1788186984564229

private theorem hprime_12348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2709360948267780781284652854118039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2709360948267780781284652854118039

private theorem hprime_12349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2709179706851036874548028348201839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2709179706851036874548028348201839

private theorem hprime_12350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (2172485235297515607600269054597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP28.primeP2172485235297515607600269054597

private theorem hprime_12351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7121, 1), (346331, 1), (15922774433, 1), (9853749417139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7121
  · exact FacP4.primeP346331
  · exact FacP13.primeP15922774433
  · exact FacP16.primeP9853749417139

private theorem hprime_12352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (441971539, 1), (1013069663, 1), (99163279055117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP11.primeP441971539
  · exact FacP11.primeP1013069663
  · exact FacP17.primeP99163279055117

private theorem hprime_12353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (23801, 1), (20935531, 1), (776375320188703528367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23801
  · exact FacP8.primeP20935531
  · exact FacP23.primeP776375320188703528367

private theorem hprime_12354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (151, 1), (907, 1), (49050497800417905432715229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP907
  · exact FacP26.primeP49050497800417905432715229

private theorem hprime_12355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (593, 1), (106166561772553798148371321111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP28.primeP106166561772553798148371321111

private theorem hprime_12356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5306711, 1), (4124564394857, 1), (123669834309407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5306711
  · exact FacP16.primeP4124564394857
  · exact FacP18.primeP123669834309407

private theorem hprime_12357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1283, 1), (42855460868110722014273019037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP28.primeP42855460868110722014273019037

private theorem hprime_12358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2706507100120212854132380941981409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2706507100120212854132380941981409

private theorem hprime_12359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2705918397991337476294440864166559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2705918397991337476294440864166559

private theorem hprime_12360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2705827834116391560371614007176459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2705827834116391560371614007176459

private theorem hprime_12361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (2219599664598559465430392117711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP28.primeP2219599664598559465430392117711

private theorem hprime_12362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (118687, 1), (173984042939866352491363687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP3.primeP118687
  · exact FacP26.primeP173984042939866352491363687

private theorem hprime_12363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (122839, 1), (2094702569244818973514609607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP122839
  · exact FacP27.primeP2094702569244818973514609607

private theorem hprime_12364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3795499, 1), (24571391816725835289054829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP3795499
  · exact FacP26.primeP24571391816725835289054829

private theorem hprime_12365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (65954943312162715997856144084529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP65954943312162715997856144084529

private theorem hprime_12366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2704016874884659051609795084795259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2704016874884659051609795084795259

private theorem hprime_12367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5023, 1), (538309046951310315878248068793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5023
  · exact FacP28.primeP538309046951310315878248068793

private theorem hprime_12368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (488287, 1), (28905528138983, 1), (112963172848459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP488287
  · exact FacP17.primeP28905528138983
  · exact FacP18.primeP112963172848459

private theorem hprime_12369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3478181599, 1), (61374228749, 1), (12664589574239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3478181599
  · exact FacP14.primeP61374228749
  · exact FacP16.primeP12664589574239

private theorem hprime_12370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (303773891, 1), (694582827067, 1), (753700395011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP10.primeP303773891
  · exact FacP15.primeP694582827067
  · exact FacP15.primeP753700395011

private theorem hprime_12371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (916540459, 1), (219134565973, 1), (13457972493187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP916540459
  · exact FacP14.primeP219134565973
  · exact FacP17.primeP13457972493187

private theorem hprime_12372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (4088742894545903074367365604819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP29.primeP4088742894545903074367365604819

private theorem hprime_12373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (859, 1), (10522340841142905580423950179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP27.primeP10522340841142905580423950179

private theorem hprime_12374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (72469863673033, 1), (1285920154238914237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP72469863673033
  · exact FacP21.primeP1285920154238914237

private theorem hprime_12375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (10193, 1), (590412613429206258472954727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP1.primeP10193
  · exact FacP27.primeP590412613429206258472954727

private theorem hprime_12376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (858943, 1), (34568173770836153511122693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP858943
  · exact FacP26.primeP34568173770836153511122693

private theorem hprime_12377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (27884509, 1), (192622736144888945964007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP8.primeP27884509
  · exact FacP25.primeP192622736144888945964007

private theorem hprime_12378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (337, 1), (383, 1), (571, 1), (78186977233, 1), (2454660385483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP337
  · exact FacP0.primeP383
  · exact FacP0.primeP571
  · exact FacP14.primeP78186977233
  · exact FacP16.primeP2454660385483

private theorem hprime_12379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (87143138884499422475628998970719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP87143138884499422475628998970719

private theorem hprime_12380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 2), (281, 1), (5345141, 1), (49695623836378343431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP7.primeP5345141
  · exact FacP22.primeP49695623836378343431

private theorem hprime_12381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (277, 1), (329557, 1), (15068412113, 1), (65123296670161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP4.primeP329557
  · exact FacP13.primeP15068412113
  · exact FacP17.primeP65123296670161

private theorem hprime_12382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (331, 1), (102949518303769, 1), (6096735998037427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP17.primeP102949518303769
  · exact FacP19.primeP6096735998037427

private theorem hprime_12383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (12731561233, 1), (600887316861667074761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP13.primeP12731561233
  · exact FacP23.primeP600887316861667074761

private theorem hprime_12384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2887657, 1), (1823458909967, 1), (512836252929031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP2887657
  · exact FacP16.primeP1823458909967
  · exact FacP18.primeP512836252929031

private theorem hprime_12385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (467, 1), (18139157853899, 1), (2110713687408133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP467
  · exact FacP17.primeP18139157853899
  · exact FacP19.primeP2110713687408133

private theorem hprime_12386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2699582586817760173185820375198759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2699582586817760173185820375198759

private theorem hprime_12387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (569, 1), (2736137533, 1), (13234564164069056947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP569
  · exact FacP12.primeP2736137533
  · exact FacP22.primeP13234564164069056947

private theorem hprime_12388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (385590044720560079006906555934437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP385590044720560079006906555934437

private theorem hprime_12389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (857, 1), (1778471, 1), (136219203538201708837669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP6.primeP1778471
  · exact FacP25.primeP136219203538201708837669

private theorem hprime_12390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (449, 1), (1107113574687171523493006309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP89
  · exact FacP0.primeP449
  · exact FacP27.primeP1107113574687171523493006309

private theorem hprime_12391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (2999, 1), (119684971841, 1), (6323224243491209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP2999
  · exact FacP14.primeP119684971841
  · exact FacP19.primeP6323224243491209

private theorem hprime_12392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (149, 1), (172633, 1), (82150047101, 1), (11715166316963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP149
  · exact FacP4.primeP172633
  · exact FacP14.primeP82150047101
  · exact FacP16.primeP11715166316963

private theorem hprime_12393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (73237, 1), (56500797137, 1), (38355038797744393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP73237
  · exact FacP14.primeP56500797137
  · exact FacP20.primeP38355038797744393

private theorem hprime_12394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3989, 1), (49523, 1), (38903505731, 1), (351048914691337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3989
  · exact FacP2.primeP49523
  · exact FacP13.primeP38903505731
  · exact FacP18.primeP351048914691337

private theorem hprime_12395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (1663, 1), (2791905689809458860256057503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1663
  · exact FacP27.primeP2791905689809458860256057503

private theorem hprime_12396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (34303, 1), (56046724255863153821268121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP2.primeP34303
  · exact FacP26.primeP56046724255863153821268121

private theorem hprime_12397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7392967, 1), (364825212740671024368389917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7392967
  · exact FacP27.primeP364825212740671024368389917

private theorem hprime_12398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11737289216651981, 1), (229769366906531339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP11737289216651981
  · exact FacP20.primeP229769366906531339

private theorem hprime_12399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (56334307, 1), (25388160353, 1), (38433111846671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP56334307
  · exact FacP13.primeP25388160353
  · exact FacP17.primeP38433111846671

def facTablePart_30 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2430277282921, Q := 2250922652160, lo := 677125, hi := 1354246, k := 12131930248165, N0 := 67483221404428986471045278338687659035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (37875713, 1), (73883544595384334722601593, 1)], hprime := hprime_12000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430237291029, Q := 2250885611520, lo := 677156, hi := 1354308, k := 12131174484065, N0 := 67481000452056805597623539940626757535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (354083447, 1), (7902938857630442294294147, 1)], hprime := hprime_12001, heq := rfl },
  { C := 3380195, D := 1824768, P := 2429817376163, Q := 2250496684800, lo := 677482, hi := 1354961, k := 12123238961015, N0 := 67457682658715197344421874082254286985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (3416891, 1), (121356121, 1), (8318221608120659, 1)], hprime := hprime_12002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2429617416703, Q := 2250311481600, lo := 677637, hi := 1355272, k := 12119460140515, N0 := 67446580363822816984709366674732755485, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (1693, 1), (12421214736893416410109343231, 1)], hprime := hprime_12003, heq := rfl },
  { C := 3380195, D := 1824768, P := 192621072991, Q := 178405624320, lo := 677705, hi := 1355408, k := 960739502275, N0 := 423927652642380577513461681925560125, pe := [(5, 3), (7, 1), (3227314933, 1), (230576454007, 1), (651069558493, 1)], hprime := hprime_12004, heq := rfl },
  { C := 3380195, D := 1824768, P := 2429497441027, Q := 2250200359680, lo := 677731, hi := 1355458, k := 12117192848215, N0 := 67439919425459570814641183933825698985, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (1553, 1), (2593, 1), (97441, 1), (1908631, 1), (12920944336789, 1)], hprime := hprime_12005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2429397461297, Q := 2250107758080, lo := 677808, hi := 1355614, k := 12115303437965, N0 := 67434368894755511636633976375760677235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (69032251, 1), (40508111437761260086866739, 1)], hprime := hprime_12006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2429217497783, Q := 2249941075200, lo := 677949, hi := 1355894, k := 12111902499515, N0 := 67424378515114194051280112507226332485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (721321, 1), (24934303, 1), (155454707156494502353, 1)], hprime := hprime_12007, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836757613749, Q := 1701202513920, lo := 6780648, hi := 13561293, k := 915635240065, N0 := 38546706013289232900113367080246641535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (8338751, 1), (4970931367, 1), (44683834740179, 1)], hprime := hprime_12008, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428777586971, Q := 2249533628160, lo := 678291, hi := 1356580, k := 12103589094415, N0 := 67399960702791961014941404320175692785, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (347, 1), (3613, 1), (4451, 1), (1096559, 1), (2837000854963481, 1)], hprime := hprime_12009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428737595079, Q := 2249496587520, lo := 678323, hi := 1356642, k := 12102833330315, N0 := 67397741120957849034517546245883111285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (79035259, 1), (35362030470845242879053301, 1)], hprime := hprime_12010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428617619403, Q := 2249385465600, lo := 678416, hi := 1356829, k := 12100566038015, N0 := 67391082594741604116125632874808297985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (41641, 1), (2314174045548961788604251551, 1)], hprime := hprime_12011, heq := rfl },
  { C := 3380195, D := 1824768, P := 134792116813, Q := 124844448960, lo := 678428, hi := 1356853, k := 671588964025, N0 := 207593206672326691321361043519285575, pe := [(5, 2), (7, 2), (23, 1), (7367993138325703329950702520649, 1)], hprime := hprime_12012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428377668051, Q := 2249163221760, lo := 678603, hi := 1357204, k := 12096031453415, N0 := 67377766529096523882300279965771861785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (109, 1), (41171903, 1), (9292383026606861383451, 1)], hprime := hprime_12013, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836717621857, Q := 1701165473280, lo := 6786102, hi := 13572200, k := 914879475965, N0 := 38545027465063197119532745616736063235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1453, 1), (8397387286353857489174286023, 1)], hprime := hprime_12014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428237696429, Q := 2249033579520, lo := 678713, hi := 1357422, k := 12093386279065, N0 := 67369999431742104288464551045704562535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2793696845604068185298136058291709, 1)], hprime := hprime_12015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428177708591, Q := 2248978018560, lo := 678760, hi := 1357516, k := 12092252632915, N0 := 67366670812786874208977598112338266285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (229, 1), (61923587758438103687074286743, 1)], hprime := hprime_12016, heq := rfl },
  { C := 3380195, D := 1824768, P := 2428137716699, Q := 2248940977920, lo := 678791, hi := 1357579, k := 12091496868815, N0 := 67364451779167989785752892167553012785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (1102829370602355190330726136623, 1)], hprime := hprime_12017, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836697625911, Q := 1701146952960, lo := 6788832, hi := 13577661, k := 914501593915, N0 := 38544188204655559918172413688218457285, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (89, 1), (419, 1), (23831, 1), (19764414274431377323369, 1)], hprime := hprime_12018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427697805887, Q := 2248533530880, lo := 679135, hi := 1358267, k := 12083183463715, N0 := 67340044821507262381957396144747467485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41678428191722661241970159246117, 1)], hprime := hprime_12019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427637818049, Q := 2248477969920, lo := 679182, hi := 1358360, k := 12082049817565, N0 := 67336716942642589504689298586216064035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1447, 1), (803059, 1), (423948589, 1), (5668073757139697, 1)], hprime := hprime_12020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427577830211, Q := 2248422408960, lo := 679229, hi := 1358454, k := 12080916171415, N0 := 67333389146010200761001073847110759785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (16831, 1), (77003, 1), (837309187985731447331, 1)], hprime := hprime_12021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427477850481, Q := 2248329807360, lo := 679307, hi := 1358611, k := 12079026761165, N0 := 67327843001027962040587083325104362035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (1476440351226171396918653453899, 1)], hprime := hprime_12022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427397866697, Q := 2248255726080, lo := 679370, hi := 1358736, k := 12077515232965, N0 := 67323406249506739331415636546351442235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (241, 1), (311, 1), (855838074029, 1), (1892264945336317, 1)], hprime := hprime_12023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427297886967, Q := 2248163124480, lo := 679448, hi := 1358893, k := 12075625822715, N0 := 67317860515685921278901010121475540485, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (2579, 1), (424019, 1), (4566616811173758498721, 1)], hprime := hprime_12024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2427237899129, Q := 2248107563520, lo := 679495, hi := 1358987, k := 12074492176565, N0 := 67314533185036475958832064692451465035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (331, 1), (353, 1), (2447, 1), (214940801, 1), (6488853970307747, 1)], hprime := hprime_12025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426977951831, Q := 2247866799360, lo := 679699, hi := 1359394, k := 12069579709915, N0 := 67300115702461940671011831524493173285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (3063445564758052656624613696969, 1)], hprime := hprime_12026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426817984263, Q := 2247718636800, lo := 679824, hi := 1359645, k := 12066556653515, N0 := 67291244172994314458585885633213714485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3229, 1), (18545533793587, 1), (6656805515498599, 1)], hprime := hprime_12027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426797988317, Q := 2247700116480, lo := 679840, hi := 1359677, k := 12066178771465, N0 := 67290135272927003248822578806516831735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (2676539, 1), (9225971649426403903253927, 1)], hprime := hprime_12028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426638020749, Q := 2247551953920, lo := 679965, hi := 1359928, k := 12063155715065, N0 := 67281264401317650105035615470646166535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (619, 1), (6378978103, 1), (4231054764857040311, 1)], hprime := hprime_12029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426398069397, Q := 2247329710080, lo := 680154, hi := 1360305, k := 12058621130465, N0 := 67267959190334075503753474725854824735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (43624394189, 1), (9134684180395301343743, 1)], hprime := hprime_12030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426318085613, Q := 2247255628800, lo := 680217, hi := 1360430, k := 12057109602265, N0 := 67263524412387672000498975613328285735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3463, 1), (292975041419, 1), (2749218370281103537, 1)], hprime := hprime_12031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426278093721, Q := 2247218588160, lo := 680248, hi := 1360493, k := 12056353838165, N0 := 67261307078235993004591641270015749035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1249, 1), (20870450339971584253271851163, 1)], hprime := hprime_12032, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836597646181, Q := 1701054351360, lo := 6802517, hi := 13605030, k := 912612183665, N0 := 38539992039671180800670542078007259535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (241, 1), (397, 1), (198829, 1), (4783721, 1), (408416029320191, 1)], hprime := hprime_12033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2426098130207, Q := 2247051905280, lo := 680390, hi := 1360776, k := 12052952899715, N0 := 67251329526831000257697937231952879485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (1814364403493, 1), (690190336751092049, 1)], hprime := hprime_12034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425978154531, Q := 2246940783360, lo := 680484, hi := 1360965, k := 12050685607415, N0 := 67244678237055759094334831970374795785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (13736453352533020470331474486553, 1)], hprime := hprime_12035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425898170747, Q := 2246866702080, lo := 680547, hi := 1361091, k := 12049174079215, N0 := 67240244226610674171159145839158515985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (593, 1), (71161, 1), (209953, 1), (7676077286903058491, 1)], hprime := hprime_12036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425838182909, Q := 2246811141120, lo := 680594, hi := 1361185, k := 12048040433065, N0 := 67236918814714525301287232863410088535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13903, 1), (28454932389157, 1), (1006830623036897, 1)], hprime := hprime_12037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425798191017, Q := 2246774100480, lo := 680625, hi := 1361248, k := 12047284668965, N0 := 67234701919135028351139220223703414235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (45893, 1), (60751886626542137910104076773, 1)], hprime := hprime_12038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425718207233, Q := 2246700019200, lo := 680688, hi := 1361374, k := 12045773140765, N0 := 67230268237619079962283025370191531235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 2), (659, 1), (953, 1), (1264573, 1), (7640047, 1), (9643257551, 1)], hprime := hprime_12039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425678215341, Q := 2246662978560, lo := 680720, hi := 1361437, k := 12045017376665, N0 := 67228051451682628523574843156386322535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (5591, 1), (61583, 1), (6310826888492623128791, 1)], hprime := hprime_12040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425538243719, Q := 2246533336320, lo := 680830, hi := 1361657, k := 12042372202315, N0 := 67220292988718042955625760276059439285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (31333, 1), (385001, 1), (651869, 1), (512992390205237, 1)], hprime := hprime_12041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425418268043, Q := 2246422214400, lo := 680925, hi := 1361846, k := 12040104910015, N0 := 67213643233945438952420280977101873985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (43051, 1), (853739, 1), (80335657, 1), (7932434489597, 1)], hprime := hprime_12042, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836537658343, Q := 1700998790400, lo := 6810755, hi := 13621506, k := 911478537515, N0 := 38537474450323598841609249537782006485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (74772487, 1), (240139803535866137102873, 1)], hprime := hprime_12043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2425018349123, Q := 2246051808000, lo := 681240, hi := 1362477, k := 12032547269015, N0 := 67191479760302745022931675875108410985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (943421, 1), (116649149, 1), (377889672233222473, 1)], hprime := hprime_12044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424838385609, Q := 2245885125120, lo := 681382, hi := 1362761, k := 12029146330565, N0 := 67181507389531652691569959460889791035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4591, 1), (358867549, 1), (1690911962335040930851, 1)], hprime := hprime_12045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424718409933, Q := 2245774003200, lo := 681477, hi := 1362951, k := 12026879038265, N0 := 67174859553512345138561512615207873735, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (10607, 1), (259397, 1), (3363531407724431566291, 1)], hprime := hprime_12046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424698413987, Q := 2245755482880, lo := 681493, hi := 1362982, k := 12026501156215, N0 := 67173751612821682153896722015148814985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83, 1), (1869929, 1), (21495286231, 1), (64227725648459, 1)], hprime := hprime_12047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424598434257, Q := 2245662881280, lo := 681572, hi := 1363140, k := 12024611745965, N0 := 67168212046422174119872557047230353235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (5779, 1), (1122868562143, 1), (2733979489289641, 1)], hprime := hprime_12048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424418470743, Q := 2245496198400, lo := 681714, hi := 1363425, k := 12021210807515, N0 := 67158241402529048593688169840959816485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4231, 1), (10790440855547944293752895829, 1)], hprime := hprime_12049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424338486959, Q := 2245422117120, lo := 681777, hi := 1363551, k := 12019699279315, N0 := 67153810242803146967948074783181642285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (6197, 1), (72607919, 1), (22024780409867789173, 1)], hprime := hprime_12050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424298495067, Q := 2245385076480, lo := 681809, hi := 1363614, k := 12018943515215, N0 := 67151594717761718910797942467243287985, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (857, 1), (6949, 1), (3515720083906687615781531, 1)], hprime := hprime_12051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424178519391, Q := 2245273954560, lo := 681904, hi := 1363804, k := 12016676222915, N0 := 67144948361923525762227206371231156285, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (1949, 1), (2129, 1), (101044369, 1), (22210343375493809, 1)], hprime := hprime_12052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2424038547769, Q := 2245144312320, lo := 682014, hi := 1364026, k := 12014031048565, N0 := 67137194695842181319770704624093393035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1663, 1), (2753, 1), (2608329137, 1), (587252080443779, 1)], hprime := hprime_12053, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423998555877, Q := 2245107271680, lo := 682046, hi := 1364089, k := 12013275284465, N0 := 67134979444908367041220148372908702735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9221, 1), (13186870483, 1), (22895062387440599723, 1)], hprime := hprime_12054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423978559931, Q := 2245088751360, lo := 682062, hi := 1364121, k := 12012897402415, N0 := 67133871833146840590874849050554040785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (227655667, 1), (4737922567367495454917, 1)], hprime := hprime_12055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423918572093, Q := 2245033190400, lo := 682109, hi := 1364216, k := 12011763756265, N0 := 67130549052683783995558866296440787735, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (4507, 1), (58824832483, 1), (42509668921012427, 1)], hprime := hprime_12056, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836457674559, Q := 1700924709120, lo := 6821771, hi := 13643539, k := 909967009315, N0 := 38534117792443709326207328314366712285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (326707, 1), (4891023107289519237374335637, 1)], hprime := hprime_12057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423698616687, Q := 2244829466880, lo := 682283, hi := 1364564, k := 12007607053715, N0 := 67118366227862118511139174764226597485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131791687, 1), (21118647099964969653558697, 1)], hprime := hprime_12058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423638628849, Q := 2244773905920, lo := 682331, hi := 1364659, k := 12006473407565, N0 := 67115043831149721205862598500768474035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1437646339, 1), (10585576217, 1), (509414845477, 1)], hprime := hprime_12059, heq := rfl },
  { C := 3380195, D := 1824768, P := 131934216671, Q := 122197299840, lo := 6824372, hi := 13648742, k := 65348643395, N0 := 198883365016207307759702254725289405, pe := [(5, 1), (7, 1), (23, 1), (247060080765474916471679819534521, 1)], hprime := hprime_12060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423498657227, Q := 2244644263680, lo := 682442, hi := 1364881, k := 12003828233215, N0 := 67107291891946343568583425961578793985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2302043, 1), (51510345793, 1), (23467917352160161, 1)], hprime := hprime_12061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423438669389, Q := 2244588702720, lo := 682490, hi := 1364976, k := 12002694587065, N0 := 67103969769341560041906425762874334535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (281, 1), (883, 1), (1013, 1), (124593021979, 1), (2167239470569, 1)], hprime := hprime_12062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423278701821, Q := 2244440540160, lo := 682616, hi := 1365230, k := 11999671530665, N0 := 67095111177753304179380470127967816535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (2969367971008417473962718666757, 1)], hprime := hprime_12063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423218713983, Q := 2244384979200, lo := 682664, hi := 1365325, k := 11998537884515, N0 := 67091789356666895809163003600492387485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32147419135340237, 1), (86543807076959147, 1)], hprime := hprime_12064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2423078742361, Q := 2244255336960, lo := 682775, hi := 1365547, k := 11995892710165, N0 := 67084038760590825687021753778595661035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2579, 1), (109987, 1), (20839784629, 1), (16227365272913, 1)], hprime := hprime_12065, heq := rfl },
  { C := 3380195, D := 1824768, P := 2422798799117, Q := 2243996052480, lo := 682997, hi := 1365992, k := 11990602361465, N0 := 67068538911565992957877176852095161735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (255361, 1), (473531825448846751571153963, 1)], hprime := hprime_12066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2422598839657, Q := 2243810849280, lo := 683156, hi := 1366310, k := 11986823540965, N0 := 67057468687264424694315069020752318235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (83, 1), (1187, 1), (20489867, 1), (22581984422283507007, 1)], hprime := hprime_12067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2422298900467, Q := 2243533044480, lo := 683395, hi := 1366787, k := 11981155310215, N0 := 67040865063984658415219257678448452985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2780048312833699291528893123717539, 1)], hprime := hprime_12068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2422238912629, Q := 2243477483520, lo := 683443, hi := 1366882, k := 11980021664065, N0 := 67037544586025557560139713868265977535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (599, 1), (5361069881, 1), (29850701664552969559, 1)], hprime := hprime_12069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2422118936953, Q := 2243366361600, lo := 683538, hi := 1367073, k := 11977754371765, N0 := 67030903876804208250720244706179324235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8543, 1), (99689, 1), (712660046401, 1), (4579813065407, 1)], hprime := hprime_12070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2422078945061, Q := 2243329320960, lo := 683570, hi := 1367137, k := 11976998607665, N0 := 67028690380159122155206975269418083535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26876387, 1), (1319493677, 1), (78378196939837891, 1)], hprime := hprime_12071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421938973439, Q := 2243199678720, lo := 683682, hi := 1367360, k := 11974353433315, N0 := 67020943429714315288440087108745088285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (257, 1), (39341, 1), (45265661479, 1), (40755817868617, 1)], hprime := hprime_12072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421779005871, Q := 2243051516160, lo := 683809, hi := 1367615, k := 11971330376915, N0 := 67012090320278334997905652768911850285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (396979297534304878397592800976937, 1)], hprime := hprime_12073, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421519058573, Q := 2242810752000, lo := 684016, hi := 1368030, k := 11966417910265, N0 := 66997705264634509718415268061312009735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2778258563741841580693148167584989, 1)], hprime := hprime_12074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421479066681, Q := 2242773711360, lo := 684048, hi := 1368093, k := 11965662146165, N0 := 66995492316204651180101150754058097035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (16963, 1), (25636325543, 1), (120538007172104017, 1)], hprime := hprime_12075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421239115329, Q := 2242551467520, lo := 684240, hi := 1368476, k := 11961127561565, N0 := 66982215393126818530295259891844880035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13591, 1), (288689, 1), (2848421, 1), (5507309, 1), (45128091719, 1)], hprime := hprime_12076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421219119383, Q := 2242532947200, lo := 684256, hi := 1368508, k := 11960749679515, N0 := 66981109042260315461508010467357072485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (13502680781, 1), (4198063343647449904531, 1)], hprime := hprime_12077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2421119139653, Q := 2242440345600, lo := 684336, hi := 1368668, k := 11958860269265, N0 := 66975577424981607006871551377294866735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31623821, 1), (87824332399286732078794409, 1)], hprime := hprime_12078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420979168031, Q := 2242310703360, lo := 684447, hi := 1368892, k := 11956215094915, N0 := 66967833544542074460419915141862908285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (587, 1), (719, 1), (25884811, 1), (6199877898882497953, 1)], hprime := hprime_12079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420799204517, Q := 2242144020480, lo := 684591, hi := 1369179, k := 11952814156465, N0 := 66957877784692377112192508251716326735, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (6862949410847, 1), (4445925942232046257, 1)], hprime := hprime_12080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420699224787, Q := 2242051418880, lo := 684671, hi := 1369339, k := 11950924746215, N0 := 66952347126790316882654565388291944985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1323649, 1), (5209307, 1), (402648190711458113273, 1)], hprime := hprime_12081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420519261273, Q := 2241884736000, lo := 684815, hi := 1369627, k := 11947523807765, N0 := 66942392518192597404545377970110752235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (32869, 1), (11842659162349, 1), (1018779510785167, 1)], hprime := hprime_12082, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420439277489, Q := 2241810654720, lo := 684879, hi := 1369755, k := 11946012279565, N0 := 66937968485264654022394260595927842035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2187111799, 1), (1269153868711859959158791, 1)], hprime := hprime_12083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420339297759, Q := 2241718053120, lo := 684959, hi := 1369915, k := 11944122869315, N0 := 66932438649685435128655045926764452285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41426150596603609649444079164677, 1)], hprime := hprime_12084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420199326137, Q := 2241588410880, lo := 685071, hi := 1370140, k := 11941477694965, N0 := 66924697263625187967459551880590836235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39089, 1), (70997750529267352325174703001, 1)], hprime := hprime_12085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420099346407, Q := 2241495809280, lo := 685151, hi := 1370300, k := 11939588284715, N0 := 66919167976261196630919489340934774485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (53082653847439, 1), (7468142552915332543, 1)], hprime := hprime_12086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2420079350461, Q := 2241477288960, lo := 685167, hi := 1370332, k := 11939210402665, N0 := 66918062146199159741471434439478928535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (839, 1), (7880225105213, 1), (805596891694447, 1)], hprime := hprime_12087, heq := rfl },
  { C := 3380195, D := 1824768, P := 1836237719153, Q := 1700720985600, lo := 6852255, hi := 13704506, k := 905810306765, N0 := 38524887737069951050000879128047229235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (118548289, 1), (1405091651, 1), (330716736911719, 1)], hprime := hprime_12088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419599447757, Q := 2241032801280, lo := 685552, hi := 1371102, k := 11930141233465, N0 := 66891524965786412180713877452075265735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (95650189059301210694036302275841, 1)], hprime := hprime_12089, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419439480189, Q := 2240884638720, lo := 685681, hi := 1371358, k := 11927118177065, N0 := 66882680408507981782486216332556344535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1117, 1), (38851, 1), (369829, 1), (4705417, 1), (36725857787239, 1)], hprime := hprime_12090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419319504513, Q := 2240773516800, lo := 685777, hi := 1371551, k := 11924850884765, N0 := 66876047374299818273854876983572283235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2773213658482264908722988885903889, 1)], hprime := hprime_12091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419299508567, Q := 2240754996480, lo := 685793, hi := 1371583, k := 11924473002715, N0 := 66874941900577679296586270966296200485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16901, 1), (9651944774362622058296391467, 1)], hprime := hprime_12092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419239520729, Q := 2240699435520, lo := 685841, hi := 1371680, k := 11923339356565, N0 := 66871625534232785120500368127418685035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (191, 1), (1019, 1), (1095982729180102515761952617, 1)], hprime := hprime_12093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419139540999, Q := 2240606833920, lo := 685922, hi := 1371840, k := 11921449946315, N0 := 66866098439729704012756914105791935285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2953, 1), (536339760119, 1), (1750714290293636537, 1)], hprime := hprime_12094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2419019565323, Q := 2240495712000, lo := 686018, hi := 1372033, k := 11919182654015, N0 := 66859466227844381839924302951068865985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (193, 1), (229, 1), (106441, 1), (144667, 1), (140477389484155049, 1)], hprime := hprime_12095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418899589647, Q := 2240384590080, lo := 686115, hi := 1372226, k := 11916915361715, N0 := 66852834344888196201411183074050193485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89427453592514625753494589867169, 1)], hprime := hprime_12096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418819605863, Q := 2240310508800, lo := 686179, hi := 1372355, k := 11915403833515, N0 := 66848413272322481628135487199206854485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (1286773, 1), (4387533093360548933373073, 1)], hprime := hprime_12097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418719626133, Q := 2240217907200, lo := 686259, hi := 1372516, k := 11913514423265, N0 := 66842887137196048745490549404217928735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (281, 1), (108727, 1), (1859629, 1), (2292491, 1), (5909723173, 1)], hprime := hprime_12098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418699630187, Q := 2240199386880, lo := 686276, hi := 1372548, k := 11913136541215, N0 := 66841781937581523546821519451695509985, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (277, 1), (38485193, 1), (464356171, 1), (1860242653369, 1)], hprime := hprime_12099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418579654511, Q := 2240088264960, lo := 686372, hi := 1372741, k := 11910869248915, N0 := 66835150931769701999827042981888562285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (21429893, 1), (503227702619269334179859, 1)], hprime := hprime_12100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418539662619, Q := 2240051224320, lo := 686404, hi := 1372806, k := 11910113484815, N0 := 66832940669594458491788771109220556785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (10534987979, 1), (304830532168253012767, 1)], hprime := hprime_12101, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418339703159, Q := 2239866021120, lo := 686565, hi := 1373128, k := 11906334664315, N0 := 66821889906933468508796563875387857285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10160752315547, 1), (272712863419296840997, 1)], hprime := hprime_12102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418279715321, Q := 2239810460160, lo := 686614, hi := 1373225, k := 11905201018165, N0 := 66818574856305120469988626147327929035, pe := [(5, 1), (7, 4), (13, 1), (17, 1), (31, 2), (53, 1), (557, 1), (25409, 1), (34938217553746430923, 1)], hprime := hprime_12103, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418239723429, Q := 2239773419520, lo := 686646, hi := 1373289, k := 11904445254065, N0 := 66816364868237490740549930339413587535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1061, 1), (19934663009477593936175092699, 1)], hprime := hprime_12104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418179735591, Q := 2239717858560, lo := 686694, hi := 1373386, k := 11903311607915, N0 := 66813049954662949591041780643730491285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (467, 1), (2447, 1), (3301, 1), (816992303208910480109, 1)], hprime := hprime_12105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2418119747753, Q := 2239662297600, lo := 686743, hi := 1373482, k := 11902177961765, N0 := 66809735123320692575113503767473494235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2770463824313526542613041831535289, 1)], hprime := hprime_12106, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417979776131, Q := 2239532655360, lo := 686856, hi := 1373708, k := 11899532787415, N0 := 66802000836647642279647029798419775785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2770143099176763105106656844222259, 1)], hprime := hprime_12107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417739824779, Q := 2239310411520, lo := 687049, hi := 1374096, k := 11894998202815, N0 := 66788743101102774131811463468963038785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (28784791771, 1), (4183358426521153545223, 1)], hprime := hprime_12108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417679836941, Q := 2239254850560, lo := 687098, hi := 1374192, k := 11893864556665, N0 := 66785428872797267428802253935164102535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1617247, 1), (8777533, 1), (15007290021814819643, 1)], hprime := hprime_12109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417619849103, Q := 2239199289600, lo := 687146, hi := 1374289, k := 11892730910515, N0 := 66782114726724044859372917220791265485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (20771, 1), (966480811799, 1), (1662050314546177, 1)], hprime := hprime_12110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417579857211, Q := 2239162248960, lo := 687178, hi := 1374354, k := 11891975146415, N0 := 66779905341693165442853288755334984785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5479, 1), (154577999, 1), (226273571, 1), (2064323138407, 1)], hprime := hprime_12111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417439885589, Q := 2239032606720, lo := 687292, hi := 1374580, k := 11889329972065, N0 := 66772172781898081952564143994229349535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1899753819159401, 1), (208215413604172987, 1)], hprime := hprime_12112, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417339905859, Q := 2238940005120, lo := 687372, hi := 1374742, k := 11887440561815, N0 := 66766649799009207523814330943907559785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (16073, 1), (147779, 1), (6414039433, 1), (421651601999, 1)], hprime := hprime_12113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417319909913, Q := 2238921484800, lo := 687389, hi := 1374774, k := 11887062679765, N0 := 66765545229842194015924325940318568235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3434383301, 1), (806150949577244483719189, 1)], hprime := hprime_12114, heq := rfl },
  { C := 3380195, D := 1824768, P := 2417219930183, Q := 2238828883200, lo := 687469, hi := 1374936, k := 11885173269515, N0 := 66760022521060933365774088954750442485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2857, 1), (968989269798191409799431756127, 1)], hprime := hprime_12115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416899995047, Q := 2238532558080, lo := 687728, hi := 1375453, k := 11879127156715, N0 := 66742351387963536445450956563552958485, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (631, 1), (2749, 1), (3319, 1), (28254372947, 1), (100677055993, 1)], hprime := hprime_12116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416780019371, Q := 2238421436160, lo := 687825, hi := 1375648, k := 11876859864415, N0 := 66735725316088762913248849259311962785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (58063997, 1), (72891121819, 1), (3319122870929, 1)], hprime := hprime_12117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416620051803, Q := 2238273273600, lo := 687955, hi := 1375907, k := 11873836808015, N0 := 66726891065256610590365248174530807985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (6774894527, 1), (2445651746619162943171, 1)], hprime := hprime_12118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416420092343, Q := 2238088070400, lo := 688117, hi := 1376231, k := 11870057987515, N0 := 66715849074039261522559475012815356485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2039, 1), (12379, 1), (3535715144439239060621149, 1)], hprime := hprime_12119, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416380100451, Q := 2238051029760, lo := 688149, hi := 1376296, k := 11869302223415, N0 := 66713640785438837220438150806373731785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (26189, 1), (231019, 1), (729173, 1), (58505569, 1), (824498029, 1)], hprime := hprime_12120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416300116667, Q := 2237976948480, lo := 688214, hi := 1376426, k := 11867790695215, N0 := 66709224317881034127635332819391947985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2766295845651297289141004885730539, 1)], hprime := hprime_12121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416180140991, Q := 2237865826560, lo := 688312, hi := 1376620, k := 11865523402915, N0 := 66702599890651943267030681903672936285, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (367, 1), (1361, 1), (14926479765696297653465867, 1)], hprime := hprime_12122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416140149099, Q := 2237828785920, lo := 688344, hi := 1376685, k := 11864767638815, N0 := 66700391821337609987789018549034242785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (68059, 1), (40640173672621878418669800001, 1)], hprime := hprime_12123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2416020173423, Q := 2237717664000, lo := 688441, hi := 1376880, k := 11862500346515, N0 := 66693767832680701172943689336921093485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (2392631777, 1), (4395075827046622238089, 1)], hprime := hprime_12124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415940189639, Q := 2237643582720, lo := 688506, hi := 1377010, k := 11860988818315, N0 := 66689352022981171148779853905348103285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2320091, 1), (62735102382261865532942071, 1)], hprime := hprime_12125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415900197747, Q := 2237606542080, lo := 688539, hi := 1377075, k := 11860233054215, N0 := 66687144172952928892417851402512340985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (23, 1), (53, 1), (821, 1), (71983, 1), (55336913, 1), (308952723506233, 1)], hprime := hprime_12126, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835997767801, Q := 1700498741760, lo := 6885830, hi := 13771658, k := 901275722165, N0 := 38514819846648147221151893549929193035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (228161605679026967335990601877487, 1)], hprime := hprime_12127, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415540270719, Q := 2237273176320, lo := 688831, hi := 1377660, k := 11853431177315, N0 := 66667275167344431256757285265512464285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (86722926091, 1), (1099242517208700569681, 1)], hprime := hprime_12128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415520274773, Q := 2237254656000, lo := 688848, hi := 1377692, k := 11853053295265, N0 := 66666171420500259084666008456184464735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (654697, 1), (1768673, 1), (2387428376480858601469, 1)], hprime := hprime_12129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415480282881, Q := 2237217615360, lo := 688880, hi := 1377757, k := 11852297531165, N0 := 66663963954222676118343412444003832035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (2287, 1), (1318160724683078449939544771, 1)], hprime := hprime_12130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415400299097, Q := 2237143534080, lo := 688945, hi := 1377887, k := 11850786002965, N0 := 66659549131310555697138050845544032235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2764235916703734426586690891376489, 1)], hprime := hprime_12131, heq := rfl },
  { C := 3380195, D := 1824768, P := 76634915029, Q := 70979251200, lo := 689122, hi := 1378240, k := 375900992545, N0 := 67102314573337749414910545114303455, pe := [(5, 1), (13, 1), (23, 1), (797, 1), (21121, 1), (71948011, 1), (37059940492344487, 1)], hprime := hprime_12132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415180343691, Q := 2236939810560, lo := 689124, hi := 1378245, k := 11846629300415, N0 := 66647409122098162429972140627852158785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (157, 1), (1240199809, 1), (1609087499, 1), (14976479513, 1)], hprime := hprime_12133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415120355853, Q := 2236884249600, lo := 689173, hi := 1378343, k := 11845495654265, N0 := 66644098402370112093037504722900121735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (467, 1), (379199, 1), (294451992305672101387661, 1)], hprime := hprime_12134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2415100359907, Q := 2236865729280, lo := 689189, hi := 1378376, k := 11845117772215, N0 := 66642994847401269565965931158899686985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3863, 1), (715389449707867353025725018853, 1)], hprime := hprime_12135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414940392339, Q := 2236717566720, lo := 689320, hi := 1378636, k := 11842094715815, N0 := 66634166736579665883712833924600605785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8627, 1), (320294814005115340062498208817, 1)], hprime := hprime_12136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414880404501, Q := 2236662005760, lo := 689368, hi := 1378734, k := 11840961069665, N0 := 66630856345780752081097689297352965535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (241, 1), (409589, 1), (1646546044873994750471473, 1)], hprime := hprime_12137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414680445041, Q := 2236476802560, lo := 689531, hi := 1379060, k := 11837182249165, N0 := 66619822303684202592679622013493770035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2848627087, 1), (3575618701, 1), (271224804028907, 1)], hprime := hprime_12138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414640453149, Q := 2236439761920, lo := 689564, hi := 1379125, k := 11836426485065, N0 := 66617615604907938206435838982623396535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2134306403, 1), (184904299908376844173529, 1)], hprime := hprime_12139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414620457203, Q := 2236421241600, lo := 689580, hi := 1379158, k := 11836048603015, N0 := 66616512269225186702243926270425892985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1029323, 1), (14051075931711961333783223, 1)], hprime := hprime_12140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414400501797, Q := 2236217518080, lo := 689760, hi := 1379516, k := 11831891900465, N0 := 66604376179751670469051953778711414735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (7937, 1), (82529, 1), (194767979533, 1), (503461796347, 1)], hprime := hprime_12141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414200542337, Q := 2236032314880, lo := 689923, hi := 1379843, k := 11828113079965, N0 := 66593344330516031209430495012881531235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (162440619898564552717811698876417, 1)], hprime := hprime_12142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414140554499, Q := 2235976753920, lo := 689972, hi := 1379941, k := 11826979433815, N0 := 66590034953915288387633781825222447785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1693, 1), (6933202343, 1), (9712967743, 1), (24220282087, 1)], hprime := hprime_12143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2414040574769, Q := 2235884152320, lo := 690054, hi := 1380104, k := 11825090023565, N0 := 66584519508985792870372310555626418035, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (593, 1), (1543660201, 1), (12211883429182116479, 1)], hprime := hprime_12144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413920599093, Q := 2235773030400, lo := 690152, hi := 1380300, k := 11822822731265, N0 := 66577901276588773406118078703340212735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (28871, 1), (141251262811367007246412567, 1)], hprime := hprime_12145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413800623417, Q := 2235661908480, lo := 690250, hi := 1380496, k := 11820555438965, N0 := 66571283373120890476183338128758404235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (431, 1), (31551960902523522862218581173, 1)], hprime := hprime_12146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413720639633, Q := 2235587827200, lo := 690315, hi := 1380627, k := 11819043910765, N0 := 66566871620214044375293228455539641235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3851, 1), (257785122930703, 1), (2780606363409613, 1)], hprime := hprime_12147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413440696389, Q := 2235328542720, lo := 690544, hi := 1381085, k := 11813753562065, N0 := 66551431636292060892296064071239359535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (107, 1), (257, 1), (59077, 1), (94007, 1), (229267, 1), (299213, 1), (4318399, 1)], hprime := hprime_12148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413420700443, Q := 2235310022400, lo := 690560, hi := 1381118, k := 11813375680015, N0 := 66550328848824536945303303488549183985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (944326159132711, 1), (2922408478314393149, 1)], hprime := hprime_12149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413140757199, Q := 2235050737920, lo := 690790, hi := 1381576, k := 11808085331315, N0 := 66534890783655849912503171557524550285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (12799, 1), (105309681756098592479818303, 1)], hprime := hprime_12150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2413120761253, Q := 2235032217600, lo := 690806, hi := 1381609, k := 11807707449265, N0 := 66533788133242132854810199007211206735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (353, 1), (6317581, 1), (6625039, 1), (1713225473768323, 1)], hprime := hprime_12151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412940797739, Q := 2234865534720, lo := 690954, hi := 1381904, k := 11804306510815, N0 := 66523864690680100003472810151521610785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (241, 1), (499, 1), (1035065496209, 1), (141157881876877, 1)], hprime := hprime_12152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412880809901, Q := 2234809973760, lo := 691003, hi := 1382003, k := 11803172864665, N0 := 66520557040957323986853426171810610535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2758472197427216420769372845606909, 1)], hprime := hprime_12153, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412840818009, Q := 2234772933120, lo := 691036, hi := 1382068, k := 11802417100565, N0 := 66518351986826742272207099529462221035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (197, 1), (73502490043439, 1), (183699164123879, 1)], hprime := hprime_12154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412780830171, Q := 2234717372160, lo := 691085, hi := 1382167, k := 11801283454415, N0 := 66515044474157773144887503582128052785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2580540016038613, 1), (26069827938750023, 1)], hprime := hprime_12155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412720842333, Q := 2234661811200, lo := 691134, hi := 1382265, k := 11800149808265, N0 := 66511737043721088151147780454219983735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (352931, 1), (7814860270369383863779159919, 1)], hprime := hprime_12156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412640858549, Q := 2234587729920, lo := 691200, hi := 1382396, k := 11798638280065, N0 := 66507327264389061256174618447227601535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1145792931243184661507168788787, 1)], hprime := hprime_12157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412540878819, Q := 2234495128320, lo := 691282, hi := 1382560, k := 11796748869815, N0 := 66501815245804737971407847987052371785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (659, 1), (2963, 1), (6961, 1), (127683164220984732863, 1)], hprime := hprime_12158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412420903143, Q := 2234384006400, lo := 691380, hi := 1382757, k := 11794481577515, N0 := 66495201125021925186147257106071126485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (1637, 1), (51487, 1), (449989, 1), (369052921029595357, 1)], hprime := hprime_12159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412220943683, Q := 2234198803200, lo := 691544, hi := 1383086, k := 11790702757015, N0 := 66484178321337540620311808477112154985, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (61, 1), (3319, 1), (54563, 1), (4641209, 1), (179842941449137, 1)], hprime := hprime_12160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412120963953, Q := 2234106201600, lo := 691627, hi := 1383250, k := 11788813346765, N0 := 66478667262129865560643554243574749235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (14549, 1), (13077611, 1), (36736801, 1), (56342239254193, 1)], hprime := hprime_12161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412100968007, Q := 2234087681280, lo := 691643, hi := 1383283, k := 11788435464715, N0 := 66477565077699091926569861003342634485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2756689408156711255507769479715639, 1)], hprime := hprime_12162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412040980169, Q := 2234032120320, lo := 691692, hi := 1383382, k := 11787301818565, N0 := 66474258579228293780068696495597023035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (10501, 1), (8592533, 1), (20625841, 1), (9434155943029, 1)], hprime := hprime_12163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2412000988277, Q := 2233995079680, lo := 691725, hi := 1383447, k := 11786546054465, N0 := 66472054292599030645501182834558892735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (985451, 1), (24753599294072551593855103, 1)], hprime := hprime_12164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2411801028817, Q := 2233809876480, lo := 691890, hi := 1383776, k := 11782767233965, N0 := 66461033407667942529862766658875569235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (244597, 1), (50769209, 1), (7652975140999800617, 1)], hprime := hprime_12165, heq := rfl },
  { C := 3380195, D := 1824768, P := 42953733763, Q := 39783744000, lo := 691900, hi := 1383797, k := 209845760215, N0 := 21080746198562968129932187271679785, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (18413, 1), (15628746745737641434128139, 1)], hprime := hprime_12166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2411581073411, Q := 2233606152960, lo := 692071, hi := 1384139, k := 11778610531415, N0 := 66448911489558058650268876714925519785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (64189, 1), (42927934726168156895152362031, 1)], hprime := hprime_12167, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835737820503, Q := 1700257977600, lo := 6922588, hi := 13845172, k := 896363255515, N0 := 38503914450107434373979862857717000485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (43249021, 1), (111694523, 1), (7686718964610331, 1)], hprime := hprime_12168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2411341122059, Q := 2233383909120, lo := 692268, hi := 1384534, k := 11774075946815, N0 := 66435688839787754163179046673937774785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46055145503, 1), (49442543617, 1), (1209860260709, 1)], hprime := hprime_12169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2411281134221, Q := 2233328348160, lo := 692318, hi := 1384633, k := 11772942300665, N0 := 66432383382925888375356271212256086535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (393545116453457470900484412264187, 1)], hprime := hprime_12170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2411201150437, Q := 2233254266880, lo := 692384, hi := 1384765, k := 11771430772465, N0 := 66427976235026953754939039426898878735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (41149, 1), (83184229, 1), (818672036487932323, 1)], hprime := hprime_12171, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410921207193, Q := 2232994982400, lo := 692615, hi := 1385226, k := 11766140423765, N0 := 66412552368632660453596947650114040235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (17341, 1), (145070313799, 1), (84210619855313767, 1)], hprime := hprime_12172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410781235571, Q := 2232865340160, lo := 692730, hi := 1385457, k := 11763495249415, N0 := 66404841106999167560494863120368097785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (3455048548321973914750023510847, 1)], hprime := hprime_12173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410681255841, Q := 2232772738560, lo := 692813, hi := 1385622, k := 11761605839165, N0 := 66399333337082857844021521663874660035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4178976401, 1), (57077129293, 1), (11543683528613, 1)], hprime := hprime_12174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410441304489, Q := 2232550494720, lo := 693011, hi := 1386019, k := 11757071254565, N0 := 66386115621249601371724060788452867035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1121215853, 1), (50107724625876800973197, 1)], hprime := hprime_12175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410301332867, Q := 2232420852480, lo := 693127, hi := 1386250, k := 11754426080215, N0 := 66378405894618745638779602221327442985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (185161, 1), (228751, 1), (9283868776424276724707, 1)], hprime := hprime_12176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410201353137, Q := 2232328250880, lo := 693209, hi := 1386416, k := 11752536669965, N0 := 66372899221132891036704565023848661235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3703597, 1), (743155674868419481243224037, 1)], hprime := hprime_12177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410181357191, Q := 2232309730560, lo := 693226, hi := 1386449, k := 11752158787915, N0 := 66371797913846481494149515190828271285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49201, 1), (55939990223827757820141701159, 1)], hprime := hprime_12178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410121369353, Q := 2232254169600, lo := 693275, hi := 1386548, k := 11751025141765, N0 := 66368494046808775622204280904717834235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (16229, 1), (335567, 1), (958943624815143244549, 1)], hprime := hprime_12179, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410021389623, Q := 2232161568000, lo := 693358, hi := 1386713, k := 11749135731515, N0 := 66362987784484341688028607804369548485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (39983, 1), (65990129238716904774998131, 1)], hprime := hprime_12180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2410001393677, Q := 2232143047680, lo := 693375, hi := 1386747, k := 11748757849465, N0 := 66361886559430216279053430790775257735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (1317325253850952066565781082901, 1)], hprime := hprime_12181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409881418001, Q := 2232031925760, lo := 693474, hi := 1386945, k := 11746490557165, N0 := 66355279400980793470222071954537078035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (2243, 1), (175009524169, 1), (77029284882849097, 1)], hprime := hprime_12182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409781438271, Q := 2231939324160, lo := 693557, hi := 1387111, k := 11744601146915, N0 := 66349773686871587093245550983696120285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (7246513, 1), (366137614428576984557339, 1)], hprime := hprime_12183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409641466649, Q := 2231809681920, lo := 693673, hi := 1387343, k := 11741955972565, N0 := 66342066070869357455517828115173909035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19952856379, 1), (137878531659477934280171, 1)], hprime := hprime_12184, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409481499081, Q := 2231661519360, lo := 693805, hi := 1387608, k := 11738932916165, N0 := 66333257915082036855313868394941567035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (99403529, 1), (74115151597, 1), (677616010243, 1)], hprime := hprime_12185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409181559891, Q := 2231383714560, lo := 694054, hi := 1388105, k := 11733264685415, N0 := 66316744199099589956879006291839493785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (3061, 1), (2103995107621575339323657797, 1)], hprime := hprime_12186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409101576107, Q := 2231309633280, lo := 694121, hi := 1388238, k := 11731753157215, N0 := 66312340888707248236855839413033581985, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (19, 1), (53, 1), (1777, 1), (51659, 1), (42726618149, 1), (166966474123, 1)], hprime := hprime_12187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2409041588269, Q := 2231254072320, lo := 694170, hi := 1388338, k := 11730619511065, N0 := 66309038501850656769348315876592930535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (17283683, 1), (335318081099, 1), (67778844363611, 1)], hprime := hprime_12188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408941608539, Q := 2231161470720, lo := 694253, hi := 1388504, k := 11728730100815, N0 := 66303534706494746842568827359027620785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (41036906308078979047888585700377, 1)], hprime := hprime_12189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408641669349, Q := 2230883665920, lo := 694503, hi := 1389002, k := 11723061870065, N0 := 66287024690965085955228242130100011535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55529, 1), (185959, 1), (266197642646431654881419, 1)], hprime := hprime_12190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408501697727, Q := 2230754023680, lo := 694619, hi := 1389235, k := 11720416695715, N0 := 66279320720594119572874880922801531485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (18201778926472385924749340130089, 1)], hprime := hprime_12191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408441709889, Q := 2230698462720, lo := 694669, hi := 1389335, k := 11719283049565, N0 := 66276019156060369441166085580621872035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (1321, 1), (5432097506500752535656938263, 1)], hprime := hprime_12192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408341730159, Q := 2230605861120, lo := 694752, hi := 1389501, k := 11717393639315, N0 := 66270516731242528407384477386824882285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (480084923971, 1), (43039119867192886513, 1)], hprime := hprime_12193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408321734213, Q := 2230587340800, lo := 694769, hi := 1389534, k := 11717015757265, N0 := 66269416273689721578488113354540850735, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (7289278251007657448035866309757, 1)], hprime := hprime_12194, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835557856989, Q := 1700091294720, lo := 6948272, hi := 13896540, k := 892962317065, N0 := 38496365464749758641470134930641804535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (31644461, 1), (100292111446883458100423, 1)], hprime := hprime_12195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408201758537, Q := 2230476218880, lo := 694868, hi := 1389734, k := 11714748464965, N0 := 66262813720248210250129632406164226235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (185111203, 1), (46719967457, 1), (45388865989237, 1)], hprime := hprime_12196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408101778807, Q := 2230383617280, lo := 694952, hi := 1389900, k := 11712859054715, N0 := 66257311843645596773547176341874564485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (337, 1), (11023363993, 1), (8910958156065157013, 1)], hprime := hprime_12197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2408041790969, Q := 2230328056320, lo := 695002, hi := 1390000, k := 11711725408565, N0 := 66254010827327074199037533129202233035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (1879, 1), (4003, 1), (3587957, 1), (4043401, 1), (50055350767, 1)], hprime := hprime_12198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2407921815293, Q := 2230216934400, lo := 695102, hi := 1390200, k := 11709458116265, N0 := 66247409041386881450757865162135867735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (392449329352725816479120080342027, 1)], hprime := hprime_12199, heq := rfl },
  { C := 3380195, D := 1824768, P := 2407801839617, Q := 2230105812480, lo := 695202, hi := 1390400, k := 11707190823965, N0 := 66240807584375825236797688472773899235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (2131, 1), (7573, 1), (9974339, 1), (14749233876803761, 1)], hprime := hprime_12200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2407621876103, Q := 2229939129600, lo := 695352, hi := 1390700, k := 11703789885515, N0 := 66230906015601371917706469584426690485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (131, 1), (277, 1), (11472317, 1), (3326100793, 1), (86239848419, 1)], hprime := hprime_12201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2407481904481, Q := 2229809487360, lo := 695468, hi := 1390934, k := 11701144711165, N0 := 66223205307111009500688063547696812035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (281, 1), (1050451, 1), (82330806359402209600403, 1)], hprime := hprime_12202, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835497869151, Q := 1700035733760, lo := 6956877, hi := 13913750, k := 891828670915, N0 := 38493849300761768331126637927135604285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (229, 1), (677, 1), (14440771451458787154719471, 1)], hprime := hprime_12203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2407201961237, Q := 2229550202880, lo := 695702, hi := 1391401, k := 11695854362465, N0 := 66207805233257592181789174191530008735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6367, 1), (588389, 1), (38571713242365037981637, 1)], hprime := hprime_12204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2407141973399, Q := 2229494641920, lo := 695752, hi := 1391501, k := 11694720716315, N0 := 66204505450423331610977623270249165285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (2645977, 1), (543876811, 1), (3424983448586321, 1)], hprime := hprime_12205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406942013939, Q := 2229309438720, lo := 695919, hi := 1391835, k := 11690941895815, N0 := 66193506768208959561904868339612625785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (33022267, 1), (1267066861, 1), (139877822687753, 1)], hprime := hprime_12206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406902022047, Q := 2229272398080, lo := 695953, hi := 1391902, k := 11690186131715, N0 := 66191307141409130663530147779386783485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (972581, 1), (3396049, 1), (18335490781, 1), (45323289551, 1)], hprime := hprime_12207, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406842034209, Q := 2229216837120, lo := 696003, hi := 1392003, k := 11689052485565, N0 := 66188007769736290760617960955236436035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2128387, 1), (532900810241, 1), (83444375140663, 1)], hprime := hprime_12208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406782046371, Q := 2229161276160, lo := 696053, hi := 1392103, k := 11687918839415, N0 := 66184708480295734991285646950512187785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2744545240733806136897600951711059, 1)], hprime := hprime_12209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406702062587, Q := 2229087194880, lo := 696120, hi := 1392237, k := 11686407311215, N0 := 66180309555625213728855697107764899985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (733, 1), (505663, 1), (8763983, 1), (36732206226610049, 1)], hprime := hprime_12210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406582086911, Q := 2228976072960, lo := 696220, hi := 1392437, k := 11684140018915, N0 := 66173711442727045613810348408397632285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (281, 1), (103085141, 1), (29968937225144415139, 1)], hprime := hprime_12211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406522099073, Q := 2228920512000, lo := 696270, hi := 1392538, k := 11683006372765, N0 := 66170412509626387756657483287853147235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (257, 1), (217895054070372905801965397473, 1)], hprime := hprime_12212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406282147721, Q := 2228698268160, lo := 696471, hi := 1392940, k := 11678471788165, N0 := 66157217599546597663844750999936199035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2743405249825693454855681152806809, 1)], hprime := hprime_12213, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835437881313, Q := 1699980172800, lo := 6965503, hi := 13931004, k := 890695024765, N0 := 38491333219006062154363013743055503235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (228022471010965683210586260733127, 1)], hprime := hprime_12214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2406102184207, Q := 2228531585280, lo := 696622, hi := 1393241, k := 11675070849715, N0 := 66147322280425738496823866387972529485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (491, 1), (1049, 1), (117539, 1), (24193342967, 1), (267542085431, 1)], hprime := hprime_12215, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405922220693, Q := 2228364902400, lo := 696773, hi := 1393543, k := 11671669911265, N0 := 66137427701395436532021837150843752735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (702460201293007, 1), (5198743288618277, 1)], hprime := hprime_12216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405822240963, Q := 2228272300800, lo := 696857, hi := 1393711, k := 11669780501015, N0 := 66131931032837484848831326316873706985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1877, 1), (3919, 1), (231271, 1), (5508229, 1), (41807403514181, 1)], hprime := hprime_12217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405742257179, Q := 2228198219520, lo := 696924, hi := 1393845, k := 11668268972815, N0 := 66127533862455691769438663288549868785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4019, 1), (1785727, 1), (1749620627, 1), (218382633469709, 1)], hprime := hprime_12218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405582289611, Q := 2228050056960, lo := 697058, hi := 1394113, k := 11665245916415, N0 := 66118739960264287656412658935508054785, pe := [(5, 1), (7, 1), (13, 1), (53, 3), (1487, 1), (31372291, 1), (20923212208799195903, 1)], hprime := hprime_12219, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792906504171, Q := 1660587452160, lo := 69707619, hi := 139415235, k := 86939904415, N0 := 36728128708965384215042752682302002785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6997, 1), (3954403505557, 1), (55045101777912371, 1)], hprime := hprime_12220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405502305827, Q := 2227975975680, lo := 697125, hi := 1394248, k := 11663734388215, N0 := 66114343228454676622779317610790078985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (7589, 1), (1097574002093, 1), (1251509956456789, 1)], hprime := hprime_12221, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835397889421, Q := 1699943132160, lo := 6971267, hi := 13942531, k := 889939260665, N0 := 38489655876853526999620526964461046535, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (9862389269, 1), (429272701596642313393, 1)], hprime := hprime_12222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405402326097, Q := 2227883374080, lo := 697209, hi := 1394416, k := 11661844977965, N0 := 66108847519273373164687323003457857235, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (165133, 1), (57843764895615164332646459, 1)], hprime := hprime_12223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405382330151, Q := 2227864853760, lo := 697226, hi := 1394449, k := 11661467095915, N0 := 66107748404847873850928881688466779285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (224633, 1), (264269, 1), (12667877, 1), (2498539334869, 1)], hprime := hprime_12224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405222362583, Q := 2227716691200, lo := 697360, hi := 1394718, k := 11658444039515, N0 := 66098955818373015875180842446242552485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (151, 1), (22391, 1), (270631, 1), (179439737, 1), (147734622089, 1)], hprime := hprime_12225, heq := rfl },
  { C := 3380195, D := 1824768, P := 192454437757, Q := 178251279360, lo := 697373, hi := 1394743, k := 932836354345, N0 := 423194478197930755806019262378596055, pe := [(5, 1), (7, 1), (1001783, 1), (12069750440619539812115548331, 1)], hprime := hprime_12226, heq := rfl },
  { C := 3380195, D := 1824768, P := 2405022403123, Q := 2227531488000, lo := 697529, hi := 1395054, k := 11654665219015, N0 := 66087965907602284741294521587723260985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (161207854295233098123683139826867, 1)], hprime := hprime_12227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2404682472041, Q := 2227216642560, lo := 697815, hi := 1395626, k := 11648241224165, N0 := 66069285156215287219974533023605995035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (108301, 1), (114468924205989412564184129, 1)], hprime := hprime_12228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2404602488257, Q := 2227142561280, lo := 697882, hi := 1395761, k := 11646729695965, N0 := 66064890069051358857938648087410003235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61723, 1), (4047066977, 1), (10967206785779801059, 1)], hprime := hprime_12229, heq := rfl },
  { C := 3380195, D := 1824768, P := 2404542500419, Q := 2227087000320, lo := 697933, hi := 1395862, k := 11645596049815, N0 := 66061593849616077408921586007926791785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (197, 1), (937, 1), (25196526199062836231001979, 1)], hprime := hprime_12230, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835337901583, Q := 1699887571200, lo := 6979930, hi := 13959858, k := 888805614515, N0 := 38487139932151627712156690812757777485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (887, 1), (15569, 1), (363361, 1), (530980900457115167, 1)], hprime := hprime_12231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2404422524743, Q := 2226975878400, lo := 698034, hi := 1396064, k := 11643328757515, N0 := 66055001657442366911627080307238666485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (10369, 1), (1547786477, 1), (1875552074639549833, 1)], hprime := hprime_12232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2404302549067, Q := 2226864756480, lo := 698135, hi := 1396266, k := 11641061465215, N0 := 66048409794197792948652065884254937985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (149, 1), (301341534982215940833858637051, 1)], hprime := hprime_12233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2404242561229, Q := 2226809195520, lo := 698185, hi := 1396368, k := 11639927819065, N0 := 66045113985923932167534367901902222535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4261, 1), (107839, 1), (66969342485375376688639, 1)], hprime := hprime_12234, heq := rfl },
  { C := 3380195, D := 1824768, P := 1835317905637, Q := 1699869050880, lo := 6982823, hi := 13965643, k := 888427732465, N0 := 38486301302191502201575383833173598735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (4735752622318687126851416565797, 1)], hprime := hprime_12235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403882634201, Q := 2226475829760, lo := 698489, hi := 1396975, k := 11633125942165, N0 := 66025340863158734286005509215734013035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (125029, 1), (25552406402325747968059453, 1)], hprime := hprime_12236, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403842642309, Q := 2226438789120, lo := 698523, hi := 1397042, k := 11632370178065, N0 := 66023144032256565929346464515995543535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (845913238633, 1), (19380574310325592619, 1)], hprime := hprime_12237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403722666633, Q := 2226327667200, lo := 698624, hi := 1397245, k := 11630102885765, N0 := 66016553758836151882248991268583066235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (991, 1), (3413, 1), (8477017, 1), (1536261277, 1), (8878701641, 1)], hprime := hprime_12238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403302751767, Q := 2225938740480, lo := 698979, hi := 1397955, k := 11622167362715, N0 := 65993490392181652925173828714561520485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (229, 1), (241, 1), (839, 1), (1367, 1), (2311333, 1), (86200260523207, 1)], hprime := hprime_12239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403222767983, Q := 2225864659200, lo := 699047, hi := 1398090, k := 11620655834515, N0 := 65989097826807771326254043574099237485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (63637992204801384187448749522973, 1)], hprime := hprime_12240, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403042804469, Q := 2225697976320, lo := 699199, hi := 1398395, k := 11617254896065, N0 := 65979215089226384596953700334328745535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51151, 1), (5729009609, 1), (9336545096260372051, 1)], hprime := hprime_12241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2403002812577, Q := 2225660935680, lo := 699233, hi := 1398462, k := 11616499131965, N0 := 65977019025825534820373468615900535235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13789, 1), (45348640240109, 1), (4375305495801689, 1)], hprime := hprime_12242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402982816631, Q := 2225642415360, lo := 699250, hi := 1398496, k := 11616121249915, N0 := 65975921007830490621013331559924113285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (128803723, 1), (1249455685798940795428549, 1)], hprime := hprime_12243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402922828793, Q := 2225586854400, lo := 699300, hi := 1398598, k := 11614987603765, N0 := 65972627008666880778652835604945580235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (10301, 1), (115993597, 1), (149546641, 1), (228513384571, 1)], hprime := hprime_12244, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402702873387, Q := 2225383130880, lo := 699487, hi := 1398970, k := 11610830901215, N0 := 65960549715276520055069929002892029985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2735249832688223929300017789877339, 1)], hprime := hprime_12245, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402382938251, Q := 2225086805760, lo := 699758, hi := 1399513, k := 11604784788415, N0 := 65942984716647178208502648884313246785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (599, 1), (41614007, 1), (52862521, 1), (15841482045313, 1)], hprime := hprime_12246, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402342946359, Q := 2225049765120, lo := 699792, hi := 1399581, k := 11604029024315, N0 := 65940789256283078744841484508343097285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (971, 1), (216622863554354215255344542633, 1)], hprime := hprime_12247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402222970683, Q := 2224938643200, lo := 699894, hi := 1399784, k := 11601761732015, N0 := 65934203094476871376737652232235579985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1391969, 1), (18020524776349828771460759, 1)], hprime := hprime_12248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402142986899, Q := 2224864561920, lo := 699962, hi := 1399920, k := 11600250203815, N0 := 65929812502677808983734814757999677785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2733975223001360521821887404437059, 1)], hprime := hprime_12249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402102995007, Q := 2224827521280, lo := 699996, hi := 1399988, k := 11599494439715, N0 := 65927617261599800542953311233832459485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (277, 1), (359, 1), (65413, 1), (340411013, 1), (53679738387179, 1)], hprime := hprime_12250, heq := rfl },
  { C := 3380195, D := 1824768, P := 2402082999061, Q := 2224809000960, lo := 700012, hi := 1400022, k := 11599116557665, N0 := 65926519654766177011492538274986533535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (7841, 1), (96822949402353237035890549, 1)], hprime := hprime_12251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2401603096357, Q := 2224364513280, lo := 700420, hi := 1400838, k := 11590047388465, N0 := 65900179831835350042429747910220950735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (692065667, 1), (5547692053, 1), (711770006193739, 1)], hprime := hprime_12252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2401543108519, Q := 2224308952320, lo := 700471, hi := 1400940, k := 11588913742315, N0 := 65896887724014275272406326802042699285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1091, 1), (80796247875559754577476973379, 1)], hprime := hprime_12253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2401483120681, Q := 2224253391360, lo := 700522, hi := 1401042, k := 11587780096165, N0 := 65893595698425484635962778513290547035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (390353340827733092242307861220287, 1)], hprime := hprime_12254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2401243169329, Q := 2224031147520, lo := 700727, hi := 1401450, k := 11583245511565, N0 := 65880428418393163425987313552542930035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (44785694515958819880142155962069, 1)], hprime := hprime_12255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2401203177437, Q := 2223994106880, lo := 700761, hi := 1401518, k := 11582489747465, N0 := 65878233999637996321004538222636703735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (390262338198738167240333747357227, 1)], hprime := hprime_12256, heq := rfl },
  { C := 3380195, D := 1824768, P := 2401023213923, Q := 2223827424000, lo := 700914, hi := 1401825, k := 11579088809015, N0 := 65868359567517307083271349744902230985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (197, 1), (347, 1), (2740667, 1), (175654595951347903861, 1)], hprime := hprime_12257, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400903238247, Q := 2223716302080, lo := 701016, hi := 1402029, k := 11576821516715, N0 := 65861777023931601592681921523543078485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4813, 1), (134259197, 1), (63082873580218077797, 1)], hprime := hprime_12258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400823254463, Q := 2223642220800, lo := 701084, hi := 1402166, k := 11575309988515, N0 := 65857388844279540451355353419139419485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167993716841, 1), (524399789305396456009, 1)], hprime := hprime_12259, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400643290949, Q := 2223475537920, lo := 701238, hi := 1402473, k := 11571909050065, N0 := 65847515974572249751639748510500831535, pe := [(5, 1), (7, 3), (13, 1), (43, 1), (53, 1), (61, 1), (991503818609, 1), (21427098610012363, 1)], hprime := hprime_12260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400603299057, Q := 2223438497280, lo := 701272, hi := 1402541, k := 11571153285965, N0 := 65845322104032310203856125310101933235, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (107, 1), (197, 1), (719, 1), (7093703, 1), (87879569718739567, 1)], hprime := hprime_12261, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400523315273, Q := 2223364416000, lo := 701340, hi := 1402677, k := 11569641757765, N0 := 65840934472595476619728709335205602235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (417483443467, 1), (503067325570187454359, 1)], hprime := hprime_12262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400403339597, Q := 2223253294080, lo := 701443, hi := 1402882, k := 11567374465465, N0 := 65834353299547840022137161437614769735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8641, 1), (944873, 1), (4313341, 1), (19959167, 1), (3883932359, 1)], hprime := hprime_12263, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400243372029, Q := 2223105131520, lo := 701579, hi := 1403155, k := 11564351409065, N0 := 65825578913818536945400972895033832535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (263, 1), (13477, 1), (11494329469733534600751077, 1)], hprime := hprime_12264, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400103400407, Q := 2222975489280, lo := 701699, hi := 1403395, k := 11561706234715, N0 := 65817901805993720865806066033594424485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (5849, 1), (958121, 1), (596446951, 1), (1894548352111, 1)], hprime := hprime_12265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2400003420677, Q := 2222882887680, lo := 701784, hi := 1403565, k := 11559816824465, N0 := 65812418431655037444694994340177082735, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (1380873815683801, 1), (11694452247525781, 1)], hprime := hprime_12266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399983424731, Q := 2222864367360, lo := 701801, hi := 1403600, k := 11559438942415, N0 := 65811321784198062138332737607968980785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (781043, 1), (41716771, 1), (4408330190953025137, 1)], hprime := hprime_12267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399943432839, Q := 2222827326720, lo := 701835, hi := 1403668, k := 11558683178315, N0 := 65809128516694872903468181750028143285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (2129, 1), (7102229, 1), (82902974230348231787, 1)], hprime := hprime_12268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399923436893, Q := 2222808806400, lo := 701853, hi := 1403702, k := 11558305296265, N0 := 65808031896648658974965882624295407735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (6654643, 1), (5100742133, 1), (28318360981429, 1)], hprime := hprime_12269, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399683485541, Q := 2222586562560, lo := 702058, hi := 1404113, k := 11553770711665, N0 := 65794873168773887657297190883862107535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113, 1), (778869415726940814834252621403, 1)], hprime := hprime_12270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399623497703, Q := 2222531001600, lo := 702109, hi := 1404215, k := 11552637065515, N0 := 65791583692385905161829699997319030485, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (149503013059, 1), (21698870756943448181, 1)], hprime := hprime_12271, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399583505811, Q := 2222493960960, lo := 702143, hi := 1404284, k := 11551881301415, N0 := 65789390753811852461284635417082589785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (104891, 1), (594211, 1), (4418587, 1), (18797308089991, 1)], hprime := hprime_12272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399503522027, Q := 2222419879680, lo := 702212, hi := 1404421, k := 11550369773215, N0 := 65785004986306792571634336682511173985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (467, 1), (1947285817, 1), (27521149309124293189, 1)], hprime := hprime_12273, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399283566621, Q := 2222216156160, lo := 702400, hi := 1404798, k := 11546213070665, N0 := 65772944879463815766244849340512356535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2029, 1), (1344243588829969092493181224321, 1)], hprime := hprime_12274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399143594999, Q := 2222086513920, lo := 702520, hi := 1405038, k := 11543567896315, N0 := 65765270841644274006965194404313985285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22673934918539, 1), (120276962282662188181, 1)], hprime := hprime_12275, heq := rfl },
  { C := 3380195, D := 1824768, P := 2399083607161, Q := 2222030952960, lo := 702572, hi := 1405140, k := 11542434250165, N0 := 65761982105346848713716558892605801035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4118419, 1), (662151091909711016112321011, 1)], hprime := hprime_12276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398983627431, Q := 2221938351360, lo := 702657, hi := 1405312, k := 11540544839915, N0 := 65756501060922882410701883749594603285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2726788350027903064926472475620759, 1)], hprime := hprime_12277, heq := rfl },
  { C := 3380195, D := 1824768, P := 76616735711, Q := 70962411520, lo := 702753, hi := 1405502, k := 368522411075, N0 := 67070480468438150616953963622843325, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (109, 1), (1021, 1), (1319, 1), (1801, 1), (68633, 1), (70644515251127, 1)], hprime := hprime_12278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398843655809, Q := 2221808709120, lo := 702778, hi := 1405552, k := 11537899665565, N0 := 65748827982479988876520745040034056035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (2459, 1), (605221523, 1), (2351745918010286803, 1)], hprime := hprime_12279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398803663917, Q := 2221771668480, lo := 702812, hi := 1405621, k := 11537143901465, N0 := 65746635756585732000334578228157141735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (503, 1), (145069, 1), (612510913609380504024707, 1)], hprime := hprime_12280, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398443736889, Q := 2221438302720, lo := 703121, hi := 1406239, k := 11530342024565, N0 := 65726907368183102786256533309786897035, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (113, 1), (1553, 1), (1144845516053, 1), (33663099355559, 1)], hprime := hprime_12281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398303765267, Q := 2221308660480, lo := 703241, hi := 1406479, k := 11527696850215, N0 := 65719236016618176057252723808174432985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5437979, 1), (232629737, 1), (2154281659332197393, 1)], hprime := hprime_12282, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398243777429, Q := 2221253099520, lo := 703293, hi := 1406583, k := 11526563204065, N0 := 65715948431572728634122307768431637535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10079, 1), (247729, 1), (420271, 1), (1577858441, 1), (1645855709, 1)], hprime := hprime_12283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398083809861, Q := 2221104936960, lo := 703430, hi := 1406858, k := 11523540147665, N0 := 65707181940142702381053909890756223535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (10024562264909, 1), (14305615780206885779, 1)], hprime := hprime_12284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398023822023, Q := 2221049376000, lo := 703482, hi := 1406961, k := 11522406501515, N0 := 65703894656615630114383027522242458485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (257, 1), (2262999760859, 1), (114262141447232333, 1)], hprime := hprime_12285, heq := rfl },
  { C := 3380195, D := 1824768, P := 2398003826077, Q := 2221030855680, lo := 703499, hi := 1406995, k := 11522028619465, N0 := 65702798913713780277399371803721447735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18882119, 1), (144293203067595826795999531, 1)], hprime := hprime_12286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397943838239, Q := 2220975294720, lo := 703551, hi := 1407099, k := 11520894973315, N0 := 65699511739829753522168319861109148285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18410566631, 1), (147981600642928240145689, 1)], hprime := hprime_12287, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397823862563, Q := 2220864172800, lo := 703654, hi := 1407305, k := 11518627681015, N0 := 65692937638758552412445834434162846985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (21383, 1), (28619, 1), (964027, 1), (148955805613573811, 1)], hprime := hprime_12288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397583911211, Q := 2220641928960, lo := 703861, hi := 1407719, k := 11514093096415, N0 := 65679790423403559795959337413383434785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4049, 1), (1099519, 1), (10029150345379933518649, 1)], hprime := hprime_12289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397543919319, Q := 2220604888320, lo := 703895, hi := 1407787, k := 11513337332315, N0 := 65677599348761280789891390073471909285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5774981, 1), (27741537224624008213703467, 1)], hprime := hprime_12290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397343959859, Q := 2220419685120, lo := 704068, hi := 1408132, k := 11509558511815, N0 := 65666644523765113316750805503421609785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (35323, 1), (117049409, 1), (876982273831086487, 1)], hprime := hprime_12291, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397303967967, Q := 2220382644480, lo := 704102, hi := 1408201, k := 11508802747715, N0 := 65664453668408925333562519015313015485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (502441, 1), (186878784112863700789233251, 1)], hprime := hprime_12292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2397044020669, Q := 2220141880320, lo := 704326, hi := 1408650, k := 11503890281065, N0 := 65650213999443448223287279053056560535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (571, 1), (797, 1), (6946120133, 1), (37444179976367473, 1)], hprime := hprime_12293, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834897990771, Q := 1699480124160, lo := 7044144, hi := 14088286, k := 880492209415, N0 := 38468692183657492574584672960509057785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (19576619, 1), (426627749017566761437271, 1)], hprime := hprime_12294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396884053101, Q := 2219993717760, lo := 704465, hi := 1408926, k := 11500867224665, N0 := 65641451893735242427812098211439770535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (612797, 1), (5099835017791081796414807, 1)], hprime := hprime_12295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396824065263, Q := 2219938156800, lo := 704516, hi := 1409030, k := 11499733578515, N0 := 65638166254853852832738672231447989485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (319699, 1), (1457155807, 1), (5842811886720546523, 1)], hprime := hprime_12296, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396644101749, Q := 2219771473920, lo := 704672, hi := 1409341, k := 11496332640065, N0 := 65628309831603388848997631208029241535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (531667, 1), (595961, 1), (23725027, 1), (362025942588341, 1)], hprime := hprime_12297, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396624105803, Q := 2219752953600, lo := 704689, hi := 1409375, k := 11495954758015, N0 := 65627214719149050702793000438441657985, pe := [(5, 1), (7, 1), (13, 4), (53, 1), (22434315559, 1), (55214586649587616793, 1)], hprime := hprime_12298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396504130127, Q := 2219641831680, lo := 704793, hi := 1409583, k := 11493687465715, N0 := 65620644236298351470584919066243721485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1877363, 1), (37568837, 1), (38581332073644175169, 1)], hprime := hprime_12299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396404150397, Q := 2219549230080, lo := 704879, hi := 1409756, k := 11491798055465, N0 := 65615169085188081407461129315436299735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (93825089671170585495450863056241, 1)], hprime := hprime_12300, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834857998879, Q := 1699443083520, lo := 7050042, hi := 14100082, k := 879736445315, N0 := 38467015334898662221321423098471196285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50527, 1), (10325323, 1), (3057553500270153466579, 1)], hprime := hprime_12301, heq := rfl },
  { C := 3380195, D := 1824768, P := 2396224186883, Q := 2219382547200, lo := 705035, hi := 1410067, k := 11488397117015, N0 := 65605314388815584228897417499965634985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (839, 1), (234727, 1), (206182567343551968906689, 1)], hprime := hprime_12302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395924247693, Q := 2219104742400, lo := 705295, hi := 1410586, k := 11482728886265, N0 := 65588891539507104936222020862703177735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1187, 1), (2291354611704450607485510085247, 1)], hprime := hprime_12303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395844263909, Q := 2219030661120, lo := 705364, hi := 1410725, k := 11481217358065, N0 := 65584512460227821244401378108121163535, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (59289361, 1), (1217449687, 1), (170488057461247, 1)], hprime := hprime_12304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395744284179, Q := 2218938059520, lo := 705451, hi := 1410898, k := 11479327947815, N0 := 65579038816709426963575256713458893785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (28900499, 1), (39035597981, 1), (49194383527189, 1)], hprime := hprime_12305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395624308503, Q := 2218826937600, lo := 705555, hi := 1411106, k := 11477060655515, N0 := 65572470746005728983043444711093200485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (838908493736099, 1), (3241303440708778061, 1)], hprime := hprime_12306, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395484336881, Q := 2218697295360, lo := 705676, hi := 1411349, k := 11474415481165, N0 := 65564808412581295569965687739876282035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (21845287, 1), (9254370787, 1), (312759437846327, 1)], hprime := hprime_12307, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395384357151, Q := 2218604693760, lo := 705763, hi := 1411523, k := 11472526070915, N0 := 65559335591385742624938294539475004285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2718612299041498761141957061558159, 1)], hprime := hprime_12308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395304373367, Q := 2218530612480, lo := 705832, hi := 1411662, k := 11471014542715, N0 := 65554957498893868536076125618006180485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2718430748450917210701892001576039, 1)], hprime := hprime_12309, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395184397691, Q := 2218419490560, lo := 705937, hi := 1411870, k := 11468747250415, N0 := 65548390634263671181382448300556608785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2161, 1), (24659447443, 1), (7286829689527271519, 1)], hprime := hprime_12310, heq := rfl },
  { C := 3380195, D := 1824768, P := 2395084417961, Q := 2218326888960, lo := 706023, hi := 1412044, k := 11466857840165, N0 := 65542918498337152682853995262039491035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2717931515585202267586730054407609, 1)], hprime := hprime_12311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394944446339, Q := 2218197246720, lo := 706145, hi := 1412287, k := 11464212665815, N0 := 65535257891790686074953567498770655785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (80366263, 1), (43377526103, 1), (779559363706531, 1)], hprime := hprime_12312, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394904454447, Q := 2218160206080, lo := 706180, hi := 1412357, k := 11463456901715, N0 := 65533069229295408320561889528691373485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1465769762250839, 1), (264855773242162943, 1)], hprime := hprime_12313, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394824470663, Q := 2218086124800, lo := 706249, hi := 1412496, k := 11461945373515, N0 := 65528692013947898323218364014434274485, pe := [(5, 1), (7, 1), (13, 1), (17, 3), (53, 1), (83, 1), (499, 1), (23395457, 1), (570804381257186287, 1)], hprime := hprime_12314, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792846516333, Q := 1660531891200, lo := 70626212, hi := 141252420, k := 85806258265, N0 := 36725671012131412879988830290752333735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1522938876721186517934432108262589, 1)], hprime := hprime_12315, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394784478771, Q := 2218049084160, lo := 706284, hi := 1412565, k := 11461189609415, N0 := 65526503461095666080266516470256457785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (14831, 1), (108703737319, 1), (1791122106155191, 1)], hprime := hprime_12316, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394724490933, Q := 2217993523200, lo := 706336, hi := 1412669, k := 11460055963265, N0 := 65523220700344221160488639170178148735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (32579, 1), (2690348411620616515747348361, 1)], hprime := hprime_12317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394604515257, Q := 2217882401280, lo := 706441, hi := 1412878, k := 11457788670965, N0 := 65516655425538183721672503028299828235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (238592183, 1), (730288487, 1), (15592429455296809, 1)], hprime := hprime_12318, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394404555797, Q := 2217697198080, lo := 706615, hi := 1413226, k := 11454009850465, N0 := 65505714031815091399911145631179064735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7027174013, 1), (13329480164932452030557, 1)], hprime := hprime_12319, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834738023203, Q := 1699331961600, lo := 7067797, hi := 14135590, k := 877469153015, N0 := 38461985007908262184411334364160542985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (503, 1), (9323, 1), (144175948703586188183209, 1)], hprime := hprime_12320, heq := rfl },
  { C := 3380195, D := 1824768, P := 2394124612553, Q := 2217437913600, lo := 706859, hi := 1413714, k := 11448719501765, N0 := 65490397615605399309602871237830514235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (113161, 1), (50656577809, 1), (319460072815267, 1)], hprime := hprime_12321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393924653093, Q := 2217252710400, lo := 707033, hi := 1414063, k := 11444940681265, N0 := 65479458414743217216638122358739062735, pe := [(5, 1), (7, 2), (13, 1), (41, 2), (53, 2), (61, 1), (113, 1), (42073859, 1), (15012587914927297, 1)], hprime := hprime_12322, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834718027257, Q := 1699313441280, lo := 7070765, hi := 14141526, k := 877091270965, N0 := 38461146652055750452429603449330028235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (2044943, 1), (507845713, 1), (415405759055143, 1)], hprime := hprime_12323, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393824673363, Q := 2217160108800, lo := 707120, hi := 1414237, k := 11443051271015, N0 := 65473989156946643393405218000135416985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (167, 1), (67205681213779, 1), (362688047288069, 1)], hprime := hprime_12324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393804677417, Q := 2217141588480, lo := 707138, hi := 1414272, k := 11442673388965, N0 := 65472895332798090006618594734890054235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (10852223, 1), (14716571663745908147921879, 1)], hprime := hprime_12325, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393744689579, Q := 2217086027520, lo := 707190, hi := 1414377, k := 11441539742815, N0 := 65469613915173952601978640152104698785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44207, 1), (541657, 1), (139789041137, 1), (811080544493, 1)], hprime := hprime_12326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393684701741, Q := 2217030466560, lo := 707242, hi := 1414481, k := 11440406096665, N0 := 65466332579782099330918558388745442535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7128489941459, 1), (380831799667677552751, 1)], hprime := hprime_12327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393404758497, Q := 2216771182080, lo := 707487, hi := 1414970, k := 11435115747965, N0 := 65451020768580318721083161883258447235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1698727, 1), (4184062079, 1), (2528893274499983, 1)], hprime := hprime_12328, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393384762551, Q := 2216752661760, lo := 707504, hi := 1415005, k := 11434737865915, N0 := 65449927136307094979316241863340649285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (227, 1), (419, 1), (217559, 1), (263759, 1), (16041167940925913, 1)], hprime := hprime_12329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393344770659, Q := 2216715621120, lo := 707539, hi := 1415075, k := 11433982101815, N0 := 65447739899171408873642359429980419785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6143, 1), (241679, 1), (409787557703, 1), (4460968832549, 1)], hprime := hprime_12330, heq := rfl },
  { C := 3380195, D := 1824768, P := 2393084823361, Q := 2216474856960, lo := 707766, hi := 1415530, k := 11429069635165, N0 := 65433523748639193967210745823588336035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (733, 1), (672692983813943, 1), (786129565203973, 1)], hprime := hprime_12331, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392984843631, Q := 2216382255360, lo := 707854, hi := 1415705, k := 11427180224915, N0 := 65428056409595916594174873918260338285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (499, 1), (28013764457719, 1), (14930054137425103, 1)], hprime := hprime_12332, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834658039419, Q := 1699257880320, lo := 7079684, hi := 14159365, k := 875957624815, N0 := 38458631639319738012204325917789216785, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (241, 1), (601, 1), (1630199, 1), (736916879, 1), (25389182579, 1)], hprime := hprime_12333, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392844872009, Q := 2216252613120, lo := 707976, hi := 1415949, k := 11424535050565, N0 := 65420402518685987561964059741456271035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1949, 1), (87931, 1), (664988701303, 1), (23804432262337, 1)], hprime := hprime_12334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392804880117, Q := 2216215572480, lo := 708011, hi := 1416019, k := 11423779286465, N0 := 65418215774944006257769414224652636735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (3803, 1), (14557574564076122889795375887, 1)], hprime := hprime_12335, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392484944981, Q := 2215919247360, lo := 708291, hi := 1416580, k := 11417733173665, N0 := 65400723140724701961490215201041149535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (734837, 1), (3690661960857852843010665457, 1)], hprime := hprime_12336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392384965251, Q := 2215826645760, lo := 708379, hi := 1416755, k := 11415843763415, N0 := 65395257172219493481452223619481471785, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (149, 1), (136842524132552422322246112827, 1)], hprime := hprime_12337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392244993629, Q := 2215697003520, lo := 708502, hi := 1417001, k := 11413198589065, N0 := 65387605200062860899438441895953052535, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (12495350179786155413038797753077, 1)], hprime := hprime_12338, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834618047527, Q := 1699220839680, lo := 7085643, hi := 14171283, k := 875201860715, N0 := 38456955009846998681820736907554286485, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (7215980555060358159726862499459, 1)], hprime := hprime_12339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392145013899, Q := 2215604401920, lo := 708589, hi := 1417176, k := 11411309178815, N0 := 65382139779772879976599602443900702785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (991919610247, 1), (591762478820330663, 1)], hprime := hprime_12340, heq := rfl },
  { C := 3380195, D := 1824768, P := 2392025038223, Q := 2215493280000, lo := 708695, hi := 1417387, k := 11409041886515, N0 := 65375581576943278025652528772666913485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1648379, 1), (3101167047637, 1), (530329841498393, 1)], hprime := hprime_12341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391945054439, Q := 2215419198720, lo := 708765, hi := 1417527, k := 11407530358315, N0 := 65371209624461952577420863701680163285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (353, 1), (6637296069110275962715709579, 1)], hprime := hprime_12342, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391885066601, Q := 2215363637760, lo := 708818, hi := 1417632, k := 11406396712165, N0 := 65367930756038623313756966521103883035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (1822915352950775497361317374007, 1)], hprime := hprime_12343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391845074709, Q := 2215326597120, lo := 708853, hi := 1417702, k := 11405640948065, N0 := 65365744889441006101080964411511973535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2969, 1), (1900169, 1), (13560980471, 1), (35429859626339, 1)], hprime := hprime_12344, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834598051581, Q := 1699202319360, lo := 7088627, hi := 14177250, k := 874823978665, N0 := 38456116708816009705558921205674504535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5653, 1), (3114673, 1), (2991705793, 1), (4324837508111, 1)], hprime := hprime_12345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391825078763, Q := 2215308076800, lo := 708870, hi := 1417738, k := 11405263066015, N0 := 65364651969847578183672942159953701985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (270423628819, 1), (204557294282598640169, 1)], hprime := hprime_12346, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391525139573, Q := 2215030272000, lo := 709134, hi := 1418265, k := 11399594835265, N0 := 65348259272376614536950912645594284735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (67, 1), (11483, 1), (2762575337, 1), (1788186984564229, 1)], hprime := hprime_12347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391305184167, Q := 2214826548480, lo := 709327, hi := 1418652, k := 11395438132715, N0 := 65336239267477533540679403577056510485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2709360948267780781284652854118039, 1)], hprime := hprime_12348, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391225200383, Q := 2214752467200, lo := 709398, hi := 1418792, k := 11393926604515, N0 := 65331868630712754229725703616887347485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2709179706851036874548028348201839, 1)], hprime := hprime_12349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2391185208491, Q := 2214715426560, lo := 709433, hi := 1418863, k := 11393170840415, N0 := 65329683367151887329968768849753498785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (2172485235297515607600269054597, 1)], hprime := hprime_12350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390985249031, Q := 2214530223360, lo := 709609, hi := 1419215, k := 11389392019915, N0 := 65318757597562780388383247143591583285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7121, 1), (346331, 1), (15922774433, 1), (9853749417139, 1)], hprime := hprime_12351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390885269301, Q := 2214437621760, lo := 709697, hi := 1419391, k := 11387502609665, N0 := 65313295055402744140839956371452705535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (441971539, 1), (1013069663, 1), (99163279055117, 1)], hprime := hprime_12352, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390705305787, Q := 2214270938880, lo := 709856, hi := 1419708, k := 11384101671215, N0 := 65303463055140667830321142717585419985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (23801, 1), (20935531, 1), (776375320188703528367, 1)], hprime := hprime_12353, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390385370651, Q := 2213974613760, lo := 710138, hi := 1420272, k := 11378055558415, N0 := 65285985770947735135618203320179116785, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (151, 1), (907, 1), (49050497800417905432715229, 1)], hprime := hprime_12354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390325382813, Q := 2213919052800, lo := 710191, hi := 1420378, k := 11376921912265, N0 := 65282709040563793345030999444681415735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (593, 1), (106166561772553798148371321111, 1)], hprime := hprime_12355, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390205407137, Q := 2213807930880, lo := 710297, hi := 1420590, k := 11374654619965, N0 := 65276155826492762164596210151964311235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5306711, 1), (4124564394857, 1), (123669834309407, 1)], hprime := hprime_12356, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834498071851, Q := 1699109717760, lo := 7103582, hi := 14207162, k := 872934568415, N0 := 38451925340714871713549630728652426785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1283, 1), (42855460868110722014273019037, 1)], hprime := hprime_12357, heq := rfl },
  { C := 3380195, D := 1824768, P := 2390045439569, Q := 2213659768320, lo := 710438, hi := 1420873, k := 11371631563565, N0 := 65267418719398932977402366415881678035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2706507100120212854132380941981409, 1)], hprime := hprime_12358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2389785492271, Q := 2213419004160, lo := 710668, hi := 1421332, k := 11366719096915, N0 := 65253222167561103240840441439376570285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2705918397991337476294440864166559, 1)], hprime := hprime_12359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2389745500379, Q := 2213381963520, lo := 710703, hi := 1421403, k := 11365963332815, N0 := 65251038219716782478361471783060308785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2705827834116391560371614007176459, 1)], hprime := hprime_12360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2389685512541, Q := 2213326402560, lo := 710756, hi := 1421509, k := 11364829686665, N0 := 65247762366477204779292911314774332535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (2219599664598559465430392117711, 1)], hprime := hprime_12361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2389425565243, Q := 2213085638400, lo := 710986, hi := 1421969, k := 11359917220015, N0 := 65233567952678762515807679643347803985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (118687, 1), (173984042939866352491363687, 1)], hprime := hprime_12362, heq := rfl },
  { C := 3380195, D := 1824768, P := 134643439927, Q := 124706736000, lo := 711072, hi := 1422141, k := 640050450235, N0 := 207135490967288775899486709258989765, pe := [(5, 1), (7, 1), (23, 1), (122839, 1), (2094702569244818973514609607, 1)], hprime := hprime_12363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2389185613891, Q := 2212863394560, lo := 711198, hi := 1422394, k := 11355382635415, N0 := 65220466787402884704049961501183943785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3795499, 1), (24571391816725835289054829, 1)], hprime := hprime_12364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2389005650377, Q := 2212696711680, lo := 711358, hi := 1422713, k := 11351981696965, N0 := 65210641776884959747820337498535090235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (65954943312162715997856144084529, 1)], hprime := hprime_12365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388945662539, Q := 2212641150720, lo := 711411, hi := 1422819, k := 11350848050815, N0 := 65207366937843553029570208469837670785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2704016874884659051609795084795259, 1)], hprime := hprime_12366, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388905670647, Q := 2212604110080, lo := 711447, hi := 1422890, k := 11350092286715, N0 := 65205183757500550847170051794831668485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5023, 1), (538309046951310315878248068793, 1)], hprime := hprime_12367, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834418088067, Q := 1699035636480, lo := 7115594, hi := 14231184, k := 871423040215, N0 := 38448572410698529587101943985886962985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (488287, 1), (28905528138983, 1), (112963172848459, 1)], hprime := hprime_12368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388725707133, Q := 2212437427200, lo := 711606, hi := 1423209, k := 11346691348265, N0 := 65195359898234603761058647264148203735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3478181599, 1), (61374228749, 1), (12664589574239, 1)], hprime := hprime_12369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388705711187, Q := 2212418906880, lo := 711624, hi := 1423245, k := 11346313466215, N0 := 65194268404000767492368420549308984985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (303773891, 1), (694582827067, 1), (753700395011, 1)], hprime := hprime_12370, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388485755781, Q := 2212215183360, lo := 711819, hi := 1423635, k := 11342156763665, N0 := 65182262570465318849694994028535639535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (916540459, 1), (219134565973, 1), (13457972493187, 1)], hprime := hprime_12371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388345784159, Q := 2212085541120, lo := 711943, hi := 1423884, k := 11339511589315, N0 := 65174623070205113193961923251298932285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (4088742894545903074367365604819, 1)], hprime := hprime_12372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388305792267, Q := 2212048500480, lo := 711979, hi := 1423955, k := 11338755825215, N0 := 65172440438077338568760918705800257985, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (859, 1), (10522340841142905580423950179, 1)], hprime := hprime_12373, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388285796321, Q := 2212029980160, lo := 711997, hi := 1423991, k := 11338377943165, N0 := 65171349135718831945090395236288604035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (72469863673033, 1), (1285920154238914237, 1)], hprime := hprime_12374, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388105832807, Q := 2211863297280, lo := 712157, hi := 1424311, k := 11334977004715, N0 := 65161527825653692999955048107814214485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (10193, 1), (590412613429206258472954727, 1)], hprime := hprime_12375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2388045844969, Q := 2211807736320, lo := 712210, hi := 1424417, k := 11333843358565, N0 := 65158254220096548285403011370508283035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (858943, 1), (34568173770836153511122693, 1)], hprime := hprime_12376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387925869293, Q := 2211696614400, lo := 712317, hi := 1424631, k := 11331576066265, N0 := 65151707255679111257038556354174717735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (27884509, 1), (192622736144888945964007, 1)], hprime := hprime_12377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387885877401, Q := 2211659573760, lo := 712352, hi := 1424702, k := 11330820302165, N0 := 65149525007301995921876958299331173035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (337, 1), (383, 1), (571, 1), (78186977233, 1), (2454660385483, 1)], hprime := hprime_12378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387805893617, Q := 2211585492480, lo := 712424, hi := 1424844, k := 11329308773965, N0 := 65145160620190810762993592615545549235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (87143138884499422475628998970719, 1)], hprime := hprime_12379, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834358100229, Q := 1698980075520, lo := 7124629, hi := 14249256, k := 870289394065, N0 := 38446057809123937814776030551476647535, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 2), (281, 1), (5345141, 1), (49695623836378343431, 1)], hprime := hprime_12380, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792806524441, Q := 1660494850560, lo := 71252211, hi := 142504420, k := 85050494165, N0 := 36724032593260034286386144707178165035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (277, 1), (329557, 1), (15068412113, 1), (65123296670161, 1)], hprime := hprime_12381, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387525950373, Q := 2211326208000, lo := 712673, hi := 1425343, k := 11324018425265, N0 := 65129886416553640577020032194261254735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (331, 1), (102949518303769, 1), (6096735998037427, 1)], hprime := hprime_12382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387405974697, Q := 2211215086080, lo := 712780, hi := 1425556, k := 11321751132965, N0 := 65123340877495795197373372714646742235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (12731561233, 1), (600887316861667074761, 1)], hprime := hprime_12383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387325990913, Q := 2211141004800, lo := 712851, hi := 1425699, k := 11320239604765, N0 := 65118977367528974130008650438072843235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2887657, 1), (1823458909967, 1), (512836252929031, 1)], hprime := hprime_12384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2387106035507, Q := 2210937281280, lo := 713047, hi := 1426091, k := 11316082902215, N0 := 65106978468916154085904498355567196985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (467, 1), (18139157853899, 1), (2110713687408133, 1)], hprime := hprime_12385, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386986059831, Q := 2210826159360, lo := 713154, hi := 1426305, k := 11313815609915, N0 := 65100434081110286576376058347918073285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2699582586817760173185820375198759, 1)], hprime := hprime_12386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386806096317, Q := 2210659476480, lo := 713315, hi := 1426627, k := 11310414671465, N0 := 65090618116143616313932444482140131735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (569, 1), (2736137533, 1), (13234564164069056947, 1)], hprime := hprime_12387, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386786100371, Q := 2210640956160, lo := 713333, hi := 1426662, k := 11310036789415, N0 := 65089527499054144136760861174512637785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (385590044720560079006906555934437, 1)], hprime := hprime_12388, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386746108479, Q := 2210603915520, lo := 713368, hi := 1426734, k := 11309281025315, N0 := 65087346292285961160277652165733016285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (857, 1), (1778471, 1), (136219203538201708837669, 1)], hprime := hprime_12389, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386606136857, Q := 2210474273280, lo := 713493, hi := 1426984, k := 11306635850965, N0 := 65079712356410315210115975502995688235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (449, 1), (1107113574687171523493006309, 1)], hprime := hprime_12390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386546149019, Q := 2210418712320, lo := 713547, hi := 1427091, k := 11305502204815, N0 := 65076440806660273835060759251342236785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (2999, 1), (119684971841, 1), (6323224243491209, 1)], hprime := hprime_12391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386426173343, Q := 2210307590400, lo := 713654, hi := 1427306, k := 11303234912515, N0 := 65069897953857043485689945206313631485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (149, 1), (172633, 1), (82150047101, 1), (11715166316963, 1)], hprime := hprime_12392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386326193613, Q := 2210214988800, lo := 713744, hi := 1427485, k := 11301345502265, N0 := 65064445827786330824930544894813985735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (73237, 1), (56500797137, 1), (38355038797744393, 1)], hprime := hprime_12393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386246209829, Q := 2210140907520, lo := 713815, hi := 1427628, k := 11299833974065, N0 := 65060084291394328963482770284466467535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3989, 1), (49523, 1), (38903505731, 1), (351048914691337, 1)], hprime := hprime_12394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386086242261, Q := 2209992744960, lo := 713958, hi := 1427914, k := 11296810917665, N0 := 65051361657182507286346542767377293535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (1663, 1), (2791905689809458860256057503, 1)], hprime := hprime_12395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2386006258477, Q := 2209918663680, lo := 714030, hi := 1428057, k := 11295299389465, N0 := 65047000559362687470658089860635637735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (34303, 1), (56046724255863153821268121, 1)], hprime := hprime_12396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2385906278747, Q := 2209826062080, lo := 714120, hi := 1428236, k := 11293409979215, N0 := 65041549392668623034997205775773815985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7392967, 1), (364825212740671024368389917, 1)], hprime := hprime_12397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2385786303071, Q := 2209714940160, lo := 714227, hi := 1428451, k := 11291142686915, N0 := 65035008294154120868663678545168660285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11737289216651981, 1), (229769366906531339, 1)], hprime := hprime_12398, heq := rfl },
  { C := 3380195, D := 1824768, P := 1834238124553, Q := 1698868953600, lo := 7142772, hi := 14285541, k := 868022101765, N0 := 38441028852671606670863822140934314235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (56334307, 1), (25388160353, 1), (38433111846671, 1)], hprime := hprime_12399, heq := rfl }]
