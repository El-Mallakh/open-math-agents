-- fac_part_04.lean (t387): gap-table entries 1600..1999 (400 entries).
-- hprime_1600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_1600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (157217, 1), (57807295355030177314068781493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP3.primeP157217
  · exact FacP28.primeP57807295355030177314068781493

private theorem hprime_1601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (167, 1), (1699, 1), (85621, 1), (3636994001414827575454741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP167
  · exact FacP0.primeP1699
  · exact FacP3.primeP85621
  · exact FacP25.primeP3636994001414827575454741

private theorem hprime_1602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47599, 1), (1751452763, 1), (7676591285975117600351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP47599
  · exact FacP11.primeP1751452763
  · exact FacP24.primeP7676591285975117600351

private theorem hprime_1603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (7351, 1), (22604143, 1), (81943786945663720428763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP7351
  · exact FacP8.primeP22604143
  · exact FacP24.primeP81943786945663720428763

private theorem hprime_1604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12043, 1), (525982333, 1), (101009196052196465016937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12043
  · exact FacP11.primeP525982333
  · exact FacP24.primeP101009196052196465016937

private theorem hprime_1605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (14869, 1), (122654647, 1), (58886673821, 1), (30893673766607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP14869
  · exact FacP10.primeP122654647
  · exact FacP14.primeP58886673821
  · exact FacP17.primeP30893673766607

private theorem hprime_1606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2371, 1), (4957, 1), (54431587408557146030348872601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2371
  · exact FacP0.primeP4957
  · exact FacP28.primeP54431587408557146030348872601

private theorem hprime_1607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23827, 1), (66264058669, 1), (1803394141086822181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP23827
  · exact FacP14.primeP66264058669
  · exact FacP21.primeP1803394141086822181

private theorem hprime_1608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149, 1), (5729588923205626648444171873961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP29.primeP5729588923205626648444171873961

private theorem hprime_1609 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (37, 1), (283, 1), (43104931, 1), (67470297667176256820263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP283
  · exact FacP9.primeP43104931
  · exact FacP24.primeP67470297667176256820263

private theorem hprime_1610 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (7723, 1), (848959, 1), (255649561, 1), (76324628421930949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7723
  · exact FacP5.primeP848959
  · exact FacP10.primeP255649561
  · exact FacP20.primeP76324628421930949

private theorem hprime_1611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (41, 1), (313, 1), (49347091667, 1), (748393184296745254847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP313
  · exact FacP14.primeP49347091667
  · exact FacP23.primeP748393184296745254847

private theorem hprime_1612 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (127908935239913010517426399055449859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP127908935239913010517426399055449859

private theorem hprime_1613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1032311296619611, 1), (619457098272133363663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP1032311296619611
  · exact FacP23.primeP619457098272133363663

private theorem hprime_1614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (179, 1), (27361, 1), (782718093202402333694441021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP179
  · exact FacP1.primeP27361
  · exact FacP27.primeP782718093202402333694441021

private theorem hprime_1615 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (167, 1), (2161, 1), (273840470445323, 1), (1293804790478131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP2161
  · exact FacP18.primeP273840470445323
  · exact FacP19.primeP1293804790478131

private theorem hprime_1616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (31, 1), (333929, 1), (554233, 1), (3387181158663985038479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP4.primeP333929
  · exact FacP5.primeP554233
  · exact FacP24.primeP3387181158663985038479

private theorem hprime_1617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (647, 1), (986285261908943, 1), (913741392015923533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP647
  · exact FacP18.primeP986285261908943
  · exact FacP21.primeP913741392015923533

private theorem hprime_1618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (131, 1), (10627, 1), (2246051, 1), (2107586082360393652427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP131
  · exact FacP1.primeP10627
  · exact FacP6.primeP2246051
  · exact FacP23.primeP2107586082360393652427

private theorem hprime_1619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (17755763, 1), (1097094270283636459335612719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP17755763
  · exact FacP27.primeP1097094270283636459335612719

private theorem hprime_1620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7013889032193971819029648876972434737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7013889032193971819029648876972434737

private theorem hprime_1621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (41617, 1), (30933573755687, 1), (2869225672260881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP2.primeP41617
  · exact FacP17.primeP30933573755687
  · exact FacP19.primeP2869225672260881

private theorem hprime_1622 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (9473, 1), (217579, 1), (550615567519, 1), (8661564176861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP9473
  · exact FacP4.primeP217579
  · exact FacP15.primeP550615567519
  · exact FacP16.primeP8661564176861

private theorem hprime_1623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (29, 1), (62483, 1), (2358797083, 1), (7867304601712333363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP2.primeP62483
  · exact FacP12.primeP2358797083
  · exact FacP22.primeP7867304601712333363

private theorem hprime_1624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (246868857871, 1), (1568299469278559482909001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP14.primeP246868857871
  · exact FacP25.primeP1568299469278559482909001

private theorem hprime_1625 : ∀ q e, (q, e) ∈ [(5, 5), (7, 1), (23, 1), (47, 1), (21747189799380586034865132272501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP29.primeP21747189799380586034865132272501

private theorem hprime_1626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43798599469, 1), (13182119324855949952931597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP43798599469
  · exact FacP26.primeP13182119324855949952931597

private theorem hprime_1627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (617, 1), (3942521020663065444357220002559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP0.primeP617
  · exact FacP29.primeP3942521020663065444357220002559

private theorem hprime_1628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (97, 1), (268841, 1), (4622647, 1), (257381237285948472131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP97
  · exact FacP4.primeP268841
  · exact FacP7.primeP4622647
  · exact FacP23.primeP257381237285948472131

private theorem hprime_1629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1019849, 1), (1991770681, 1), (1035495528984924883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1019849
  · exact FacP12.primeP1991770681
  · exact FacP21.primeP1035495528984924883

private theorem hprime_1630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1680299408261, 1), (380127254599015168718839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1680299408261
  · exact FacP25.primeP380127254599015168718839

private theorem hprime_1631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (29, 1), (1075702627, 1), (2408821986668638393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP11.primeP1075702627
  · exact FacP21.primeP2408821986668638393

private theorem hprime_1632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (443, 1), (1441334997220656675529336149950431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP443
  · exact FacP30.primeP1441334997220656675529336149950431

private theorem hprime_1633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (254971806604426547221261884237494389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP254971806604426547221261884237494389

private theorem hprime_1634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (839585611326872608548144270090594097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP839585611326872608548144270090594097

private theorem hprime_1635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2575753, 1), (69631424953, 1), (3559405519416810607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2575753
  · exact FacP14.primeP69631424953
  · exact FacP21.primeP3559405519416810607

private theorem hprime_1636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (11251, 1), (12343, 1), (270401970651919424320519549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP11251
  · exact FacP1.primeP12343
  · exact FacP27.primeP270401970651919424320519549

private theorem hprime_1637 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (71, 1), (1289, 1), (99242489, 1), (2810759343701049485971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP1289
  · exact FacP9.primeP99242489
  · exact FacP23.primeP2810759343701049485971

private theorem hprime_1638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (16902943, 1), (866681126789, 1), (1075569167335963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP8.primeP16902943
  · exact FacP15.primeP866681126789
  · exact FacP18.primeP1075569167335963

private theorem hprime_1639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (294869, 1), (12959681085941357630646844219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP4.primeP294869
  · exact FacP27.primeP12959681085941357630646844219

private theorem hprime_1640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1607, 1), (4801, 1), (61360042347690158957327649959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1607
  · exact FacP0.primeP4801
  · exact FacP28.primeP61360042347690158957327649959

private theorem hprime_1641 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (2967921540144003134243226110320337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP2967921540144003134243226110320337

private theorem hprime_1642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (811991, 1), (375149994039409257927535703449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP811991
  · exact FacP28.primeP375149994039409257927535703449

private theorem hprime_1643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (31573, 1), (2865641, 1), (40762246514458651848277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP2.primeP31573
  · exact FacP6.primeP2865641
  · exact FacP24.primeP40762246514458651848277

private theorem hprime_1644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (54631, 1), (372108653133323735596374195413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP2.primeP54631
  · exact FacP28.primeP372108653133323735596374195413

private theorem hprime_1645 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (113, 1), (50705844146899668960673285678489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP113
  · exact FacP29.primeP50705844146899668960673285678489

private theorem hprime_1646 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (231931740180599, 1), (4066735427267043743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP18.primeP231931740180599
  · exact FacP21.primeP4066735427267043743

private theorem hprime_1647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2202983, 1), (2279911, 1), (127003221931605784355753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2202983
  · exact FacP6.primeP2279911
  · exact FacP25.primeP127003221931605784355753

private theorem hprime_1648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (251, 1), (74827, 1), (1324520103943, 1), (616167458050763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP251
  · exact FacP3.primeP74827
  · exact FacP15.primeP1324520103943
  · exact FacP18.primeP616167458050763

private theorem hprime_1649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7459, 1), (193556639063477, 1), (4851771128600661247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7459
  · exact FacP18.primeP193556639063477
  · exact FacP22.primeP4851771128600661247

private theorem hprime_1650 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (4624703, 1), (17328507936953, 1), (1591887642310057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP4624703
  · exact FacP17.primeP17328507936953
  · exact FacP19.primeP1591887642310057

private theorem hprime_1651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (58997, 1), (318503, 1), (827880070697355927365117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP2.primeP58997
  · exact FacP4.primeP318503
  · exact FacP25.primeP827880070697355927365117

private theorem hprime_1652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (61, 1), (2039, 1), (5519, 1), (180311, 1), (1825266782281709070559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP61
  · exact FacP0.primeP2039
  · exact FacP0.primeP5519
  · exact FacP4.primeP180311
  · exact FacP23.primeP1825266782281709070559

private theorem hprime_1653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (229, 1), (2971, 1), (1965443, 1), (3716677, 1), (2860818290932081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP229
  · exact FacP0.primeP2971
  · exact FacP6.primeP1965443
  · exact FacP7.primeP3716677
  · exact FacP19.primeP2860818290932081

private theorem hprime_1654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (7072321, 1), (1013082201093997879598411747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP7.primeP7072321
  · exact FacP27.primeP1013082201093997879598411747

private theorem hprime_1655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (107, 1), (2927, 1), (2158357, 1), (9219364941781199815733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP107
  · exact FacP0.primeP2927
  · exact FacP6.primeP2158357
  · exact FacP24.primeP9219364941781199815733

private theorem hprime_1656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13159, 1), (6230317, 1), (85410923845645248209891039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13159
  · exact FacP7.primeP6230317
  · exact FacP26.primeP85410923845645248209891039

private theorem hprime_1657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (1627, 1), (3457, 1), (3727, 1), (673567, 1), (244195612791053767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP1627
  · exact FacP0.primeP3457
  · exact FacP0.primeP3727
  · exact FacP5.primeP673567
  · exact FacP20.primeP244195612791053767

private theorem hprime_1658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1801, 1), (2819, 1), (3061631, 1), (1841804521, 1), (22266109429393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1801
  · exact FacP0.primeP2819
  · exact FacP7.primeP3061631
  · exact FacP12.primeP1841804521
  · exact FacP17.primeP22266109429393

private theorem hprime_1659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (41, 1), (24671, 1), (4366123, 1), (6604075397, 1), (917638835039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP1.primeP24671
  · exact FacP7.primeP4366123
  · exact FacP12.primeP6604075397
  · exact FacP15.primeP917638835039

private theorem hprime_1660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (469811, 1), (711751, 1), (2624834705394475333189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP469811
  · exact FacP5.primeP711751
  · exact FacP23.primeP2624834705394475333189

private theorem hprime_1661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (239, 1), (10399, 1), (128811536337746790678202189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP0.primeP239
  · exact FacP1.primeP10399
  · exact FacP26.primeP128811536337746790678202189

private theorem hprime_1662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (71, 1), (476867983, 1), (25052542633, 1), (15982587577483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP71
  · exact FacP11.primeP476867983
  · exact FacP13.primeP25052542633
  · exact FacP17.primeP15982587577483

private theorem hprime_1663 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 2), (23, 1), (4799, 1), (29033, 1), (3164655266124430103087533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP4799
  · exact FacP2.primeP29033
  · exact FacP25.primeP3164655266124430103087533

private theorem hprime_1664 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (4610999, 1), (25319663, 1), (1086037613, 1), (2104808749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP7.primeP4610999
  · exact FacP8.primeP25319663
  · exact FacP11.primeP1086037613
  · exact FacP12.primeP2104808749

private theorem hprime_1665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19644133321, 1), (23792529443, 1), (1363109423380769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP19644133321
  · exact FacP13.primeP23792529443
  · exact FacP19.primeP1363109423380769

private theorem hprime_1666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1489, 1), (1089017, 1), (98600808694705178218254701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1489
  · exact FacP6.primeP1089017
  · exact FacP26.primeP98600808694705178218254701

private theorem hprime_1667 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (238037, 1), (61434388907, 1), (1742445168557075887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP238037
  · exact FacP14.primeP61434388907
  · exact FacP21.primeP1742445168557075887

private theorem hprime_1668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11321, 1), (1384171, 1), (333636487, 1), (71218631418355411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11321
  · exact FacP6.primeP1384171
  · exact FacP10.primeP333636487
  · exact FacP20.primeP71218631418355411

private theorem hprime_1669 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (263, 1), (1808505789002771, 1), (40035002319298213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP19.primeP1808505789002771
  · exact FacP20.primeP40035002319298213

private theorem hprime_1670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (3700143108383149, 1), (50959083628140683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP19.primeP3700143108383149
  · exact FacP20.primeP50959083628140683

private theorem hprime_1671 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (907, 1), (401806040341, 1), (2529281368026883487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP907
  · exact FacP15.primeP401806040341
  · exact FacP21.primeP2529281368026883487

private theorem hprime_1672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (7649, 1), (2870815347505738719109993874479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP7649
  · exact FacP29.primeP2870815347505738719109993874479

private theorem hprime_1673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (829, 1), (10522495917551, 1), (7358515633945990537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP829
  · exact FacP16.primeP10522495917551
  · exact FacP22.primeP7358515633945990537

private theorem hprime_1674 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1951, 1), (16451, 1), (3968002914918871021206092837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1951
  · exact FacP1.primeP16451
  · exact FacP27.primeP3968002914918871021206092837

private theorem hprime_1675 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (21724841, 1), (73700952275517130992314261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP8.primeP21724841
  · exact FacP26.primeP73700952275517130992314261

private theorem hprime_1676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (636711183612518183312239932757381883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP636711183612518183312239932757381883

private theorem hprime_1677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (16039064773189, 1), (74331915925329901529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP17.primeP16039064773189
  · exact FacP22.primeP74331915925329901529

private theorem hprime_1678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2107265670835941067148028117627367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP2107265670835941067148028117627367

private theorem hprime_1679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (367, 1), (112774210255432588343190479664589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP367
  · exact FacP29.primeP112774210255432588343190479664589

private theorem hprime_1680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (149, 1), (4583, 1), (30449, 1), (43342291, 1), (131545004311695089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP149
  · exact FacP0.primeP4583
  · exact FacP2.primeP30449
  · exact FacP9.primeP43342291
  · exact FacP20.primeP131545004311695089

private theorem hprime_1681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (362018047, 1), (1758186734742743643211330931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP362018047
  · exact FacP27.primeP1758186734742743643211330931

private theorem hprime_1682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (103, 1), (45980388285849755106221940482893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP103
  · exact FacP29.primeP45980388285849755106221940482893

private theorem hprime_1683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (503, 1), (2341, 1), (154301453, 1), (178586357, 1), (13770156263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP503
  · exact FacP0.primeP2341
  · exact FacP10.primeP154301453
  · exact FacP10.primeP178586357
  · exact FacP13.primeP13770156263

private theorem hprime_1684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (151, 1), (1987743537162931203751404502547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP151
  · exact FacP28.primeP1987743537162931203751404502547

private theorem hprime_1685 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (673, 1), (1597, 1), (723053, 1), (37026922504879593180833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP673
  · exact FacP0.primeP1597
  · exact FacP5.primeP723053
  · exact FacP24.primeP37026922504879593180833

private theorem hprime_1686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (3951109, 1), (32146823, 1), (6446575500461499911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP7.primeP3951109
  · exact FacP9.primeP32146823
  · exact FacP22.primeP6446575500461499911

private theorem hprime_1687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (207485665663448869, 1), (821836163077605839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP20.primeP207485665663448869
  · exact FacP21.primeP821836163077605839

private theorem hprime_1688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (18141375809, 1), (27518727521, 1), (9726288206021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP13.primeP18141375809
  · exact FacP13.primeP27518727521
  · exact FacP16.primeP9726288206021

private theorem hprime_1689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (7129, 1), (2122441, 1), (756184853828121834909043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP0.primeP7129
  · exact FacP6.primeP2122441
  · exact FacP25.primeP756184853828121834909043

private theorem hprime_1690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (659, 1), (13171, 1), (26689591139, 1), (2745502260482438287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP659
  · exact FacP1.primeP13171
  · exact FacP13.primeP26689591139
  · exact FacP21.primeP2745502260482438287

private theorem hprime_1691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (419, 1), (4983833581, 1), (902107189394567780359849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP419
  · exact FacP12.primeP4983833581
  · exact FacP25.primeP902107189394567780359849

private theorem hprime_1692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (110195177, 1), (108896285157200323887931523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP110195177
  · exact FacP26.primeP108896285157200323887931523

private theorem hprime_1693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (181, 1), (337, 1), (617, 1), (139367, 1), (231053, 1), (521609591656799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP181
  · exact FacP0.primeP337
  · exact FacP0.primeP617
  · exact FacP3.primeP139367
  · exact FacP4.primeP231053
  · exact FacP18.primeP521609591656799

private theorem hprime_1694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (18523, 1), (22974947, 1), (36442116713846859457019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP1.primeP18523
  · exact FacP8.primeP22974947
  · exact FacP24.primeP36442116713846859457019

private theorem hprime_1695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (6679, 1), (29900779, 1), (57673669639, 1), (2399964467581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6679
  · exact FacP9.primeP29900779
  · exact FacP14.primeP57673669639
  · exact FacP16.primeP2399964467581

private theorem hprime_1696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (20683710220941970967015915764114813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP20683710220941970967015915764114813

private theorem hprime_1697 : ∀ q e, (q, e) ∈ [(5, 1), (192133, 1), (6483534359, 1), (50734959605367643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP4.primeP192133
  · exact FacP12.primeP6483534359
  · exact FacP20.primeP50734959605367643

private theorem hprime_1698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (144103, 1), (45658764910139745814845232490701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP144103
  · exact FacP29.primeP45658764910139745814845232490701

private theorem hprime_1699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1709, 1), (6320199762083, 1), (646913979580579888553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1709
  · exact FacP16.primeP6320199762083
  · exact FacP23.primeP646913979580579888553

private theorem hprime_1700 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (384303013, 1), (239380535179, 1), (1381785278782211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP384303013
  · exact FacP14.primeP239380535179
  · exact FacP19.primeP1381785278782211

private theorem hprime_1701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (2562167, 1), (73699183978125812730219741737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP6.primeP2562167
  · exact FacP28.primeP73699183978125812730219741737

private theorem hprime_1702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (547, 1), (7489, 1), (57047917, 1), (1573415783461014073421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP547
  · exact FacP0.primeP7489
  · exact FacP9.primeP57047917
  · exact FacP23.primeP1573415783461014073421

private theorem hprime_1703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41051911, 1), (80561722016404005986967338831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP41051911
  · exact FacP28.primeP80561722016404005986967338831

private theorem hprime_1704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (8063927, 1), (1078579714670540122252080887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP7.primeP8063927
  · exact FacP27.primeP1078579714670540122252080887

private theorem hprime_1705 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (181, 1), (5134128855851, 1), (8061319651978055797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP16.primeP5134128855851
  · exact FacP22.primeP8061319651978055797

private theorem hprime_1706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (80650802443622876836992816135004517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP80650802443622876836992816135004517

private theorem hprime_1707 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (47, 1), (151, 1), (784349, 1), (331303912879, 1), (51224650100287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP151
  · exact FacP5.primeP784349
  · exact FacP15.primeP331303912879
  · exact FacP17.primeP51224650100287

private theorem hprime_1708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (137, 1), (27919, 1), (205529, 1), (104472479, 1), (23665361405333357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP1.primeP27919
  · exact FacP4.primeP205529
  · exact FacP9.primeP104472479
  · exact FacP20.primeP23665361405333357

private theorem hprime_1709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (103, 1), (379, 1), (12964413820313936501345031101849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP103
  · exact FacP0.primeP379
  · exact FacP29.primeP12964413820313936501345031101849

private theorem hprime_1710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (443, 1), (522191, 1), (30185672177578455138803527691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP443
  · exact FacP5.primeP522191
  · exact FacP28.primeP30185672177578455138803527691

private theorem hprime_1711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (2459, 1), (907297, 1), (273917598812058540392071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP2459
  · exact FacP5.primeP907297
  · exact FacP25.primeP273917598812058540392071

private theorem hprime_1712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (971, 1), (13249, 1), (481837, 1), (13524661441, 1), (7573594868129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP971
  · exact FacP1.primeP13249
  · exact FacP5.primeP481837
  · exact FacP13.primeP13524661441
  · exact FacP16.primeP7573594868129

private theorem hprime_1713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (28410409, 1), (475487627605912546930556071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP8.primeP28410409
  · exact FacP27.primeP475487627605912546930556071

private theorem hprime_1714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (127609, 1), (534350413, 1), (66949056260025402571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP127609
  · exact FacP11.primeP534350413
  · exact FacP22.primeP66949056260025402571

private theorem hprime_1715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9987103547, 1), (37263691157508633092914673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP9987103547
  · exact FacP26.primeP37263691157508633092914673

private theorem hprime_1716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6981722517580539708671794985063643881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6981722517580539708671794985063643881

private theorem hprime_1717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (523049, 1), (1213595285134928554867553652181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP523049
  · exact FacP28.primeP1213595285134928554867553652181

private theorem hprime_1718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6161104163, 1), (87159171530105622497325827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP12.primeP6161104163
  · exact FacP26.primeP87159171530105622497325827

private theorem hprime_1719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (90659534467, 1), (411817400035738700338513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP14.primeP90659534467
  · exact FacP25.primeP411817400035738700338513

private theorem hprime_1720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (29, 1), (41, 1), (915338014700111671108910419721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP28.primeP915338014700111671108910419721

private theorem hprime_1721 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (347, 1), (373, 1), (577, 1), (3768967, 1), (2348428527753429886789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP347
  · exact FacP0.primeP373
  · exact FacP0.primeP577
  · exact FacP7.primeP3768967
  · exact FacP23.primeP2348428527753429886789

private theorem hprime_1722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (24917, 1), (1589549693, 1), (412244420110675238129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP24917
  · exact FacP11.primeP1589549693
  · exact FacP23.primeP412244420110675238129

private theorem hprime_1723 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41325983, 1), (8251174439, 1), (372157718388781583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP41325983
  · exact FacP13.primeP8251174439
  · exact FacP21.primeP372157718388781583

private theorem hprime_1724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2386751111055710209, 1), (2923917313119259801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP2386751111055710209
  · exact FacP21.primeP2923917313119259801

private theorem hprime_1725 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (19, 1), (31, 1), (14902731484407592261803570019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP27.primeP14902731484407592261803570019

private theorem hprime_1726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (23, 1), (307, 1), (142966919177, 1), (40035027356250163243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP14.primeP142966919177
  · exact FacP22.primeP40035027356250163243

private theorem hprime_1727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (35267, 1), (893033, 1), (18499892480398068364512257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP35267
  · exact FacP5.primeP893033
  · exact FacP26.primeP18499892480398068364512257

private theorem hprime_1728 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (67, 1), (4177, 1), (46993, 1), (741969896158550180250253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP4177
  · exact FacP2.primeP46993
  · exact FacP25.primeP741969896158550180250253

private theorem hprime_1729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (127, 1), (2001392844395939770565621077633669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP127
  · exact FacP30.primeP2001392844395939770565621077633669

private theorem hprime_1730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (634195144871413487247621982278683213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP634195144871413487247621982278683213

private theorem hprime_1731 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (78774467, 1), (1610032521492521824245809887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP78774467
  · exact FacP27.primeP1610032521492521824245809887

private theorem hprime_1732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (139, 1), (1787, 1), (40410679, 1), (11350398724789664778779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP139
  · exact FacP0.primeP1787
  · exact FacP9.primeP40410679
  · exact FacP24.primeP11350398724789664778779

private theorem hprime_1733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (563, 1), (2939, 1), (230519633161, 1), (38653694226262517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP563
  · exact FacP0.primeP2939
  · exact FacP14.primeP230519633161
  · exact FacP20.primeP38653694226262517

private theorem hprime_1734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2089, 1), (1007857145732065145060015811173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP2089
  · exact FacP28.primeP1007857145732065145060015811173

private theorem hprime_1735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (95655972828863, 1), (1597980510062052707083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP95655972828863
  · exact FacP23.primeP1597980510062052707083

private theorem hprime_1736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (271, 1), (603907610511171229078446322072939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP30.primeP603907610511171229078446322072939

private theorem hprime_1737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (153913, 1), (261946620747866254635242624881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP3.primeP153913
  · exact FacP28.primeP261946620747866254635242624881

private theorem hprime_1738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (508951, 1), (1507171, 1), (826332585491484590061877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP508951
  · exact FacP6.primeP1507171
  · exact FacP25.primeP826332585491484590061877

private theorem hprime_1739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1531, 1), (484316797, 1), (9405499701009250755492943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1531
  · exact FacP11.primeP484316797
  · exact FacP26.primeP9405499701009250755492943

private theorem hprime_1740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (189947287, 1), (1958773282386551390016620039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP189947287
  · exact FacP27.primeP1958773282386551390016620039

private theorem hprime_1741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (2791, 1), (2817293951139575670237181347743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP2791
  · exact FacP29.primeP2817293951139575670237181347743

private theorem hprime_1742 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (67, 1), (181, 1), (1297298133297163043648908206233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP181
  · exact FacP28.primeP1297298133297163043648908206233

private theorem hprime_1743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5197, 1), (37649, 1), (5943803, 1), (544888976620271939321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5197
  · exact FacP2.primeP37649
  · exact FacP7.primeP5943803
  · exact FacP23.primeP544888976620271939321

private theorem hprime_1744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (239, 1), (1699, 1), (1262152425092301182462259411887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP239
  · exact FacP0.primeP1699
  · exact FacP28.primeP1262152425092301182462259411887

private theorem hprime_1745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (307, 1), (443, 1), (7229, 1), (97847, 1), (83358991620791650091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP307
  · exact FacP0.primeP443
  · exact FacP0.primeP7229
  · exact FacP3.primeP97847
  · exact FacP22.primeP83358991620791650091

private theorem hprime_1746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (647, 1), (40156427, 1), (268324664084582523079966727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP647
  · exact FacP9.primeP40156427
  · exact FacP27.primeP268324664084582523079966727

private theorem hprime_1747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (421, 1), (483662567, 1), (113604375821836130219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP421
  · exact FacP11.primeP483662567
  · exact FacP23.primeP113604375821836130219

private theorem hprime_1748 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (23, 1), (241844838312563, 1), (5514012484594143917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP18.primeP241844838312563
  · exact FacP22.primeP5514012484594143917

private theorem hprime_1749 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (31, 1), (2417077449113, 1), (966554499051768611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP16.primeP2417077449113
  · exact FacP21.primeP966554499051768611

private theorem hprime_1750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2169617, 1), (22232807795567996512306633427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2169617
  · exact FacP27.primeP22232807795567996512306633427

private theorem hprime_1751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (59, 1), (2937329, 1), (82402973, 1), (117636942285515459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP59
  · exact FacP7.primeP2937329
  · exact FacP9.primeP82402973
  · exact FacP20.primeP117636942285515459

private theorem hprime_1752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6970252393191279283880144458193708861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6970252393191279283880144458193708861

private theorem hprime_1753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (353, 1), (1676561, 1), (33796109, 1), (348449712917434904669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP353
  · exact FacP6.primeP1676561
  · exact FacP9.primeP33796109
  · exact FacP23.primeP348449712917434904669

private theorem hprime_1754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (15934943, 1), (129714329, 1), (1794933452704893623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP15934943
  · exact FacP10.primeP129714329
  · exact FacP21.primeP1794933452704893623

private theorem hprime_1755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8881969, 1), (189114007, 1), (376936653126891949459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP8881969
  · exact FacP10.primeP189114007
  · exact FacP23.primeP376936653126891949459

private theorem hprime_1756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (937, 1), (4801, 1), (7077612643, 1), (50078842313089519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP0.primeP937
  · exact FacP0.primeP4801
  · exact FacP12.primeP7077612643
  · exact FacP20.primeP50078842313089519

private theorem hprime_1757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (397, 1), (10781, 1), (8440521039173, 1), (1872414300758983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP397
  · exact FacP1.primeP10781
  · exact FacP16.primeP8440521039173
  · exact FacP19.primeP1872414300758983

private theorem hprime_1758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (8597857, 1), (1795408030597722839511126961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP8.primeP8597857
  · exact FacP27.primeP1795408030597722839511126961

private theorem hprime_1759 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (281, 1), (40543, 1), (13654747, 1), (195292028452550504227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP281
  · exact FacP2.primeP40543
  · exact FacP8.primeP13654747
  · exact FacP23.primeP195292028452550504227

private theorem hprime_1760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (131, 1), (6287, 1), (1601470379, 1), (23897946675236686069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP131
  · exact FacP0.primeP6287
  · exact FacP11.primeP1601470379
  · exact FacP22.primeP23897946675236686069

private theorem hprime_1761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (449, 1), (49157, 1), (223711, 1), (341924563, 1), (28561852975009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP449
  · exact FacP2.primeP49157
  · exact FacP4.primeP223711
  · exact FacP10.primeP341924563
  · exact FacP17.primeP28561852975009

private theorem hprime_1762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1087, 1), (4861, 1), (110242090848136809708382311149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1087
  · exact FacP0.primeP4861
  · exact FacP28.primeP110242090848136809708382311149

private theorem hprime_1763 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (8941, 1), (112921, 1), (266687, 1), (171698257, 1), (2099346143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP8941
  · exact FacP3.primeP112921
  · exact FacP4.primeP266687
  · exact FacP10.primeP171698257
  · exact FacP12.primeP2099346143

private theorem hprime_1764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (461, 1), (4408531500111439, 1), (9724021959153673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP0.primeP461
  · exact FacP19.primeP4408531500111439
  · exact FacP19.primeP9724021959153673

private theorem hprime_1765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (191, 1), (929692963, 1), (2064261591766279025291713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP191
  · exact FacP11.primeP929692963
  · exact FacP25.primeP2064261591766279025291713

private theorem hprime_1766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (1367, 1), (5086153, 1), (694430834683933242969319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP1367
  · exact FacP7.primeP5086153
  · exact FacP25.primeP694430834683933242969319

private theorem hprime_1767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (22877, 1), (1002375490140821, 1), (5911362195587339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP22877
  · exact FacP18.primeP1002375490140821
  · exact FacP19.primeP5911362195587339

private theorem hprime_1768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (349, 1), (653, 1), (19141, 1), (95905633463, 1), (1448719682713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP349
  · exact FacP0.primeP653
  · exact FacP1.primeP19141
  · exact FacP14.primeP95905633463
  · exact FacP15.primeP1448719682713

private theorem hprime_1769 : ∀ q e, (q, e) ∈ [(5, 3), (23, 1), (2878091773, 1), (25409933770726807793471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP12.primeP2878091773
  · exact FacP24.primeP25409933770726807793471

private theorem hprime_1770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6577337297613749517718362807659547199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6577337297613749517718362807659547199

private theorem hprime_1771 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3692261, 1), (93682921, 1), (365625864695586379399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3692261
  · exact FacP9.primeP93682921
  · exact FacP23.primeP365625864695586379399

private theorem hprime_1772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (47, 1), (17623, 1), (333803, 1), (1260375253, 1), (1360966297963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP47
  · exact FacP1.primeP17623
  · exact FacP4.primeP333803
  · exact FacP11.primeP1260375253
  · exact FacP15.primeP1360966297963

private theorem hprime_1773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1063, 1), (1153, 1), (91411, 1), (2701838779952667139916041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1063
  · exact FacP0.primeP1153
  · exact FacP3.primeP91411
  · exact FacP25.primeP2701838779952667139916041

private theorem hprime_1774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (124550234112281, 1), (25102826334059119187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP18.primeP124550234112281
  · exact FacP22.primeP25102826334059119187

private theorem hprime_1775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (683, 1), (313669, 1), (3910081693929367118597956747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP683
  · exact FacP4.primeP313669
  · exact FacP27.primeP3910081693929367118597956747

private theorem hprime_1776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (419, 1), (541, 1), (212658507257444440254393759737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP419
  · exact FacP0.primeP541
  · exact FacP28.primeP212658507257444440254393759737

private theorem hprime_1777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24697, 1), (18379177, 1), (977533635971, 1), (15689123191421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP24697
  · exact FacP8.primeP18379177
  · exact FacP15.primeP977533635971
  · exact FacP17.primeP15689123191421

private theorem hprime_1778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (59, 1), (14261137765157014711525974017287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP59
  · exact FacP29.primeP14261137765157014711525974017287

private theorem hprime_1779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1295657236652791, 1), (5372037487576617168847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1295657236652791
  · exact FacP24.primeP5372037487576617168847

private theorem hprime_1780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (71, 1), (58099, 1), (315804334647448209561084529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP71
  · exact FacP2.primeP58099
  · exact FacP27.primeP315804334647448209561084529

private theorem hprime_1781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2459, 1), (32751881, 1), (2650031749, 1), (397060188113231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2459
  · exact FacP9.primeP32751881
  · exact FacP12.primeP2650031749
  · exact FacP18.primeP397060188113231

private theorem hprime_1782 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (37, 1), (144917, 1), (82011210769, 1), (1500200189184849671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP3.primeP144917
  · exact FacP14.primeP82011210769
  · exact FacP21.primeP1500200189184849671

private theorem hprime_1783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31337, 1), (157477, 1), (4947853, 1), (29448229, 1), (9677948715157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP31337
  · exact FacP3.primeP157477
  · exact FacP7.primeP4947853
  · exact FacP9.primeP29448229
  · exact FacP16.primeP9677948715157

private theorem hprime_1784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (18257, 1), (2661906940920295423939535925059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP18257
  · exact FacP28.primeP2661906940920295423939535925059

private theorem hprime_1785 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (661, 1), (270653, 1), (272442585659, 1), (2592327754050367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP4.primeP270653
  · exact FacP15.primeP272442585659
  · exact FacP19.primeP2592327754050367

private theorem hprime_1786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13073597, 1), (4063570294322075919945533543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP13073597
  · exact FacP27.primeP4063570294322075919945533543

private theorem hprime_1787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (402732269, 1), (58290826501, 1), (5023628522245063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP10.primeP402732269
  · exact FacP14.primeP58290826501
  · exact FacP19.primeP5023628522245063

private theorem hprime_1788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (20662127, 1), (85364172585971, 1), (358137068897579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP20662127
  · exact FacP17.primeP85364172585971
  · exact FacP18.primeP358137068897579

private theorem hprime_1789 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (12536529392887, 1), (525669351884354941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP16.primeP12536529392887
  · exact FacP21.primeP525669351884354941

private theorem hprime_1790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (43, 1), (861810750739584926754513146603911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP861810750739584926754513146603911

private theorem hprime_1791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (937, 1), (674028428234971532181737904371329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP937
  · exact FacP30.primeP674028428234971532181737904371329

private theorem hprime_1792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (163, 1), (383, 1), (5741, 1), (318207863764260423897820099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP163
  · exact FacP0.primeP383
  · exact FacP0.primeP5741
  · exact FacP27.primeP318207863764260423897820099

private theorem hprime_1793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (113713233701748971859641663705173861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP113713233701748971859641663705173861

private theorem hprime_1794 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (93175603, 1), (38703644627, 1), (99706897391399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP9.primeP93175603
  · exact FacP13.primeP38703644627
  · exact FacP17.primeP99706897391399

private theorem hprime_1795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (271, 1), (6301189, 1), (299942136296551714671019387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP7.primeP6301189
  · exact FacP27.primeP299942136296551714671019387

private theorem hprime_1796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23716603, 1), (84138220197439, 1), (316391016075391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP23716603
  · exact FacP17.primeP84138220197439
  · exact FacP18.primeP316391016075391

private theorem hprime_1797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (409, 1), (6393808340554601544809570501947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP409
  · exact FacP29.primeP6393808340554601544809570501947

private theorem hprime_1798 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (89, 1), (1019, 1), (9539, 1), (145943115511795332374214757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP1019
  · exact FacP1.primeP9539
  · exact FacP26.primeP145943115511795332374214757

private theorem hprime_1799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (298697207, 1), (25830742271, 1), (901371031794723211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP298697207
  · exact FacP13.primeP25830742271
  · exact FacP21.primeP901371031794723211

private theorem hprime_1800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4651, 1), (1495207495386628756916025248571083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4651
  · exact FacP30.primeP1495207495386628756916025248571083

private theorem hprime_1801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12967, 1), (149558066232821258372248852505413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP12967
  · exact FacP29.primeP149558066232821258372248852505413

private theorem hprime_1802 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (17, 1), (23, 1), (167, 1), (503, 1), (924224687, 1), (19385972048851691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP503
  · exact FacP11.primeP924224687
  · exact FacP20.primeP19385972048851691

private theorem hprime_1803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (845460937, 1), (3859383355781, 1), (350660361022421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP845460937
  · exact FacP16.primeP3859383355781
  · exact FacP18.primeP350660361022421

private theorem hprime_1804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (243433, 1), (1631243, 1), (1588945191470976320799817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP243433
  · exact FacP6.primeP1631243
  · exact FacP25.primeP1588945191470976320799817

private theorem hprime_1805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (103, 1), (34939, 1), (73847, 1), (103043, 1), (8189697425678181289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP103
  · exact FacP2.primeP34939
  · exact FacP3.primeP73847
  · exact FacP3.primeP103043
  · exact FacP22.primeP8189697425678181289

private theorem hprime_1806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (48526782681629144880270735251972281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP48526782681629144880270735251972281

private theorem hprime_1807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (91301519, 1), (243972212904741674600352139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP91301519
  · exact FacP26.primeP243972212904741674600352139

private theorem hprime_1808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2221, 1), (3851, 1), (1100827457, 1), (5115899909623154123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2221
  · exact FacP0.primeP3851
  · exact FacP11.primeP1100827457
  · exact FacP22.primeP5115899909623154123

private theorem hprime_1809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (589917827, 1), (18001470992495477133546121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP11.primeP589917827
  · exact FacP26.primeP18001470992495477133546121

private theorem hprime_1810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1303, 1), (24952951, 1), (19399599900776432272487549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1303
  · exact FacP8.primeP24952951
  · exact FacP26.primeP19399599900776432272487549

private theorem hprime_1811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (37, 2), (53, 1), (497279, 1), (1028131230803612073519677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP53
  · exact FacP5.primeP497279
  · exact FacP25.primeP1028131230803612073519677

private theorem hprime_1812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (659, 1), (15252793973, 1), (19411274899, 1), (2412728912201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP659
  · exact FacP13.primeP15252793973
  · exact FacP13.primeP19411274899
  · exact FacP16.primeP2412728912201

private theorem hprime_1813 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (4348701405213239101320825928715821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP30.primeP4348701405213239101320825928715821

private theorem hprime_1814 : ∀ q e, (q, e) ∈ [(5, 2), (19, 2), (31, 1), (8849, 1), (16619, 1), (1520074845579886480993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP8849
  · exact FacP1.primeP16619
  · exact FacP23.primeP1520074845579886480993

private theorem hprime_1815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1097, 1), (9601, 1), (6114057527988180410031200561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1097
  · exact FacP1.primeP9601
  · exact FacP27.primeP6114057527988180410031200561

private theorem hprime_1816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (630394625655657276940545531974789387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP630394625655657276940545531974789387

private theorem hprime_1817 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (41, 1), (22935855555663205357349120237497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP29.primeP22935855555663205357349120237497

private theorem hprime_1818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (6498421578574757428372529020036207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP30.primeP6498421578574757428372529020036207

private theorem hprime_1819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (4583, 1), (6917513, 1), (66328881490704653383441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP4583
  · exact FacP7.primeP6917513
  · exact FacP24.primeP66328881490704653383441

private theorem hprime_1820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (9887, 1), (458173, 1), (4686080653, 1), (576087655861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP9887
  · exact FacP5.primeP458173
  · exact FacP12.primeP4686080653
  · exact FacP15.primeP576087655861

private theorem hprime_1821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (876442679019170096104807446264259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP876442679019170096104807446264259

private theorem hprime_1822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (18061, 1), (163393, 1), (79059619, 1), (206391427429138949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP18061
  · exact FacP4.primeP163393
  · exact FacP9.primeP79059619
  · exact FacP20.primeP206391427429138949

private theorem hprime_1823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6945432806330299254978196363107889651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6945432806330299254978196363107889651

private theorem hprime_1824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (193, 1), (1543, 1), (189509, 1), (170689703, 1), (559653971436947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP0.primeP193
  · exact FacP0.primeP1543
  · exact FacP4.primeP189509
  · exact FacP10.primeP170689703
  · exact FacP18.primeP559653971436947

private theorem hprime_1825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (36784873, 1), (17126305063538511189097967653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP36784873
  · exact FacP27.primeP17126305063538511189097967653

private theorem hprime_1826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (2203, 1), (3716171, 1), (18200268979, 1), (325201280120957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP2203
  · exact FacP7.primeP3716171
  · exact FacP13.primeP18200268979
  · exact FacP18.primeP325201280120957

private theorem hprime_1827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (31, 1), (37, 1), (41, 1), (411796094531, 1), (12365174519206746113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP37
  · exact FacP0.primeP41
  · exact FacP15.primeP411796094531
  · exact FacP22.primeP12365174519206746113

private theorem hprime_1828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (2905384003662762093655366074999743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP30.primeP2905384003662762093655366074999743

private theorem hprime_1829 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (59908645409, 1), (84107501523309970073677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP59908645409
  · exact FacP24.primeP84107501523309970073677

private theorem hprime_1830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (11161354145287, 1), (133919712988789619597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP16.primeP11161354145287
  · exact FacP23.primeP133919712988789619597

private theorem hprime_1831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (577, 1), (857, 1), (5827, 1), (59447, 1), (54875500758404635609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP577
  · exact FacP0.primeP857
  · exact FacP0.primeP5827
  · exact FacP2.primeP59447
  · exact FacP22.primeP54875500758404635609

private theorem hprime_1832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (13151, 1), (491003, 1), (4535227, 1), (62364151, 1), (316369692259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP13151
  · exact FacP5.primeP491003
  · exact FacP7.primeP4535227
  · exact FacP9.primeP62364151
  · exact FacP15.primeP316369692259

private theorem hprime_1833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (1559, 1), (292238231, 1), (6068342633, 1), (84694819291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1559
  · exact FacP10.primeP292238231
  · exact FacP12.primeP6068342633
  · exact FacP14.primeP84694819291

private theorem hprime_1834 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (1997, 1), (6963907, 1), (39854779, 1), (11057635909390613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1997
  · exact FacP7.primeP6963907
  · exact FacP9.primeP39854779
  · exact FacP19.primeP11057635909390613

private theorem hprime_1835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (593, 1), (7673, 1), (521206665705233, 1), (816973704813353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP593
  · exact FacP0.primeP7673
  · exact FacP18.primeP521206665705233
  · exact FacP18.primeP816973704813353

private theorem hprime_1836 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (89, 1), (3285120731, 1), (103783876109819416675651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP12.primeP3285120731
  · exact FacP24.primeP103783876109819416675651

private theorem hprime_1837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (919, 1), (1290637, 1), (94675781, 1), (29319295700083873103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP919
  · exact FacP6.primeP1290637
  · exact FacP9.primeP94675781
  · exact FacP22.primeP29319295700083873103

private theorem hprime_1838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (89, 1), (223, 1), (4457, 1), (75417553831, 1), (33559656321342311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP89
  · exact FacP0.primeP223
  · exact FacP0.primeP4457
  · exact FacP14.primeP75417553831
  · exact FacP20.primeP33559656321342311

private theorem hprime_1839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (211, 1), (1311631114945393507776236846006723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP30.primeP1311631114945393507776236846006723

private theorem hprime_1840 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1019, 1), (1381, 1), (226783, 1), (84914274123322057895881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1019
  · exact FacP0.primeP1381
  · exact FacP4.primeP226783
  · exact FacP24.primeP84914274123322057895881

private theorem hprime_1841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4051819, 1), (25004143, 1), (5069375219, 1), (1225337801659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP4051819
  · exact FacP8.primeP25004143
  · exact FacP12.primeP5069375219
  · exact FacP15.primeP1225337801659

private theorem hprime_1842 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (1553, 1), (453833, 1), (853133, 1), (41859942906307677703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1553
  · exact FacP5.primeP453833
  · exact FacP5.primeP853133
  · exact FacP22.primeP41859942906307677703

private theorem hprime_1843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (2371, 1), (70999867, 1), (41664048419271785340103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP0.primeP2371
  · exact FacP9.primeP70999867
  · exact FacP24.primeP41664048419271785340103

private theorem hprime_1844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (71, 1), (2693, 1), (2953, 1), (24974707, 1), (225801839, 1), (3099024919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP71
  · exact FacP0.primeP2693
  · exact FacP0.primeP2953
  · exact FacP8.primeP24974707
  · exact FacP10.primeP225801839
  · exact FacP12.primeP3099024919

private theorem hprime_1845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (30259, 1), (3030739, 1), (27328412868270817268153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP2.primeP30259
  · exact FacP7.primeP3030739
  · exact FacP24.primeP27328412868270817268153

private theorem hprime_1846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (593, 1), (9043966594387, 1), (8972725508415330997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP593
  · exact FacP16.primeP9043966594387
  · exact FacP22.primeP8972725508415330997

private theorem hprime_1847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (402611249, 1), (54141561443, 1), (150992686722296603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP402611249
  · exact FacP14.primeP54141561443
  · exact FacP20.primeP150992686722296603

private theorem hprime_1848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (421, 1), (9899365519, 1), (35749332685454961593413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP421
  · exact FacP13.primeP9899365519
  · exact FacP24.primeP35749332685454961593413

private theorem hprime_1849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6619, 1), (16086671, 1), (94487123, 1), (62516436148685261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6619
  · exact FacP8.primeP16086671
  · exact FacP9.primeP94487123
  · exact FacP20.primeP62516436148685261

private theorem hprime_1850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (4463, 1), (73643, 1), (973185406447, 1), (20913889403453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4463
  · exact FacP3.primeP73643
  · exact FacP15.primeP973185406447
  · exact FacP17.primeP20913889403453

private theorem hprime_1851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12107, 1), (2434932024839, 1), (21333842867266812643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12107
  · exact FacP16.primeP2434932024839
  · exact FacP22.primeP21333842867266812643

private theorem hprime_1852 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (57601133, 1), (1832642527, 1), (62710985060373197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP9.primeP57601133
  · exact FacP12.primeP1832642527
  · exact FacP20.primeP62710985060373197

private theorem hprime_1853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (177967, 1), (1924189612759, 1), (130772160275226497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP4.primeP177967
  · exact FacP16.primeP1924189612759
  · exact FacP20.primeP130772160275226497

private theorem hprime_1854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (983, 1), (71597, 1), (29862408112161694967002507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP983
  · exact FacP3.primeP71597
  · exact FacP26.primeP29862408112161694967002507

private theorem hprime_1855 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (15649, 1), (45853, 1), (175254569404484822060756867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15649
  · exact FacP2.primeP45853
  · exact FacP26.primeP175254569404484822060756867

private theorem hprime_1856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4813, 1), (1358874809451001280447175946028723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4813
  · exact FacP30.primeP1358874809451001280447175946028723

private theorem hprime_1857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6574738788403036632897267465861183161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6574738788403036632897267465861183161

private theorem hprime_1858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (13469, 1), (13718687, 1), (3686194459916329590571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP1.primeP13469
  · exact FacP8.primeP13718687
  · exact FacP24.primeP3686194459916329590571

private theorem hprime_1859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1759, 1), (25463, 1), (46776907, 1), (10920426299, 1), (303099077579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1759
  · exact FacP1.primeP25463
  · exact FacP9.primeP46776907
  · exact FacP13.primeP10920426299
  · exact FacP15.primeP303099077579

private theorem hprime_1860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (10103, 1), (38729, 1), (94502411271488340712815103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP10103
  · exact FacP2.primeP38729
  · exact FacP26.primeP94502411271488340712815103

private theorem hprime_1861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (458629, 1), (48636671, 1), (28178648621979503876831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP458629
  · exact FacP9.primeP48636671
  · exact FacP24.primeP28178648621979503876831

private theorem hprime_1862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (619, 1), (1511, 1), (7413584754180581825832189594659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP619
  · exact FacP0.primeP1511
  · exact FacP29.primeP7413584754180581825832189594659

private theorem hprime_1863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (4826279, 1), (4520865758337025318278747257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4826279
  · exact FacP27.primeP4520865758337025318278747257

private theorem hprime_1864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14287103, 1), (43988127163051148556382564051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP14287103
  · exact FacP28.primeP43988127163051148556382564051

private theorem hprime_1865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (3583, 1), (1276967, 1), (3346482020718523661463887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3583
  · exact FacP6.primeP1276967
  · exact FacP25.primeP3346482020718523661463887

private theorem hprime_1866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (17, 1), (9189070908213307, 1), (429780553731230839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP19.primeP9189070908213307
  · exact FacP21.primeP429780553731230839

private theorem hprime_1867 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (479, 1), (858978794543, 1), (282959197420812318629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP15.primeP858978794543
  · exact FacP23.primeP282959197420812318629

private theorem hprime_1868 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (67, 1), (4729, 1), (8436650041069924299167583149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP67
  · exact FacP0.primeP4729
  · exact FacP27.primeP8436650041069924299167583149

private theorem hprime_1869 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (222982730840053, 1), (2950206236841517024169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP222982730840053
  · exact FacP24.primeP2950206236841517024169

private theorem hprime_1870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (701, 1), (929, 1), (5680996846328874950101676761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP701
  · exact FacP0.primeP929
  · exact FacP27.primeP5680996846328874950101676761

private theorem hprime_1871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (163447671851927, 1), (126319086603259387237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP18.primeP163447671851927
  · exact FacP23.primeP126319086603259387237

private theorem hprime_1872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (627962570588986833571185961970878679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP627962570588986833571185961970878679

private theorem hprime_1873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6929419077787736370928345924472175823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6929419077787736370928345924472175823

private theorem hprime_1874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (73, 1), (26021, 1), (125261, 1), (79914119, 1), (1912310823165529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP1.primeP26021
  · exact FacP3.primeP125261
  · exact FacP9.primeP79914119
  · exact FacP19.primeP1912310823165529

private theorem hprime_1875 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (2920091418178285489569227962237909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP2920091418178285489569227962237909

private theorem hprime_1876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (32537, 1), (101067485722154071772274560242127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP32537
  · exact FacP29.primeP101067485722154071772274560242127

private theorem hprime_1877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (145349, 1), (2508762375301660661915649207791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP3.primeP145349
  · exact FacP28.primeP2508762375301660661915649207791

private theorem hprime_1878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2100971875483966637998432786182869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP2100971875483966637998432786182869

private theorem hprime_1879 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (941, 1), (1934440251891174892126498889179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP941
  · exact FacP28.primeP1934440251891174892126498889179

private theorem hprime_1880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (1942986401, 1), (9118155664287206640190709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP12.primeP1942986401
  · exact FacP26.primeP9118155664287206640190709

private theorem hprime_1881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (547, 1), (293128659718088749189054901290559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP547
  · exact FacP29.primeP293128659718088749189054901290559

private theorem hprime_1882 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (53, 1), (22441, 1), (464033, 1), (614399767, 1), (41830571732249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP1.primeP22441
  · exact FacP5.primeP464033
  · exact FacP11.primeP614399767
  · exact FacP17.primeP41830571732249

private theorem hprime_1883 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (331, 1), (12373, 1), (6128366310374705853092277743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP1.primeP12373
  · exact FacP27.primeP6128366310374705853092277743

private theorem hprime_1884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6925609009430507689146368257030709483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6925609009430507689146368257030709483

private theorem hprime_1885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (36905353262024995974837761336986519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP36905353262024995974837761336986519

private theorem hprime_1886 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1237, 1), (101429811927769715168332978226963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1237
  · exact FacP29.primeP101429811927769715168332978226963

private theorem hprime_1887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3709517503, 1), (32492980633, 1), (5203941623762741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3709517503
  · exact FacP13.primeP32492980633
  · exact FacP19.primeP5203941623762741

private theorem hprime_1888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173629139141954869, 1), (18930279900867770263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP173629139141954869
  · exact FacP22.primeP18930279900867770263

private theorem hprime_1889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (63545093, 1), (231760736737, 1), (470102694854761219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP63545093
  · exact FacP14.primeP231760736737
  · exact FacP21.primeP470102694854761219

private theorem hprime_1890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (47191029964366038426206929579066591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP47191029964366038426206929579066591

private theorem hprime_1891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8831, 1), (502393, 1), (23478233, 1), (8738137536685859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP8831
  · exact FacP5.primeP502393
  · exact FacP8.primeP23478233
  · exact FacP19.primeP8738137536685859

private theorem hprime_1892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (521908957, 1), (25563181626647087859249713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP11.primeP521908957
  · exact FacP26.primeP25563181626647087859249713

private theorem hprime_1893 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (379, 1), (10216624927, 1), (169757156279686693127341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP379
  · exact FacP13.primeP10216624927
  · exact FacP25.primeP169757156279686693127341

private theorem hprime_1894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (89, 1), (4741463, 1), (565643200253975307490644859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP89
  · exact FacP7.primeP4741463
  · exact FacP27.primeP565643200253975307490644859

private theorem hprime_1895 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 2), (59, 1), (71, 1), (186553718515499, 1), (410390238464989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP71
  · exact FacP18.primeP186553718515499
  · exact FacP18.primeP410390238464989

private theorem hprime_1896 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (41315869346963, 1), (22729661959469217757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP17.primeP41315869346963
  · exact FacP22.primeP22729661959469217757

private theorem hprime_1897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (577, 1), (8419, 1), (88381973, 1), (14482572571, 1), (132107464201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP577
  · exact FacP0.primeP8419
  · exact FacP9.primeP88381973
  · exact FacP13.primeP14482572571
  · exact FacP14.primeP132107464201

private theorem hprime_1898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (626914899966115758391437036376061743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP626914899966115758391437036376061743

private theorem hprime_1899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (479, 1), (659, 1), (1985963104202179943661849094709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP0.primeP659
  · exact FacP28.primeP1985963104202179943661849094709

private theorem hprime_1900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (181, 1), (22699, 1), (3187277, 1), (291013147, 1), (123185391971303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP1.primeP22699
  · exact FacP7.primeP3187277
  · exact FacP10.primeP291013147
  · exact FacP18.primeP123185391971303

private theorem hprime_1901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (37, 1), (2027, 1), (395581, 1), (490240581995719039023893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP0.primeP2027
  · exact FacP5.primeP395581
  · exact FacP25.primeP490240581995719039023893

private theorem hprime_1902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23857, 1), (18329937869597, 1), (15824235439429287337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP23857
  · exact FacP17.primeP18329937869597
  · exact FacP22.primeP15824235439429287337

private theorem hprime_1903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (12841, 1), (1271363363119, 1), (152933080720248607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP1.primeP12841
  · exact FacP15.primeP1271363363119
  · exact FacP20.primeP152933080720248607

private theorem hprime_1904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (613, 1), (33413, 1), (1549477, 1), (88591427, 1), (406167507218771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP613
  · exact FacP2.primeP33413
  · exact FacP6.primeP1549477
  · exact FacP9.primeP88591427
  · exact FacP18.primeP406167507218771

private theorem hprime_1905 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (1471, 1), (4484091190511806489118431652903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1471
  · exact FacP29.primeP4484091190511806489118431652903

private theorem hprime_1906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (319967, 1), (348307, 1), (5622038890062986313662657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP319967
  · exact FacP4.primeP348307
  · exact FacP26.primeP5622038890062986313662657

private theorem hprime_1907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31139, 1), (9743062187, 1), (1918191035248099397399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP31139
  · exact FacP13.primeP9743062187
  · exact FacP23.primeP1918191035248099397399

private theorem hprime_1908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (13328995045592608214765067373663291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP13328995045592608214765067373663291

private theorem hprime_1909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (119237, 1), (58018836568929129707428024894919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP119237
  · exact FacP29.primeP58018836568929129707428024894919

private theorem hprime_1910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (36343, 1), (25339444729, 1), (23455592625652567763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP2.primeP36343
  · exact FacP13.primeP25339444729
  · exact FacP22.primeP23455592625652567763

private theorem hprime_1911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (547, 1), (530983, 1), (920849, 1), (1817197, 1), (1011265023649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP547
  · exact FacP5.primeP530983
  · exact FacP5.primeP920849
  · exact FacP6.primeP1817197
  · exact FacP15.primeP1011265023649

private theorem hprime_1912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (2741, 1), (299446603, 1), (271843045330644458083277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP2741
  · exact FacP10.primeP299446603
  · exact FacP25.primeP271843045330644458083277

private theorem hprime_1913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (263, 1), (3467, 1), (3099684218303879191652274599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP263
  · exact FacP0.primeP3467
  · exact FacP27.primeP3099684218303879191652274599

private theorem hprime_1914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (1049, 1), (2679853937377099742908379593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP1049
  · exact FacP27.primeP2679853937377099742908379593

private theorem hprime_1915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (688637, 1), (166029529, 1), (108217362547548362881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP5.primeP688637
  · exact FacP10.primeP166029529
  · exact FacP23.primeP108217362547548362881

private theorem hprime_1916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (615103, 1), (606035459, 1), (77427247698195553259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP5.primeP615103
  · exact FacP11.primeP606035459
  · exact FacP22.primeP77427247698195553259

private theorem hprime_1917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6572883024720719803644989041372833991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6572883024720719803644989041372833991

private theorem hprime_1918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (30328553, 1), (2091638954920341238308205061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP9.primeP30328553
  · exact FacP27.primeP2091638954920341238308205061

private theorem hprime_1919 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (7129219, 1), (17559165083294689200280425677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7129219
  · exact FacP27.primeP17559165083294689200280425677

private theorem hprime_1920 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (4884227, 1), (46594982991218258185393729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP7.primeP4884227
  · exact FacP26.primeP46594982991218258185393729

private theorem hprime_1921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3259, 1), (1429741, 1), (134309917800503060330497301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3259
  · exact FacP6.primeP1429741
  · exact FacP26.primeP134309917800503060330497301

private theorem hprime_1922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (263, 1), (487469, 1), (194113222356184772164091509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP263
  · exact FacP5.primeP487469
  · exact FacP26.primeP194113222356184772164091509

private theorem hprime_1923 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (19, 1), (7907, 1), (602157583, 1), (539344027450946335411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP7907
  · exact FacP11.primeP602157583
  · exact FacP23.primeP539344027450946335411

private theorem hprime_1924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (229, 1), (773, 1), (14530141, 1), (4118033383, 1), (59077980188107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP0.primeP773
  · exact FacP8.primeP14530141
  · exact FacP12.primeP4118033383
  · exact FacP17.primeP59077980188107

private theorem hprime_1925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (197, 1), (2744629, 1), (3882973464095999813127461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP197
  · exact FacP6.primeP2744629
  · exact FacP25.primeP3882973464095999813127461

private theorem hprime_1926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (223, 1), (566233, 1), (3004134097, 1), (64026622993422919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP223
  · exact FacP5.primeP566233
  · exact FacP12.primeP3004134097
  · exact FacP20.primeP64026622993422919

private theorem hprime_1927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1181, 1), (3898091, 1), (1501480091106750023981739283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1181
  · exact FacP7.primeP3898091
  · exact FacP27.primeP1501480091106750023981739283

private theorem hprime_1928 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (29666585579029764355630990253789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP29.primeP29666585579029764355630990253789

private theorem hprime_1929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1553, 1), (54122506288141831324008026560609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1553
  · exact FacP29.primeP54122506288141831324008026560609

private theorem hprime_1930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (2383, 1), (13967, 1), (3175973, 1), (377961406383728639011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP0.primeP2383
  · exact FacP1.primeP13967
  · exact FacP7.primeP3175973
  · exact FacP23.primeP377961406383728639011

private theorem hprime_1931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (48895639229, 1), (73960792327007334535411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP14.primeP48895639229
  · exact FacP24.primeP73960792327007334535411

private theorem hprime_1932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (701, 1), (528370833949529, 1), (1689057470515348937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP701
  · exact FacP18.primeP528370833949529
  · exact FacP21.primeP1689057470515348937

private theorem hprime_1933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (11126616696518153, 1), (21418476922211129443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP19.primeP11126616696518153
  · exact FacP22.primeP21418476922211129443

private theorem hprime_1934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1061, 1), (107171, 1), (2513106412532223088964897989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1061
  · exact FacP3.primeP107171
  · exact FacP27.primeP2513106412532223088964897989

private theorem hprime_1935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (521, 1), (77922744913353621170737567333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP521
  · exact FacP28.primeP77922744913353621170737567333

private theorem hprime_1936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (827, 1), (3301, 1), (234683, 1), (4103689, 1), (169398253, 1), (1404385097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP827
  · exact FacP0.primeP3301
  · exact FacP4.primeP234683
  · exact FacP7.primeP4103689
  · exact FacP10.primeP169398253
  · exact FacP11.primeP1404385097

private theorem hprime_1937 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (47, 1), (197, 1), (1069, 1), (25160683, 1), (2636252410604657700379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP197
  · exact FacP0.primeP1069
  · exact FacP8.primeP25160683
  · exact FacP23.primeP2636252410604657700379

private theorem hprime_1938 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (107, 1), (10937, 1), (634772521270589427060138553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP107
  · exact FacP1.primeP10937
  · exact FacP27.primeP634772521270589427060138553

private theorem hprime_1939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (37, 1), (47, 1), (6889277167, 1), (2269439606249315530561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP12.primeP6889277167
  · exact FacP23.primeP2269439606249315530561

private theorem hprime_1940 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (97, 1), (1289322192456482411753539134071569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP30.primeP1289322192456482411753539134071569

private theorem hprime_1941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (733, 1), (1049, 1), (10711, 1), (19181, 1), (160139275941554152577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP733
  · exact FacP0.primeP1049
  · exact FacP1.primeP10711
  · exact FacP1.primeP19181
  · exact FacP23.primeP160139275941554152577

private theorem hprime_1942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (1453, 1), (55943403872826067533729557021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP1453
  · exact FacP28.primeP55943403872826067533729557021

private theorem hprime_1943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (625131113910250034196935860834042693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP625131113910250034196935860834042693

private theorem hprime_1944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (21122399, 1), (5201964563903796593068789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP8.primeP21122399
  · exact FacP26.primeP5201964563903796593068789

private theorem hprime_1945 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (661, 1), (45835485660865285949861666887963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP29.primeP45835485660865285949861666887963

private theorem hprime_1946 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (1559, 1), (4889490087092325269112437687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1559
  · exact FacP27.primeP4889490087092325269112437687

private theorem hprime_1947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (419, 1), (5431, 1), (6595607, 1), (200024663, 1), (2300797478563999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP419
  · exact FacP0.primeP5431
  · exact FacP7.primeP6595607
  · exact FacP10.primeP200024663
  · exact FacP19.primeP2300797478563999

private theorem hprime_1948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (75167, 1), (1414211, 1), (7366123, 1), (743034389439284573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP75167
  · exact FacP6.primeP1414211
  · exact FacP7.primeP7366123
  · exact FacP21.primeP743034389439284573

private theorem hprime_1949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (13879, 1), (641696851, 1), (1047391763021989182703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP1.primeP13879
  · exact FacP11.primeP641696851
  · exact FacP23.primeP1047391763021989182703

private theorem hprime_1950 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (3217, 1), (96167, 1), (151157, 1), (2806733786053542561703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3217
  · exact FacP3.primeP96167
  · exact FacP3.primeP151157
  · exact FacP23.primeP2806733786053542561703

private theorem hprime_1951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (983, 1), (7025629662845649193018818233503003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP983
  · exact FacP30.primeP7025629662845649193018818233503003

private theorem hprime_1952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47513, 1), (498739, 1), (1095623887, 1), (265976734256905109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP47513
  · exact FacP5.primeP498739
  · exact FacP11.primeP1095623887
  · exact FacP21.primeP265976734256905109

private theorem hprime_1953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (6728496734629, 1), (1287766953417275847821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP16.primeP6728496734629
  · exact FacP23.primeP1287766953417275847821

private theorem hprime_1954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (487, 1), (613, 1), (315349, 1), (277068167, 1), (344450150066767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP487
  · exact FacP0.primeP613
  · exact FacP4.primeP315349
  · exact FacP10.primeP277068167
  · exact FacP18.primeP344450150066767

private theorem hprime_1955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (2309, 1), (21563, 1), (251608361, 1), (5375487852930313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP2309
  · exact FacP1.primeP21563
  · exact FacP10.primeP251608361
  · exact FacP19.primeP5375487852930313

private theorem hprime_1956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (12889, 1), (126832507, 1), (421532039, 1), (13530135573973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP1.primeP12889
  · exact FacP10.primeP126832507
  · exact FacP11.primeP421532039
  · exact FacP17.primeP13530135573973

private theorem hprime_1957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (937, 1), (33768883, 1), (1228478789899, 1), (12056461594813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP937
  · exact FacP9.primeP33768883
  · exact FacP15.primeP1228478789899
  · exact FacP16.primeP12056461594813

private theorem hprime_1958 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (571, 1), (877, 1), (4706805059660921809536344759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP877
  · exact FacP27.primeP4706805059660921809536344759

private theorem hprime_1959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (877, 1), (287715980744836027681856309373197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP877
  · exact FacP29.primeP287715980744836027681856309373197

private theorem hprime_1960 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (3673, 1), (787981, 1), (679901683602928757714351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP3673
  · exact FacP5.primeP787981
  · exact FacP25.primeP679901683602928757714351

private theorem hprime_1961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (101, 1), (15725639, 1), (2458983767771, 1), (3016118060981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP101
  · exact FacP8.primeP15725639
  · exact FacP16.primeP2458983767771
  · exact FacP16.primeP3016118060981

private theorem hprime_1962 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (641, 1), (8468453488596037538175722762869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP641
  · exact FacP29.primeP8468453488596037538175722762869

private theorem hprime_1963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (742646159, 1), (8110939382049657966597553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP11.primeP742646159
  · exact FacP26.primeP8110939382049657966597553

private theorem hprime_1964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (311, 1), (190031, 1), (24203456389867, 1), (33546394330993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP311
  · exact FacP4.primeP190031
  · exact FacP17.primeP24203456389867
  · exact FacP17.primeP33546394330993

private theorem hprime_1965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (5195657378553241, 1), (22961406851064427093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP5195657378553241
  · exact FacP22.primeP22961406851064427093

private theorem hprime_1966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1483, 1), (2144011979, 1), (59830083851, 1), (36263708636167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1483
  · exact FacP12.primeP2144011979
  · exact FacP14.primeP59830083851
  · exact FacP17.primeP36263708636167

private theorem hprime_1967 : ∀ q e, (q, e) ∈ [(5, 5), (7, 1), (23, 1), (8861, 1), (12589, 1), (8948662060217705092739077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8861
  · exact FacP1.primeP12589
  · exact FacP26.primeP8948662060217705092739077

private theorem hprime_1968 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (23, 1), (7669, 1), (110573, 1), (6089652859, 1), (788716816334407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7669
  · exact FacP3.primeP110573
  · exact FacP12.primeP6089652859
  · exact FacP18.primeP788716816334407

private theorem hprime_1969 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (16758491027, 1), (18652277587, 1), (399110052424339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP16758491027
  · exact FacP13.primeP18652277587
  · exact FacP18.primeP399110052424339

private theorem hprime_1970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (19, 1), (31, 1), (89, 1), (558715723, 1), (13042480843435331191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP89
  · exact FacP11.primeP558715723
  · exact FacP22.primeP13042480843435331191

private theorem hprime_1971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (227, 1), (77868097, 1), (59538174737, 1), (6996463734107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP227
  · exact FacP9.primeP77868097
  · exact FacP14.primeP59538174737
  · exact FacP16.primeP6996463734107

private theorem hprime_1972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (413111, 1), (34311825551, 1), (2314996605535409507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP5.primeP413111
  · exact FacP13.primeP34311825551
  · exact FacP21.primeP2314996605535409507

private theorem hprime_1973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (236107, 1), (258438630573370457956711493393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP4.primeP236107
  · exact FacP28.primeP258438630573370457956711493393

private theorem hprime_1974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (206251, 1), (2613244122342372836261756027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP4.primeP206251
  · exact FacP27.primeP2613244122342372836261756027

private theorem hprime_1975 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (69095651, 1), (2014046634557, 1), (146880563469281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP69095651
  · exact FacP16.primeP2014046634557
  · exact FacP18.primeP146880563469281

private theorem hprime_1976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6893645800443903205760877316901861027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6893645800443903205760877316901861027

private theorem hprime_1977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (62225299, 1), (33710463600254805128954177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP9.primeP62225299
  · exact FacP26.primeP33710463600254805128954177

private theorem hprime_1978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (112998125782368341924750676602658619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP30.primeP112998125782368341924750676602658619

private theorem hprime_1979 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (653, 1), (17113391, 1), (87553993, 1), (2403047437474081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP653
  · exact FacP8.primeP17113391
  · exact FacP9.primeP87553993
  · exact FacP19.primeP2403047437474081

private theorem hprime_1980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4027, 1), (66551475589, 1), (12225834342427997642503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4027
  · exact FacP14.primeP66551475589
  · exact FacP24.primeP12225834342427997642503

private theorem hprime_1981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (622993925232770614597601926073795833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP622993925232770614597601926073795833

private theorem hprime_1982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (1005852013, 1), (2188250948932738520187263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP11.primeP1005852013
  · exact FacP25.primeP2188250948932738520187263

private theorem hprime_1983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1910776730555201, 1), (85237197454720468699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1910776730555201
  · exact FacP22.primeP85237197454720468699

private theorem hprime_1984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6528811, 1), (17742653, 1), (5376899414576105491643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP6528811
  · exact FacP8.primeP17742653
  · exact FacP24.primeP5376899414576105491643

private theorem hprime_1985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6890225555748050631081919278909283721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6890225555748050631081919278909283721

private theorem hprime_1986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (443, 1), (481038817373, 1), (2729300856580649964923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP443
  · exact FacP15.primeP481038817373
  · exact FacP23.primeP2729300856580649964923

private theorem hprime_1987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (557, 1), (6113, 1), (70459, 1), (641579, 1), (2352887, 1), (827293981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP557
  · exact FacP0.primeP6113
  · exact FacP3.primeP70459
  · exact FacP5.primeP641579
  · exact FacP6.primeP2352887
  · exact FacP11.primeP827293981

private theorem hprime_1988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (1597, 1), (2633, 1), (951781, 1), (6763920484337106340583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1597
  · exact FacP0.primeP2633
  · exact FacP5.primeP951781
  · exact FacP24.primeP6763920484337106340583

private theorem hprime_1989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1453, 1), (33156940087, 1), (428005710156629933599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1453
  · exact FacP13.primeP33156940087
  · exact FacP23.primeP428005710156629933599

private theorem hprime_1990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (235007, 1), (204030853081781976502407703447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP235007
  · exact FacP28.primeP204030853081781976502407703447

private theorem hprime_1991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (6648234041, 1), (905764645581346610764637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP12.primeP6648234041
  · exact FacP25.primeP905764645581346610764637

private theorem hprime_1992 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (6841, 1), (73617623, 1), (20182796017, 1), (12248055480047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6841
  · exact FacP9.primeP73617623
  · exact FacP13.primeP20182796017
  · exact FacP16.primeP12248055480047

private theorem hprime_1993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (677, 1), (758137, 1), (41807396061369612069179053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP677
  · exact FacP5.primeP758137
  · exact FacP26.primeP41807396061369612069179053

private theorem hprime_1994 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (29, 1), (103, 1), (173, 1), (3764009, 1), (25343251, 1), (2657289414477163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP103
  · exact FacP0.primeP173
  · exact FacP7.primeP3764009
  · exact FacP8.primeP25343251
  · exact FacP19.primeP2657289414477163

private theorem hprime_1995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (127, 1), (353, 1), (647, 1), (4457, 1), (206502783918663461268289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP353
  · exact FacP0.primeP647
  · exact FacP0.primeP4457
  · exact FacP25.primeP206502783918663461268289

private theorem hprime_1996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (94903, 1), (385619790384366399468335194199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP94903
  · exact FacP28.primeP385619790384366399468335194199

private theorem hprime_1997 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (806789, 1), (1161712126220294890144161281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP5.primeP806789
  · exact FacP27.primeP1161712126220294890144161281

private theorem hprime_1998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (4201, 1), (6438104246747433315840560790569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4201
  · exact FacP29.primeP6438104246747433315840560790569

private theorem hprime_1999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (17, 1), (8769137197, 1), (102621631643, 1), (104810909417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP13.primeP8769137197
  · exact FacP14.primeP102621631643
  · exact FacP14.primeP104810909417

def facTablePart_04 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 28875096281, Q := 27486977280, lo := 2009195, hi := 4018386, k := 1797401987465, N0 := 13041695509748603420037840574678447735, pe := [(5, 1), (7, 1), (41, 1), (157217, 1), (57807295355030177314068781493, 1)], hprime := hprime_1600, heq := rfl },
  { C := 125067215, D := 65691648, P := 50696558261, Q := 48259411200, lo := 2009861, hi := 4019719, k := 3154686802085, N0 := 40201673050763296900943660504272045915, pe := [(5, 1), (7, 1), (13, 1), (167, 1), (1699, 1), (85621, 1), (3636994001414827575454741, 1)], hprime := hprime_1601, heq := rfl },
  { C := 125067215, D := 65691648, P := 181483309913, Q := 172758821760, lo := 2012896, hi := 4025790, k := 11276104518665, N0 := 515181852789479567618889842691375084535, pe := [(5, 1), (7, 1), (23, 1), (47599, 1), (1751452763, 1), (7676591285975117600351, 1)], hprime := hprime_1602, heq := rfl },
  { C := 125067215, D := 65691648, P := 181479900271, Q := 172755576000, lo := 2013612, hi := 4027220, k := 11271886780735, N0 := 515162494784237640090158509542254659265, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (7351, 1), (22604143, 1), (81943786945663720428763, 1)], hprime := hprime_1603, heq := rfl },
  { C := 125067215, D := 65691648, P := 181462852061, Q := 172739347200, lo := 2017196, hi := 4034390, k := 11250798091085, N0 := 515065710213471629429924923227140596915, pe := [(5, 1), (7, 1), (23, 1), (12043, 1), (525982333, 1), (101009196052196465016937, 1)], hprime := hprime_1604, heq := rfl },
  { C := 125067215, D := 65691648, P := 86162166373, Q := 82020072960, lo := 2019122, hi := 4038241, k := 5337007514965, N0 := 116123573762209079006583982502899096235, pe := [(5, 1), (7, 1), (14869, 1), (122654647, 1), (58886673821, 1), (30893673766607, 1)], hprime := hprime_1605, heq := rfl },
  { C := 125067215, D := 65691648, P := 181449213493, Q := 172726364160, lo := 2020074, hi := 4040145, k := 11233927139365, N0 := 514988289103391173281845749491635023835, pe := [(5, 1), (7, 1), (23, 1), (2371, 1), (4957, 1), (54431587408557146030348872601, 1)], hprime := hprime_1606, heq := rfl },
  { C := 125067215, D := 65691648, P := 10407200519, Q := 9906892800, lo := 2020100, hi := 4040197, k := 644324784215, N0 := 1694162317955089142538057268355663785, pe := [(5, 1), (7, 1), (17, 1), (23827, 1), (66264058669, 1), (1803394141086822181, 1)], hprime := hprime_1607, heq := rfl },
  { C := 125067215, D := 65691648, P := 6628409279, Q := 6309757440, lo := 20208080, hi := 40416157, k := 41023034255, N0 := 687235543393898888347636195422252145, pe := [(5, 1), (7, 1), (23, 1), (149, 1), (5729588923205626648444171873961, 1)], hprime := hprime_1608, heq := rfl },
  { C := 125067215, D := 65691648, P := 14963018183, Q := 14243697600, lo := 2021429, hi := 4042855, k := 925773119255, N0 := 3502076110610390952581149577433792745, pe := [(5, 1), (23, 1), (37, 1), (283, 1), (43104931, 1), (67470297667176256820263, 1)], hprime := hprime_1609, heq := rfl },
  { C := 125067215, D := 65691648, P := 181438984567, Q := 172716626880, lo := 2022238, hi := 4044473, k := 11221273925575, N0 := 514930227089641370059182524791347488825, pe := [(5, 2), (7, 1), (23, 1), (7723, 1), (848959, 1), (255649561, 1), (76324628421930949, 1)], hprime := hprime_1610, heq := rfl },
  { C := 125067215, D := 65691648, P := 86158721471, Q := 82016793600, lo := 2022386, hi := 4044769, k := 5328181032335, N0 := 116114288240506087145631547814209751665, pe := [(5, 1), (7, 2), (41, 1), (313, 1), (49347091667, 1), (748393184296745254847, 1)], hprime := hprime_1611, heq := rfl },
  { C := 125067215, D := 65691648, P := 181421936357, Q := 172700398080, lo := 2025855, hi := 4051707, k := 11200185235925, N0 := 514833464340649867332641256198185682475, pe := [(5, 2), (7, 1), (23, 1), (127908935239913010517426399055449859, 1)], hprime := hprime_1612, heq := rfl },
  { C := 125067215, D := 65691648, P := 181411707431, Q := 172690660800, lo := 2028032, hi := 4056061, k := 11187532022135, N0 := 514775411055609867283454958586679049865, pe := [(5, 1), (7, 1), (23, 1), (1032311296619611, 1), (619457098272133363663, 1)], hprime := hprime_1613, heq := rfl },
  { C := 125067215, D := 65691648, P := 24678274781, Q := 23491910400, lo := 2030791, hi := 4061579, k := 1519824273485, N0 := 9526135687205963440138392828990062515, pe := [(5, 1), (7, 1), (71, 1), (179, 1), (27361, 1), (782718093202402333694441021, 1)], hprime := hprime_1614, heq := rfl },
  { C := 125067215, D := 65691648, P := 181387839937, Q := 172667940480, lo := 2033131, hi := 4066258, k := 11158007856625, N0 := 514639966119884996796674116164302389775, pe := [(5, 2), (7, 1), (23, 1), (167, 1), (2161, 1), (273840470445323, 1), (1293804790478131, 1)], hprime := hprime_1615, heq := rfl },
  { C := 125067215, D := 65691648, P := 125290272997, Q := 119267164800, lo := 2033530, hi := 4067056, k := 7705674687445, N0 := 245539791525946901350593614149368896555, pe := [(5, 1), (7, 1), (19, 2), (31, 1), (333929, 1), (554233, 1), (3387181158663985038479, 1)], hprime := hprime_1616, heq := rfl },
  { C := 125067215, D := 65691648, P := 173228566631, Q := 164900836800, lo := 20343671, hi := 40687339, k := 1064960990135, N0 := 469381537506461121187206586406796321865, pe := [(5, 1), (7, 1), (23, 1), (647, 1), (986285261908943, 1), (913741392015923533, 1)], hprime := hprime_1617, heq := rfl },
  { C := 125067215, D := 65691648, P := 181377611011, Q := 172658203200, lo := 2035324, hi := 4070645, k := 11145354642835, N0 := 514581923745732250714333977413771885165, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (131, 1), (10627, 1), (2246051, 1), (2107586082360393652427, 1)], hprime := hprime_1618, heq := rfl },
  { C := 125067215, D := 65691648, P := 31662557951, Q := 30140436480, lo := 2036055, hi := 4072107, k := 1944913361615, N0 := 15681195410710424358848432903171425585, pe := [(5, 1), (7, 1), (23, 1), (17755763, 1), (1097094270283636459335612719, 1)], hprime := hprime_1619, heq := rfl },
  { C := 125067215, D := 65691648, P := 125276578013, Q := 119254128000, lo := 2039725, hi := 4079447, k := 7681429744205, N0 := 245486116126789013666037710694035215795, pe := [(5, 1), (7, 1), (7013889032193971819029648876972434737, 1)], hprime := hprime_1620, heq := rfl },
  { C := 125067215, D := 65691648, P := 181346924233, Q := 172628991360, lo := 2041934, hi := 4083866, k := 11107395001465, N0 := 514407816262871069607636647111937401735, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (41617, 1), (30933573755687, 1), (2869225672260881, 1)], hprime := hprime_1621, heq := rfl },
  { C := 125067215, D := 65691648, P := 181336695307, Q := 172619254080, lo := 2044148, hi := 4088293, k := 11094741787675, N0 := 514349786981783028285511898994578250725, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (9473, 1), (217579, 1), (550615567519, 1), (8661564176861, 1)], hprime := hprime_1622, heq := rfl },
  { C := 125067215, D := 65691648, P := 181329876023, Q := 172612762560, lo := 2045626, hi := 4091250, k := 11086306311815, N0 := 514311102612872209731903093393168171385, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (29, 1), (62483, 1), (2358797083, 1), (7867304601712333363, 1)], hprime := hprime_1623, heq := rfl },
  { C := 125067215, D := 65691648, P := 121356388843, Q := 115522344000, lo := 20474039, hi := 40948074, k := 741314741755, N0 := 230362757774393591976859445789880138245, pe := [(5, 1), (7, 1), (17, 1), (246868857871, 1), (1568299469278559482909001, 1)], hprime := hprime_1624, heq := rfl },
  { C := 125067215, D := 65691648, P := 181319647097, Q := 172603025280, lo := 2047848, hi := 4095693, k := 11073653098025, N0 := 514253078787227795393201424706297084375, pe := [(5, 5), (7, 1), (23, 1), (47, 1), (21747189799380586034865132272501, 1)], hprime := hprime_1625, heq := rfl },
  { C := 125067215, D := 65691648, P := 172376156131, Q := 164089396800, lo := 2048030225, hi := 4096060446, k := 10526507635, N0 := 464773483391854010728518137582805204365, pe := [(5, 1), (7, 1), (23, 1), (43798599469, 1), (13182119324855949952931597, 1)], hprime := hprime_1626, heq := rfl },
  { C := 125067215, D := 65691648, P := 33889195217, Q := 32260032000, lo := 2048695, hi := 4097387, k := 2068843961345, N0 := 17964274444097187535158669016560198655, pe := [(5, 1), (7, 1), (211, 1), (617, 1), (3942521020663065444357220002559, 1)], hprime := hprime_1627, heq := rfl },
  { C := 125067215, D := 65691648, P := 50682581197, Q := 48246105600, lo := 2049002, hi := 4098000, k := 3093571901245, N0 := 40179508485825416867500089276094146755, pe := [(5, 1), (7, 1), (37, 1), (97, 1), (268841, 1), (4622647, 1), (257381237285948472131, 1)], hprime := hprime_1628, heq := rfl },
  { C := 125067215, D := 65691648, P := 10404376849, Q := 9904204800, lo := 2050603, hi := 4101203, k := 634568115265, N0 := 1693243113751740093937468752872012735, pe := [(5, 1), (7, 1), (23, 1), (1019849, 1), (1991770681, 1), (1035495528984924883, 1)], hprime := hprime_1629, heq := rfl },
  { C := 125067215, D := 65691648, P := 181306008529, Q := 172590042240, lo := 2050819, hi := 4101634, k := 11056782146305, N0 := 514175718778115961459460740592257828095, pe := [(5, 1), (7, 1), (23, 1), (1680299408261, 1), (380127254599015168718839, 1)], hprime := hprime_1630, heq := rfl },
  { C := 125067215, D := 65691648, P := 695033467, Q := 661620960, lo := 2051205, hi := 4102407, k := 42377999755, N0 := 7556115783158723883832266926525045, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (29, 1), (1075702627, 1), (2408821986668638393, 1)], hprime := hprime_1631, heq := rfl },
  { C := 125067215, D := 65691648, P := 181275321751, Q := 172560830400, lo := 2057535, hi := 4115068, k := 11018822504935, N0 := 514001680033844480343894211114572951065, pe := [(5, 1), (7, 1), (23, 1), (443, 1), (1441334997220656675529336149950431, 1)], hprime := hprime_1632, heq := rfl },
  { C := 125067215, D := 65691648, P := 86120827549, Q := 81980720640, lo := 2059016, hi := 4118030, k := 5231089723405, N0 := 116012172005014078985674157328059946995, pe := [(5, 1), (7, 1), (13, 1), (254971806604426547221261884237494389, 1)], hprime := hprime_1633, heq := rfl },
  { C := 125067215, D := 65691648, P := 43343395549, Q := 41259738240, lo := 2059503, hi := 4119003, k := 2632111613005, N0 := 29385496396440541299185049453170793395, pe := [(5, 1), (7, 1), (839585611326872608548144270090594097, 1)], hprime := hprime_1634, heq := rfl },
  { C := 125067215, D := 65691648, P := 181258273541, Q := 172544601600, lo := 2061287, hi := 4122571, k := 10997733815285, N0 := 513905004571951009352122213409220168715, pe := [(5, 1), (7, 1), (23, 1), (2575753, 1), (69631424953, 1), (3559405519416810607, 1)], hprime := hprime_1635, heq := rfl },
  { C := 125067215, D := 65691648, P := 181254863899, Q := 172541355840, lo := 2062039, hi := 4124075, k := 10993516077355, N0 := 513885670570661040550452429754247225045, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (11251, 1), (12343, 1), (270401970651919424320519549, 1)], hprime := hprime_1636, heq := rfl },
  { C := 125067215, D := 65691648, P := 181234406047, Q := 172521881280, lo := 2066563, hi := 4133123, k := 10968209649775, N0 := 513769674200542305517226039027092852625, pe := [(5, 3), (7, 1), (23, 1), (71, 1), (1289, 1), (99242489, 1), (2810759343701049485971, 1)], hprime := hprime_1637, heq := rfl },
  { C := 125067215, D := 65691648, P := 173214928063, Q := 164887853760, lo := 20669513, hi := 41339022, k := 1048090038415, N0 := 469307629702076442363590565905603964785, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (16902943, 1), (866681126789, 1), (1075569167335963, 1)], hprime := hprime_1638, heq := rfl },
  { C := 125067215, D := 65691648, P := 181227586763, Q := 172515389760, lo := 2068076, hi := 4136149, k := 10959774173915, N0 := 513731011653405994897309551147635029285, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (294869, 1), (12959681085941357630646844219, 1)], hprime := hprime_1639, heq := rfl },
  { C := 125067215, D := 65691648, P := 86110492843, Q := 81970882560, lo := 2069244, hi := 4138485, k := 5204610275515, N0 := 115984329919092909313578311633020495685, pe := [(5, 1), (7, 2), (1607, 1), (4801, 1), (61360042347690158957327649959, 1)], hprime := hprime_1640, heq := rfl },
  { C := 125067215, D := 65691648, P := 181217357837, Q := 172505652480, lo := 2070350, hi := 4140696, k := 10947120960125, N0 := 513673020560423342459146359043692326275, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (2967921540144003134243226110320337, 1)], hprime := hprime_1641, heq := rfl },
  { C := 125067215, D := 65691648, P := 125208103093, Q := 119188944000, lo := 2071298, hi := 4142594, k := 7560205028005, N0 := 245217827142093440016839302920301851995, pe := [(5, 1), (7, 1), (23, 1), (811991, 1), (375149994039409257927535703449, 1)], hprime := hprime_1642, heq := rfl },
  { C := 125067215, D := 65691648, P := 181207128911, Q := 172495915200, lo := 2072628, hi := 4145254, k := 10934467746335, N0 := 513615032740706866211037014598042461665, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (31573, 1), (2865641, 1), (40762246514458651848277, 1)], hprime := hprime_1643, heq := rfl },
  { C := 125067215, D := 65691648, P := 86107047941, Q := 81967603200, lo := 2072676, hi := 4145349, k := 5195783792885, N0 := 115975049966308304341380284010111375115, pe := [(5, 1), (7, 1), (163, 1), (54631, 1), (372108653133323735596374195413, 1)], hprime := hprime_1644, heq := rfl },
  { C := 125067215, D := 65691648, P := 28867910293, Q := 27480136320, lo := 2073727, hi := 4147450, k := 1741035566725, N0 := 13035204884064232398065084915797559675, pe := [(5, 2), (7, 1), (13, 1), (113, 1), (50705844146899668960673285678489, 1)], hprime := hprime_1645, heq := rfl },
  { C := 125067215, D := 65691648, P := 12846856343, Q := 12229266336, lo := 2074363, hi := 4148723, k := 774561428711, N0 := 2581552152056875657079346698102410009, pe := [(7, 1), (17, 1), (23, 1), (231931740180599, 1), (4066735427267043743, 1)], hprime := hprime_1646, heq := rfl },
  { C := 125067215, D := 65691648, P := 181186671059, Q := 172476440640, lo := 2077202, hi := 4154400, k := 10909161318755, N0 := 513499066921072442284979868681621247645, pe := [(5, 1), (7, 1), (23, 1), (2202983, 1), (2279911, 1), (127003221931605784355753, 1)], hprime := hprime_1647, heq := rfl },
  { C := 125067215, D := 65691648, P := 65998943407, Q := 62826160320, lo := 2077596, hi := 4155189, k := 3973009913215, N0 := 68133568059359595070288185797134240385, pe := [(5, 1), (7, 1), (127, 1), (251, 1), (74827, 1), (1324520103943, 1), (616167458050763, 1)], hprime := hprime_1648, heq := rfl },
  { C := 125067215, D := 65691648, P := 125194408109, Q := 119175907200, lo := 2077735, hi := 4155467, k := 7535960084765, N0 := 245164186947373098241715843266142187235, pe := [(5, 1), (7, 1), (7459, 1), (193556639063477, 1), (4851771128600661247, 1)], hprime := hprime_1649, heq := rfl },
  { C := 125067215, D := 65691648, P := 181183261417, Q := 172473194880, lo := 2077966, hi := 4155929, k := 10904943580825, N0 := 513479740557403551260102396229331593575, pe := [(5, 2), (7, 1), (23, 1), (4624703, 1), (17328507936953, 1), (1591887642310057, 1)], hprime := hprime_1650, heq := rfl },
  { C := 125067215, D := 65691648, P := 181176442133, Q := 172466703360, lo := 2079496, hi := 4158990, k := 10896508104965, N0 := 513441088921154494607032067210849898235, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (58997, 1), (318503, 1), (827880070697355927365117, 1)], hprime := hprime_1651, heq := rfl },
  { C := 125067215, D := 65691648, P := 125184136871, Q := 119166129600, lo := 2082590, hi := 4165176, k := 7517776377335, N0 := 245123960651818198494217422066275846665, pe := [(5, 1), (7, 1), (31, 1), (61, 1), (2039, 1), (5519, 1), (180311, 1), (1825266782281709070559, 1)], hprime := hprime_1652, heq := rfl },
  { C := 125067215, D := 65691648, P := 173208108779, Q := 164881362240, lo := 20836399, hi := 41672795, k := 1039654562555, N0 := 469270677982061553745151787427203011845, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (229, 1), (2971, 1), (1965443, 1), (3716677, 1), (2860818290932081, 1)], hprime := hprime_1653, heq := rfl },
  { C := 125067215, D := 65691648, P := 181155984281, Q := 172447228800, lo := 2084102, hi := 4168201, k := 10871201677385, N0 := 513325142741117127821298007244185714615, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (7072321, 1), (1013082201093997879598411747, 1)], hprime := hprime_1654, heq := rfl },
  { C := 125067215, D := 65691648, P := 20109664789, Q := 19142928000, lo := 2085480, hi := 4170957, k := 1205986895365, N0 := 6325528678512822597815470271895984635, pe := [(5, 1), (7, 1), (29, 1), (107, 1), (2927, 1), (2158357, 1), (9219364941781199815733, 1)], hprime := hprime_1655, heq := rfl },
  { C := 125067215, D := 65691648, P := 125173865633, Q := 119156352000, lo := 2087468, hi := 4174933, k := 7499592669905, N0 := 245083737656679318675728292472769570095, pe := [(5, 1), (7, 1), (13159, 1), (6230317, 1), (85410923845645248209891039, 1)], hprime := hprime_1656, heq := rfl },
  { C := 125067215, D := 65691648, P := 18214076611, Q := 17338466880, lo := 2088464, hi := 4176925, k := 1090746828115, N0 := 5189212839659697565200900826708327085, pe := [(5, 1), (7, 1), (43, 1), (1627, 1), (3457, 1), (3727, 1), (673567, 1), (244195612791053767, 1)], hprime := hprime_1657, heq := rfl },
  { C := 125067215, D := 65691648, P := 181125297503, Q := 172418016960, lo := 2091050, hi := 4182097, k := 10833242036015, N0 := 513151248020557399068100774731385727185, pe := [(5, 1), (7, 1), (23, 1), (1801, 1), (2819, 1), (3061631, 1), (1841804521, 1), (22266109429393, 1)], hprime := hprime_1658, heq := rfl },
  { C := 125067215, D := 65691648, P := 20474563477, Q := 19490284800, lo := 2091060, hi := 4182117, k := 1224593594245, N0 := 6557170379044031832137961925390149755, pe := [(5, 1), (7, 2), (41, 1), (24671, 1), (4366123, 1), (6604075397, 1), (917638835039, 1)], hprime := hprime_1659, heq := rfl },
  { C := 125067215, D := 65691648, P := 6720954739, Q := 6397856640, lo := 2094356, hi := 4188709, k := 401350903555, N0 := 706560096973568092774627197994350845, pe := [(5, 1), (7, 1), (23, 1), (469811, 1), (711751, 1), (2624834705394475333189, 1)], hprime := hprime_1660, heq := rfl },
  { C := 125067215, D := 65691648, P := 10400423711, Q := 9900441600, lo := 2094918, hi := 4189833, k := 620908778735, N0 := 1691956646917310337040465025412885265, pe := [(5, 1), (7, 1), (151, 1), (239, 1), (10399, 1), (128811536337746790678202189, 1)], hprime := hprime_1661, heq := rfl },
  { C := 125067215, D := 65691648, P := 181084381799, Q := 172379067840, lo := 2100391, hi := 4200779, k := 10782629180855, N0 := 512919434218870894057924998597085481545, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (71, 1), (476867983, 1), (25052542633, 1), (15982587577483, 1)], hprime := hprime_1662, heq := rfl },
  { C := 125067215, D := 65691648, P := 181080972157, Q := 172375822080, lo := 2101173, hi := 4202343, k := 10778411442925, N0 := 512900118766089256999893685005771955475, pe := [(5, 2), (7, 1), (17, 2), (23, 1), (4799, 1), (29033, 1), (3164655266124430103087533, 1)], hprime := hprime_1663, heq := rfl },
  { C := 125067215, D := 65691648, P := 1400749789, Q := 1333411200, lo := 2101653, hi := 4203303, k := 83357247565, N0 := 30690806157926657765109836026304435, pe := [(5, 1), (23, 1), (4610999, 1), (25319663, 1), (1086037613, 1), (2104808749, 1)], hprime := hprime_1664, heq := rfl },
  { C := 125067215, D := 65691648, P := 181074152873, Q := 172369330560, lo := 2102740, hi := 4205476, k := 10769975967065, N0 := 512861488951614708280515673709242516135, pe := [(5, 1), (7, 1), (23, 1), (19644133321, 1), (23792529443, 1), (1363109423380769, 1)], hprime := hprime_1665, heq := rfl },
  { C := 125067215, D := 65691648, P := 50043130519, Q := 47637374400, lo := 21033225, hi := 42066446, k := 297565187815, N0 := 39172015560440793468645610826859516185, pe := [(5, 1), (7, 2), (1489, 1), (1089017, 1), (98600808694705178218254701, 1)], hprime := hprime_1666, heq := rfl },
  { C := 125067215, D := 65691648, P := 181063923947, Q := 172359593280, lo := 2105094, hi := 4210185, k := 10757322753275, N0 := 512803546957624698693160196479692389125, pe := [(5, 3), (7, 1), (23, 1), (238037, 1), (61434388907, 1), (1742445168557075887, 1)], hprime := hprime_1667, heq := rfl },
  { C := 125067215, D := 65691648, P := 28864317299, Q := 27476715840, lo := 2107585, hi := 4215167, k := 1712852356355, N0 := 13031960177048780750775104779868386045, pe := [(5, 1), (7, 1), (11321, 1), (1384171, 1), (333636487, 1), (71218631418355411, 1)], hprime := hprime_1668, heq := rfl },
  { C := 125067215, D := 65691648, P := 14595981017, Q := 13894298880, lo := 21110037, hi := 42220070, k := 86474450825, N0 := 3332372627367178109027446333826963575, pe := [(5, 2), (7, 1), (263, 1), (1808505789002771, 1), (40035002319298213, 1)], hprime := hprime_1669, heq := rfl },
  { C := 125067215, D := 65691648, P := 12843958229, Q := 12226507440, lo := 2111524, hi := 4223044, k := 760758360005, N0 := 2580387520186295898786798449567246395, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (3700143108383149, 1), (50959083628140683, 1)], hprime := hprime_1670, heq := rfl },
  { C := 125067215, D := 65691648, P := 12700018567, Q := 12089482272, lo := 21120086, hi := 42240169, k := 75205947607, N0 := 2522874751686671715496774418380115753, pe := [(7, 1), (17, 1), (23, 1), (907, 1), (401806040341, 1), (2529281368026883487, 1)], hprime := hprime_1671, heq := rfl },
  { C := 125067215, D := 65691648, P := 181033237169, Q := 172330381440, lo := 2112191, hi := 4224378, k := 10719363111905, N0 := 512629740615251727071416850740799038495, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (7649, 1), (2870815347505738719109993874479, 1)], hprime := hprime_1672, heq := rfl },
  { C := 125067215, D := 65691648, P := 125122509443, Q := 119107464000, lo := 2112218, hi := 4224433, k := 7408674132755, N0 := 244882672187225218518422018600639147245, pe := [(5, 1), (7, 1), (109, 1), (829, 1), (10522495917551, 1), (7358515633945990537, 1)], hprime := hprime_1673, heq := rfl },
  { C := 125067215, D := 65691648, P := 181029827527, Q := 172327135680, lo := 2112982, hi := 4225962, k := 10715145373975, N0 := 512610430617913716996808616579973576425, pe := [(5, 2), (7, 1), (23, 1), (1951, 1), (16451, 1), (3968002914918871021206092837, 1)], hprime := hprime_1674, heq := rfl },
  { C := 125067215, D := 65691648, P := 14955364139, Q := 14236411200, lo := 2114691, hi := 4229380, k := 884491712315, N0 := 3498494111369222331931475999832639685, pe := [(5, 1), (19, 1), (23, 1), (21724841, 1), (73700952275517130992314261, 1)], hprime := hprime_1675, heq := rfl },
  { C := 125067215, D := 65691648, P := 181019598601, Q := 172317398400, lo := 2115361, hi := 4230719, k := 10702492160185, N0 := 512552502808077137566353145869692415815, pe := [(5, 1), (7, 1), (23, 1), (636711183612518183312239932757381883, 1)], hprime := hprime_1676, heq := rfl },
  { C := 125067215, D := 65691648, P := 22572741511, Q := 21487596480, lo := 2117919, hi := 4235836, k := 1332964736215, N0 := 7969953359205131123840533147010482985, pe := [(5, 1), (7, 1), (191, 1), (16039064773189, 1), (74331915925329901529, 1)], hprime := hprime_1677, heq := rfl },
  { C := 125067215, D := 65691648, P := 7829278879, Q := 7452900000, lo := 2119895, hi := 4239786, k := 461903548015, N0 := 958805880230353185552352793520451985, pe := [(5, 1), (7, 1), (13, 1), (2107265670835941067148028117627367, 1)], hprime := hprime_1678, heq := rfl },
  { C := 125067215, D := 65691648, P := 65974681001, Q := 62803063680, lo := 2120133, hi := 4240262, k := 3891867807065, N0 := 68083482344358485071609240430707348135, pe := [(5, 1), (7, 1), (47, 1), (367, 1), (112774210255432588343190479664589, 1)], hprime := hprime_1679, heq := rfl },
  { C := 125067215, D := 65691648, P := 125101966967, Q := 119087908800, lo := 2122289, hi := 4244575, k := 7372306717895, N0 := 244802269102355717958564550296307426105, pe := [(5, 1), (7, 1), (59, 1), (149, 1), (4583, 1), (30449, 1), (43342291, 1), (131545004311695089, 1)], hprime := hprime_1680, heq := rfl },
  { C := 125067215, D := 65691648, P := 180988911823, Q := 172288186560, lo := 2122530, hi := 4245058, k := 10664532518815, N0 := 512378739018164456415309819688605964385, pe := [(5, 1), (7, 1), (23, 1), (362018047, 1), (1758186734742743643211330931, 1)], hprime := hprime_1681, heq := rfl },
  { C := 125067215, D := 65691648, P := 14189665933, Q := 13507522560, lo := 2126093, hi := 4252182, k := 834706471165, N0 := 3149426695639278976000671813375756035, pe := [(5, 1), (7, 1), (19, 1), (103, 1), (45980388285849755106221940482893, 1)], hprime := hprime_1682, heq := rfl },
  { C := 125067215, D := 65691648, P := 6556739803, Q := 6241536000, lo := 2129174, hi := 4258344, k := 385141797355, N0 := 672454743021416702889158773519322645, pe := [(5, 1), (7, 1), (43, 1), (503, 1), (2341, 1), (154301453, 1), (178586357, 1), (13770156263, 1)], hprime := hprime_1683, heq := rfl },
  { C := 125067215, D := 65691648, P := 10398531889, Q := 9898640640, lo := 2132844, hi := 4265685, k := 609756830305, N0 := 1691341159618880717304013820149704095, pe := [(5, 1), (7, 2), (23, 1), (151, 1), (1987743537162931203751404502547, 1)], hprime := hprime_1684, heq := rfl },
  { C := 125067215, D := 65691648, P := 86048484607, Q := 81911854080, lo := 2132862, hi := 4265720, k := 5045733588175, N0 := 115817347571937566079308766491614610225, pe := [(5, 2), (7, 1), (23, 1), (673, 1), (1597, 1), (723053, 1), (37026922504879593180833, 1)], hprime := hprime_1685, heq := rfl },
  { C := 125067215, D := 65691648, P := 10397035307, Q := 9897216000, lo := 2134484, hi := 4268965, k := 609200775995, N0 := 1690854350177325248619437725078904005, pe := [(5, 1), (7, 1), (59, 1), (3951109, 1), (32146823, 1), (6446575500461499911, 1)], hprime := hprime_1686, heq := rfl },
  { C := 125067215, D := 65691648, P := 125074576999, Q := 119061835200, lo := 2135873, hi := 4271742, k := 7323816831415, N0 := 244695085525118285659256851441216640585, pe := [(5, 1), (7, 1), (41, 1), (207485665663448869, 1), (821836163077605839, 1)], hprime := hprime_1687, heq := rfl },
  { C := 125067215, D := 65691648, P := 180930947909, Q := 172233008640, lo := 2136213, hi := 4272423, k := 10592830974005, N0 := 512050598902976607352439129400189032395, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (18141375809, 1), (27518727521, 1), (9726288206021, 1)], hprime := hprime_1688, heq := rfl },
  { C := 125067215, D := 65691648, P := 125071153253, Q := 119058576000, lo := 2137583, hi := 4275164, k := 7317755595605, N0 := 244681689228171616586348034887510324395, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (7129, 1), (2122441, 1), (756184853828121834909043, 1)], hprime := hprime_1689, heq := rfl },
  { C := 125067215, D := 65691648, P := 180920718983, Q := 172223271360, lo := 2138647, hi := 4277291, k := 10580177760215, N0 := 511992702734713064425837519386738642985, pe := [(5, 1), (7, 1), (23, 1), (659, 1), (13171, 1), (26689591139, 1), (2745502260482438287, 1)], hprime := hprime_1690, heq := rfl },
  { C := 125067215, D := 65691648, P := 64924465427, Q := 61803309120, lo := 21392211, hi := 42784420, k := 379573783715, N0 := 65933137607596941163553469671392129885, pe := [(5, 1), (7, 1), (419, 1), (4983833581, 1), (902107189394567780359849, 1)], hprime := hprime_1691, heq := rfl },
  { C := 125067215, D := 65691648, P := 180917309341, Q := 172220025600, lo := 2139460, hi := 4278916, k := 10575960022285, N0 := 511973404739351033714760059972986921715, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (110195177, 1), (108896285157200323887931523, 1)], hprime := hprime_1692, heq := rfl },
  { C := 125067215, D := 65691648, P := 10570836931, Q := 10062662400, lo := 2141109, hi := 4282215, k := 617467953235, N0 := 1747857037989559231465803155648462765, pe := [(5, 1), (7, 1), (79, 1), (181, 1), (337, 1), (617, 1), (139367, 1), (231053, 1), (521609591656799, 1)], hprime := hprime_1693, heq := rfl },
  { C := 125067215, D := 65691648, P := 180896851489, Q := 172200551040, lo := 2144349, hi := 4288695, k := 10550653594705, N0 := 511857624404799927225087614693159883695, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (18523, 1), (22974947, 1), (36442116713846859457019, 1)], hprime := hprime_1694, heq := rfl },
  { C := 125067215, D := 65691648, P := 180886622563, Q := 172190813760, lo := 2146802, hi := 4293601, k := 10538000380915, N0 := 511799739147423638265332163540685622285, pe := [(5, 1), (7, 1), (23, 2), (6679, 1), (29900779, 1), (57673669639, 1), (2399964467581, 1)], hprime := hprime_1695, heq := rfl },
  { C := 125067215, D := 65691648, P := 28049758409, Q := 26701315200, lo := 2148425, hi := 4296846, k := 1632874438265, N0 := 12306807581460472725374469879648313735, pe := [(5, 1), (7, 1), (17, 1), (20683710220941970967015915764114813, 1)], hprime := hprime_1696, heq := rfl },
  { C := 125067215, D := 65691648, P := 142135307, Q := 135302400, lo := 2149761, hi := 4299518, k := 8269050395, N0 := 316002925984502645447806538501605, pe := [(5, 1), (192133, 1), (6483534359, 1), (50734959605367643, 1)], hprime := hprime_1697, heq := rfl },
  { C := 125067215, D := 65691648, P := 121335846367, Q := 115502788800, lo := 21526626, hi := 43053249, k := 704947326895, N0 := 230284774994605372690482488816262017105, pe := [(5, 1), (7, 1), (144103, 1), (45658764910139745814845232490701, 1)], hprime := hprime_1698, heq := rfl },
  { C := 125067215, D := 65691648, P := 125040339539, Q := 119029243200, lo := 2153107, hi := 4306211, k := 7263204473315, N0 := 244561139057731694575215143935953798685, pe := [(5, 1), (7, 1), (1709, 1), (6320199762083, 1), (646913979580579888553, 1)], hprime := hprime_1699, heq := rfl },
  { C := 125067215, D := 65691648, P := 180859345427, Q := 172164847680, lo := 2153373, hi := 4306744, k := 10504258477475, N0 := 511645394463721506857358660130185912925, pe := [(5, 2), (7, 1), (23, 1), (384303013, 1), (239380535179, 1), (1381785278782211, 1)], hprime := hprime_1700, heq := rfl },
  { C := 125067215, D := 65691648, P := 125033492047, Q := 119022724800, lo := 2156589, hi := 4313174, k := 7251082001695, N0 := 244534354164809069597085857910047982305, pe := [(5, 1), (7, 1), (37, 1), (2562167, 1), (73699183978125812730219741737, 1)], hprime := hprime_1701, heq := rfl },
  { C := 125067215, D := 65691648, P := 125030068301, Q := 119019465600, lo := 2158334, hi := 4316665, k := 7245020765885, N0 := 244520962268417093762856096831488418115, pe := [(5, 1), (7, 1), (19, 1), (547, 1), (7489, 1), (57047917, 1), (1573415783461014073421, 1)], hprime := hprime_1702, heq := rfl },
  { C := 125067215, D := 65691648, P := 86024370293, Q := 81888898560, lo := 2158697, hi := 4317392, k := 4983948209765, N0 := 115752442477845522783715762375896961435, pe := [(5, 1), (7, 1), (41051911, 1), (80561722016404005986967338831, 1)], hprime := hprime_1703, heq := rfl },
  { C := 125067215, D := 65691648, P := 173177422001, Q := 164852150400, lo := 21622171, hi := 43244340, k := 1001694921185, N0 := 469104413244958524007473446395009334815, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (8063927, 1), (1078579714670540122252080887, 1)], hprime := hprime_1704, heq := rfl },
  { C := 125067215, D := 65691648, P := 20470864703, Q := 19486763520, lo := 2164950, hi := 4329897, k := 1182584149775, N0 := 6554801352141113013564999714052368625, pe := [(5, 3), (7, 1), (181, 1), (5134128855851, 1), (8061319651978055797, 1)], hprime := hprime_1705, heq := rfl },
  { C := 125067215, D := 65691648, P := 86017480489, Q := 81882339840, lo := 2166197, hi := 4332391, k := 4966295244505, N0 := 115733901506598828261084691153731481895, pe := [(5, 1), (7, 1), (41, 1), (80650802443622876836992816135004517, 1)], hprime := hprime_1706, heq := rfl },
  { C := 125067215, D := 65691648, P := 86014035587, Q := 81879060480, lo := 2169967, hi := 4339931, k := 4957468761875, N0 := 115724631577867319688644596249226764525, pe := [(5, 2), (7, 2), (47, 1), (151, 1), (784349, 1), (331303912879, 1), (51224650100287, 1)], hprime := hprime_1707, heq := rfl },
  { C := 125067215, D := 65691648, P := 65946952537, Q := 62776667520, lo := 2170970, hi := 4341938, k := 3799133971465, N0 := 68026264077469961041954775707642502135, pe := [(5, 1), (7, 1), (137, 1), (27919, 1), (205529, 1), (104472479, 1), (23665361405333357, 1)], hprime := hprime_1708, heq := rfl },
  { C := 125067215, D := 65691648, P := 121332422621, Q := 115499529600, lo := 21712707, hi := 43425412, k := 698886091085, N0 := 230271779148135788337367720500910132915, pe := [(5, 1), (7, 1), (13, 1), (103, 1), (379, 1), (12964413820313936501345031101849, 1)], hprime := hprime_1709, heq := rfl },
  { C := 125067215, D := 65691648, P := 124999254587, Q := 118990132800, lo := 2174172, hi := 4348341, k := 7190469643595, N0 := 244400451702969410899834705156252660405, pe := [(5, 1), (7, 1), (443, 1), (522191, 1), (30185672177578455138803527691, 1)], hprime := hprime_1710, heq := rfl },
  { C := 125067215, D := 65691648, P := 10393646903, Q := 9893990400, lo := 2175600, hi := 4351197, k := 597492773255, N0 := 1689752412623276369750256305503194745, pe := [(5, 1), (7, 1), (79, 1), (2459, 1), (907297, 1), (273917598812058540392071, 1)], hprime := hprime_1711, heq := rfl },
  { C := 125067215, D := 65691648, P := 180767285093, Q := 172077212160, lo := 2175866, hi := 4351730, k := 10390379553365, N0 := 511124653002701063333275088180123409835, pe := [(5, 1), (7, 1), (23, 1), (971, 1), (13249, 1), (481837, 1), (13524661441, 1), (7573594868129, 1)], hprime := hprime_1712, heq := rfl },
  { C := 125067215, D := 65691648, P := 180763875451, Q := 172073966400, lo := 2176709, hi := 4353415, k := 10386161815435, N0 := 511105371373669913572466867057835880565, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (28410409, 1), (475487627605912546930556071, 1)], hprime := hprime_1713, heq := rfl },
  { C := 125067215, D := 65691648, P := 11523597391, Q := 10969620480, lo := 2176887, hi := 4353771, k := 662057866015, N0 := 2077128242443061172880342561652649185, pe := [(5, 1), (7, 1), (13, 1), (127609, 1), (534350413, 1), (66949056260025402571, 1)], hprime := hprime_1714, heq := rfl },
  { C := 125067215, D := 65691648, P := 28857131311, Q := 27469874880, lo := 2178759, hi := 4357515, k := 1656485935615, N0 := 13025471974671345183587939895032579585, pe := [(5, 1), (7, 1), (9987103547, 1), (37263691157508633092914673, 1)], hprime := hprime_1715, heq := rfl },
  { C := 125067215, D := 65691648, P := 124988983349, Q := 118980355200, lo := 2179505, hi := 4359007, k := 7172285936165, N0 := 244360288115318889803512824477227535835, pe := [(5, 1), (7, 1), (6981722517580539708671794985063643881, 1)], hprime := hprime_1716, heq := rfl },
  { C := 125067215, D := 65691648, P := 180743417599, Q := 172054491840, lo := 2181778, hi := 4363554, k := 10360855387855, N0 := 510989689237104092784409851526793994545, pe := [(5, 1), (7, 1), (23, 1), (523049, 1), (1213595285134928554867553652181, 1)], hprime := hprime_1717, heq := rfl },
  { C := 125067215, D := 65691648, P := 124982135857, Q := 118973836800, lo := 2183076, hi := 4366148, k := 7160163464545, N0 := 244333514223782997922081177139188599455, pe := [(5, 1), (7, 1), (13, 1), (6161104163, 1), (87159171530105622497325827, 1)], hprime := hprime_1718, heq := rfl },
  { C := 125067215, D := 65691648, P := 180733188673, Q := 172044754560, lo := 2184323, hi := 4368642, k := 10348202174065, N0 := 510931853078720446675462115248712309135, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (90659534467, 1), (411817400035738700338513, 1)], hprime := hprime_1719, heq := rfl },
  { C := 125067215, D := 65691648, P := 28046158363, Q := 26697888000, lo := 2187133, hi := 4374263, k := 1603769478955, N0 := 12303648648603682543402730198690681045, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (29, 1), (41, 1), (915338014700111671108910419721, 1)], hprime := hprime_1720, heq := rfl },
  { C := 125067215, D := 65691648, P := 85996811077, Q := 81862663680, lo := 2189019, hi := 4378036, k := 4913336348725, N0 := 115678287503128163715198528792483401675, pe := [(5, 2), (7, 1), (347, 1), (373, 1), (577, 1), (3768967, 1), (2348428527753429886789, 1)], hprime := hprime_1721, heq := rfl },
  { C := 125067215, D := 65691648, P := 65936554363, Q := 62766768960, lo := 2190680, hi := 4381358, k := 3764358783115, N0 := 68004813428707054993692756467098804085, pe := [(5, 1), (7, 2), (17, 1), (24917, 1), (1589549693, 1), (412244420110675238129, 1)], hprime := hprime_1722, heq := rfl },
  { C := 125067215, D := 65691648, P := 180705911537, Q := 172018788480, lo := 2191137, hi := 4382272, k := 10314460270625, N0 := 510777639325665362869642518169926135775, pe := [(5, 2), (7, 1), (23, 1), (41325983, 1), (8251174439, 1), (372157718388781583, 1)], hprime := hprime_1723, heq := rfl },
  { C := 125067215, D := 65691648, P := 124961593381, Q := 118954281600, lo := 2193860, hi := 4387716, k := 7123796049685, N0 := 244253201350284708755144346075365294315, pe := [(5, 1), (7, 1), (2386751111055710209, 1), (2923917313119259801, 1)], hprime := hprime_1724, heq := rfl },
  { C := 125067215, D := 65691648, P := 225978803, Q := 215115264, lo := 2197030, hi := 4394056, k := 12863986499, N0 := 798771504832762537640409549448381, pe := [(7, 1), (13, 1), (19, 1), (31, 1), (14902731484407592261803570019, 1)], hprime := hprime_1725, heq := rfl },
  { C := 125067215, D := 65691648, P := 180682044043, Q := 171996068160, lo := 2197137, hi := 4394271, k := 10284936105115, N0 := 510642721385794858981531148732696458085, pe := [(5, 1), (7, 1), (19, 2), (23, 1), (307, 1), (142966919177, 1), (40035027356250163243, 1)], hprime := hprime_1726, heq := rfl },
  { C := 125067215, D := 65691648, P := 173163783433, Q := 164839167360, lo := 21990847, hi := 43981692, k := 984823969465, N0 := 469030527262348353117549743615769233735, pe := [(5, 1), (7, 1), (23, 1), (35267, 1), (893033, 1), (18499892480398068364512257, 1)], hprime := hprime_1727, heq := rfl },
  { C := 125067215, D := 65691648, P := 180671815117, Q := 171986330880, lo := 2199719, hi := 4399435, k := 10272282891325, N0 := 510584904867008270012906498404371803075, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (67, 1), (4177, 1), (46993, 1), (741969896158550180250253, 1)], hprime := hprime_1728, heq := rfl },
  { C := 125067215, D := 65691648, P := 85986476371, Q := 81852825600, lo := 2200616, hi := 4401229, k := 4886856900835, N0 := 115650485513419379642134413971061563165, pe := [(5, 1), (7, 1), (13, 1), (127, 1), (2001392844395939770565621077633669, 1)], hprime := hprime_1729, heq := rfl },
  { C := 125067215, D := 65691648, P := 180661586191, Q := 171976593600, lo := 2202307, hi := 4404612, k := 10259629677535, N0 := 510527091621487857234335695734339986465, pe := [(5, 1), (7, 1), (23, 1), (634195144871413487247621982278683213, 1)], hprime := hprime_1730, heq := rfl },
  { C := 125067215, D := 65691648, P := 180654766907, Q := 171970102080, lo := 2204036, hi := 4408070, k := 10251194201675, N0 := 510488551276288791043096187097814796725, pe := [(5, 2), (7, 1), (23, 1), (78774467, 1), (1610032521492521824245809887, 1)], hprime := hprime_1731, heq := rfl },
  { C := 125067215, D := 65691648, P := 85983031469, Q := 81849546240, lo := 2204510, hi := 4409016, k := 4878030418205, N0 := 115641218926038903202946963306024980195, pe := [(5, 1), (7, 1), (29, 1), (139, 1), (1787, 1), (40410679, 1), (11350398724789664778779, 1)], hprime := hprime_1732, heq := rfl },
  { C := 125067215, D := 65691648, P := 180630899413, Q := 171947381760, lo := 2210110, hi := 4420218, k := 10221670036165, N0 := 510353671524523676038946373674001567035, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (563, 1), (2939, 1), (230519633161, 1), (38653694226262517, 1)], hprime := hprime_1733, heq := rfl },
  { C := 125067215, D := 65691648, P := 7825837589, Q := 7449624000, lo := 2210469, hi := 4420936, k := 442782159365, N0 := 957963177732599260053819728440880635, pe := [(5, 1), (7, 1), (13, 1), (2089, 1), (1007857145732065145060015811173, 1)], hprime := hprime_1734, heq := rfl },
  { C := 125067215, D := 65691648, P := 18494058641, Q := 17604988800, lo := 2210627, hi := 4421250, k := 1046310529985, N0 := 5349973308804192303298659491942782015, pe := [(5, 1), (7, 1), (95655972828863, 1), (1597980510062052707083, 1)], hprime := hprime_1735, heq := rfl },
  { C := 125067215, D := 65691648, P := 50630167207, Q := 48196209600, lo := 2210654, hi := 4421306, k := 2864391023095, N0 := 40096445799889213754663443554032784905, pe := [(5, 1), (7, 2), (271, 1), (603907610511171229078446322072939, 1)], hprime := hprime_1736, heq := rfl },
  { C := 125067215, D := 65691648, P := 124927355921, Q := 118921689600, lo := 2212080, hi := 4424157, k := 7063183691585, N0 := 244119375898152181734776664136638132415, pe := [(5, 1), (7, 1), (173, 1), (153913, 1), (261946620747866254635242624881, 1)], hprime := hprime_1737, heq := rfl },
  { C := 125067215, D := 65691648, P := 180613851203, Q := 171931152960, lo := 2214471, hi := 4428938, k := 10200581346515, N0 := 510257339755578705002828380089396816685, pe := [(5, 1), (7, 1), (23, 1), (508951, 1), (1507171, 1), (826332585491484590061877, 1)], hprime := hprime_1738, heq := rfl },
  { C := 125067215, D := 65691648, P := 124920508429, Q := 118915171200, lo := 2215762, hi := 4431520, k := 7051061219965, N0 := 244092615208280369569382183224039452035, pe := [(5, 1), (7, 1), (1531, 1), (484316797, 1), (9405499701009250755492943, 1)], hprime := hprime_1739, heq := rfl },
  { C := 125067215, D := 65691648, P := 28853538317, Q := 27466454400, lo := 2216194, hi := 4432384, k := 1628302725245, N0 := 13022228479309361263690755146125946755, pe := [(5, 1), (7, 1), (189947287, 1), (1958773282386551390016620039, 1)], hprime := hprime_1740, heq := rfl },
  { C := 125067215, D := 65691648, P := 65922690131, Q := 62753570880, lo := 2217534, hi := 4435065, k := 3717991865315, N0 := 67976217825416153988738407808705913885, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (2791, 1), (2817293951139575670237181347743, 1)], hprime := hprime_1741, heq := rfl },
  { C := 125067215, D := 65691648, P := 13266978727, Q := 12629191680, lo := 2218613, hi := 4437223, k := 747884041975, N0 := 2753158530936571840307804217972828425, pe := [(5, 2), (7, 1), (67, 1), (181, 1), (1297298133297163043648908206233, 1)], hprime := hprime_1742, heq := rfl },
  { C := 125067215, D := 65691648, P := 180589983709, Q := 171908432640, lo := 2220605, hi := 4441207, k := 10171057181005, N0 := 510122490554297901105847811476316745395, pe := [(5, 1), (7, 1), (23, 1), (5197, 1), (37649, 1), (5943803, 1), (544888976620271939321, 1)], hprime := hprime_1743, heq := rfl },
  { C := 125067215, D := 65691648, P := 33864291079, Q := 32236323840, lo := 2224638, hi := 4449272, k := 1903822701655, N0 := 17937880655989171865813263166758648745, pe := [(5, 1), (7, 1), (239, 1), (1699, 1), (1262152425092301182462259411887, 1)], hprime := hprime_1744, heq := rfl },
  { C := 125067215, D := 65691648, P := 180562706573, Q := 171882466560, lo := 2227660, hi := 4455317, k := 10137315277565, N0 := 509968399003180061728705193640463205635, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (307, 1), (443, 1), (7229, 1), (97847, 1), (83358991620791650091, 1)], hprime := hprime_1745, heq := rfl },
  { C := 125067215, D := 65691648, P := 124896542207, Q := 118892356800, lo := 2228748, hi := 4457492, k := 7008632569295, N0 := 243998964345185096742034020652204294705, pe := [(5, 1), (7, 1), (647, 1), (40156427, 1), (268324664084582523079966727, 1)], hprime := hprime_1746, heq := rfl },
  { C := 125067215, D := 65691648, P := 7825149331, Q := 7448968800, lo := 2229531, hi := 4459059, k := 438957881635, N0 := 957794681692084209702111543232710365, pe := [(5, 1), (7, 2), (13, 2), (421, 1), (483662567, 1), (113604375821836130219, 1)], hprime := hprime_1747, heq := rfl },
  { C := 125067215, D := 65691648, P := 180552477647, Q := 171872729280, lo := 2230317, hi := 4460632, k := 10124662063775, N0 := 509910620672498861644042099325554998625, pe := [(5, 3), (7, 1), (19, 1), (23, 1), (241844838312563, 1), (5514012484594143917, 1)], hprime := hprime_1748, heq := rfl },
  { C := 125067215, D := 65691648, P := 12835263887, Q := 12218230752, lo := 2231561, hi := 4463120, k := 719349153887, N0 := 2576895201153319888289492197858541473, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (31, 1), (2417077449113, 1), (966554499051768611, 1)], hprime := hprime_1749, heq := rfl },
  { C := 125067215, D := 65691648, P := 10389129031, Q := 9889689600, lo := 2232996, hi := 4465989, k := 581882102935, N0 := 1688283721284889746116441338359561065, pe := [(5, 1), (7, 1), (2169617, 1), (22232807795567996512306633427, 1)], hprime := hprime_1750, heq := rfl },
  { C := 125067215, D := 65691648, P := 180538839079, Q := 171859746240, lo := 2233871, hi := 4467740, k := 10107791112055, N0 := 509833587990004646715686181040799582345, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (59, 1), (2937329, 1), (82402973, 1), (117636942285515459, 1)], hprime := hprime_1751, heq := rfl },
  { C := 125067215, D := 65691648, P := 124886270969, Q := 118882579200, lo := 2234361, hi := 4468720, k := 6990448861865, N0 := 243958833761694774935805056036779810135, pe := [(5, 1), (7, 1), (6970252393191279283880144458193708861, 1)], hprime := hprime_1752, heq := rfl },
  { C := 125067215, D := 65691648, P := 124879423477, Q := 118876060800, lo := 2238120, hi := 4476237, k := 6978326390245, N0 := 243932081872932349247768686074474633755, pe := [(5, 1), (7, 1), (353, 1), (1676561, 1), (33796109, 1), (348449712917434904669, 1)], hprime := hprime_1753, heq := rfl },
  { C := 125067215, D := 65691648, P := 10388564297, Q := 9889152000, lo := 2240388, hi := 4480772, k := 579930769145, N0 := 1688100179765833444356195202561390855, pe := [(5, 1), (7, 1), (13, 1), (15934943, 1), (129714329, 1), (1794933452704893623, 1)], hprime := hprime_1754, heq := rfl },
  { C := 125067215, D := 65691648, P := 180511561943, Q := 171833780160, lo := 2241015, hi := 4482027, k := 10074049208615, N0 := 509679540082435823205928198648850554585, pe := [(5, 1), (7, 1), (23, 1), (8881969, 1), (189114007, 1), (376936653126891949459, 1)], hprime := hprime_1755, heq := rfl },
  { C := 125067215, D := 65691648, P := 180491104091, Q := 171814305600, lo := 2246404, hi := 4492805, k := 10048742781035, N0 := 509564019427001361127194334260255362965, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (937, 1), (4801, 1), (7077612643, 1), (50078842313089519, 1)], hprime := hprime_1756, heq := rfl },
  { C := 125067215, D := 65691648, P := 124858881001, Q := 118856505600, lo := 2249475, hi := 4498947, k := 6941958975385, N0 := 243851835007754458661017687137852608615, pe := [(5, 1), (7, 1), (103, 1), (397, 1), (10781, 1), (8440521039173, 1), (1872414300758983, 1)], hprime := hprime_1757, heq := rfl },
  { C := 125067215, D := 65691648, P := 180477465523, Q := 171801322560, lo := 2250012, hi := 4500020, k := 10031871829315, N0 := 509487012930636555719269197241842653885, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (8597857, 1), (1795408030597722839511126961, 1)], hprime := hprime_1758, heq := rfl },
  { C := 125067215, D := 65691648, P := 14945158747, Q := 14226696000, lo := 2253482, hi := 4506962, k := 829449836395, N0 := 3493720963419728349621281683773843605, pe := [(5, 1), (23, 1), (281, 1), (40543, 1), (13654747, 1), (195292028452550504227, 1)], hprime := hprime_1759, heq := rfl },
  { C := 125067215, D := 65691648, P := 124848609763, Q := 118846728000, lo := 2255197, hi := 4510391, k := 6923775267955, N0 := 243811716525789543261156125079081692045, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (131, 1), (6287, 1), (1601470379, 1), (23897946675236686069, 1)], hprime := hprime_1760, heq := rfl },
  { C := 125067215, D := 65691648, P := 10387434829, Q := 9888076800, lo := 2255321, hi := 4510639, k := 576028101565, N0 := 1687733126659882191631690087694906435, pe := [(5, 1), (7, 1), (449, 1), (49157, 1), (223711, 1), (341924563, 1), (28561852975009, 1)], hprime := hprime_1761, heq := rfl },
  { C := 125067215, D := 65691648, P := 173143325581, Q := 164819692800, lo := 22568170, hi := 45136337, k := 959517541885, N0 := 468919709199320350749510348307885210115, pe := [(5, 1), (7, 1), (23, 1), (1087, 1), (4861, 1), (110242090848136809708382311149, 1)], hprime := hprime_1762, heq := rfl },
  { C := 125067215, D := 65691648, P := 844717793, Q := 804109440, lo := 2260281, hi := 4520559, k := 46740457745, N0 := 11161188287189795312525262690531055, pe := [(5, 1), (23, 1), (8941, 1), (112921, 1), (266687, 1), (171698257, 1), (2099346143, 1)], hprime := hprime_1763, heq := rfl },
  { C := 125067215, D := 65691648, P := 85934802841, Q := 81803635200, lo := 2260537, hi := 4521072, k := 4754459661385, N0 := 115511525685140941275603503455974386615, pe := [(5, 1), (7, 1), (167, 1), (461, 1), (4408531500111439, 1), (9724021959153673, 1)], hprime := hprime_1764, heq := rfl },
  { C := 125067215, D := 65691648, P := 124834914779, Q := 118833691200, lo := 2262874, hi := 4525744, k := 6899530324715, N0 := 243758230350483464839799607055058347285, pe := [(5, 1), (7, 1), (19, 1), (191, 1), (929692963, 1), (2064261591766279025291713, 1)], hprime := hprime_1765, heq := rfl },
  { C := 125067215, D := 65691648, P := 180419501609, Q := 171746144640, lo := 2265481, hi := 4530960, k := 9960170284505, N0 := 509159800240865293838322010136396601895, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (1367, 1), (5086153, 1), (694430834683933242969319, 1)], hprime := hprime_1766, heq := rfl },
  { C := 125067215, D := 65691648, P := 17416022927, Q := 16578777600, lo := 2266847, hi := 4533692, k := 960882931295, N0 := 4744441818743273199131779542947596705, pe := [(5, 1), (7, 1), (22877, 1), (1002375490140821, 1), (5911362195587339, 1)], hprime := hprime_1767, heq := rfl },
  { C := 125067215, D := 65691648, P := 7083651139, Q := 6743116800, lo := 2268653, hi := 4537303, k := 390510664915, N0 := 784876775935387269782646350759863085, pe := [(5, 1), (7, 1), (37, 1), (349, 1), (653, 1), (19141, 1), (95905633463, 1), (1448719682713, 1)], hprime := hprime_1768, heq := rfl },
  { C := 125067215, D := 65691648, P := 3666312127, Q := 3490060480, lo := 2269337, hi := 4538671, k := 202057125775, N0 := 210254848846760619505205858615488625, pe := [(5, 3), (23, 1), (2878091773, 1), (25409933770726807793471, 1)], hprime := hprime_1769, heq := rfl },
  { C := 125067215, D := 65691648, P := 121315303891, Q := 115483233600, lo := 22693724, hi := 45387446, k := 668579912035, N0 := 230206805416481233120142698268084151965, pe := [(5, 1), (7, 1), (6577337297613749517718362807659547199, 1)], hprime := hprime_1770, heq := rfl },
  { C := 125067215, D := 65691648, P := 180399043757, Q := 171726670080, lo := 2270994, hi := 4541986, k := 9934863856925, N0 := 509044338504222003180557403597072501475, pe := [(5, 2), (7, 1), (23, 1), (3692261, 1), (93682921, 1), (365625864695586379399, 1)], hprime := hprime_1771, heq := rfl },
  { C := 125067215, D := 65691648, P := 31633983247, Q := 30113233920, lo := 2271730, hi := 4543458, k := 1741569653215, N0 := 15652903574589315185209638432496420385, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (47, 1), (17623, 1), (333803, 1), (1260375253, 1), (1360966297963, 1)], hprime := hprime_1772, heq := rfl },
  { C := 125067215, D := 65691648, P := 124814372303, Q := 118814136000, lo := 2274490, hi := 4548977, k := 6863162909855, N0 := 243678012088911080304462468706890210145, pe := [(5, 1), (7, 1), (23, 1), (1063, 1), (1153, 1), (91411, 1), (2701838779952667139916041, 1)], hprime := hprime_1773, heq := rfl },
  { C := 125067215, D := 65691648, P := 9536647027, Q := 9078189120, lo := 2275354, hi := 4550706, k := 524192019715, N0 := 1422586118038083138226100432343173885, pe := [(5, 1), (7, 1), (13, 1), (124550234112281, 1), (25102826334059119187, 1)], hprime := hprime_1774, heq := rfl },
  { C := 125067215, D := 65691648, P := 43294179641, Q := 41212886400, lo := 2275560, hi := 4551117, k := 2379496004585, N0 := 29318799172064088301165327139980731415, pe := [(5, 1), (7, 1), (683, 1), (313669, 1), (3910081693929367118597956747, 1)], hprime := hprime_1775, heq := rfl },
  { C := 125067215, D := 65691648, P := 10385740627, Q := 9886464000, lo := 2278105, hi := 4556207, k := 570174100195, N0 := 1687182621831358689534900307219819805, pe := [(5, 1), (7, 1), (419, 1), (541, 1), (212658507257444440254393759737, 1)], hprime := hprime_1776, heq := rfl },
  { C := 125067215, D := 65691648, P := 124807524811, Q := 118807617600, lo := 2278390, hi := 4556776, k := 6851040438235, N0 := 243651275602090080951802792907598665765, pe := [(5, 1), (7, 1), (24697, 1), (18379177, 1), (977533635971, 1), (15689123191421, 1)], hprime := hprime_1777, heq := rfl },
  { C := 125067215, D := 65691648, P := 24660098251, Q := 23474606400, lo := 2282449, hi := 4564894, k := 1351255753435, N0 := 9512107583670903027514267039660342565, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (59, 1), (14261137765157014711525974017287, 1)], hprime := hprime_1778, heq := rfl },
  { C := 125067215, D := 65691648, P := 124797253573, Q := 118797840000, lo := 2284265, hi := 4568527, k := 6832856730805, N0 := 243611173622205265196987688880628069195, pe := [(5, 1), (7, 1), (1295657236652791, 1), (5372037487576617168847, 1)], hprime := hprime_1779, heq := rfl },
  { C := 125067215, D := 65691648, P := 10385175893, Q := 9885926400, lo := 2285804, hi := 4571605, k := 568222766405, N0 := 1686999140176625089366628484881361595, pe := [(5, 1), (7, 1), (37, 1), (71, 1), (58099, 1), (315804334647448209561084529, 1)], hprime := hprime_1780, heq := rfl },
  { C := 125067215, D := 65691648, P := 13770241181, Q := 13108260480, lo := 2289246, hi := 4578490, k := 752302961165, N0 := 2965993818284185538622559252117442035, pe := [(5, 1), (7, 1), (2459, 1), (32751881, 1), (2650031749, 1), (397060188113231, 1)], hprime := hprime_1781, heq := rfl },
  { C := 125067215, D := 65691648, P := 85910688527, Q := 81780679680, lo := 2289658, hi := 4579312, k := 4692674282975, N0 := 115446706352392056066828368153272187425, pe := [(5, 2), (7, 1), (37, 1), (144917, 1), (82011210769, 1), (1500200189184849671, 1)], hprime := hprime_1782, heq := rfl },
  { C := 125067215, D := 65691648, P := 124783558589, Q := 118784803200, lo := 2292147, hi := 4584292, k := 6808611787565, N0 := 243557709449672652969026448232338484435, pe := [(5, 1), (7, 1), (31337, 1), (157477, 1), (4947853, 1), (29448229, 1), (9677948715157, 1)], hprime := hprime_1783, heq := rfl },
  { C := 125067215, D := 65691648, P := 180317212349, Q := 171648771840, lo := 2293331, hi := 4586659, k := 9833638146605, N0 := 508582622488295888151652883771489635795, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (18257, 1), (2661906940920295423939535925059, 1)], hprime := hprime_1784, heq := rfl },
  { C := 125067215, D := 65691648, P := 180313802707, Q := 171645526080, lo := 2294272, hi := 4588540, k := 9829420408675, N0 := 508563388867168655844967761637497069725, pe := [(5, 2), (7, 1), (23, 1), (661, 1), (270653, 1), (272442585659, 1), (2592327754050367, 1)], hprime := hprime_1785, heq := rfl },
  { C := 125067215, D := 65691648, P := 28846352329, Q := 27459613440, lo := 2295090, hi := 4590177, k := 1571936304505, N0 := 13015742700238861151289181035335221895, pe := [(5, 1), (7, 2), (13073597, 1), (4063570294322075919945533543, 1)], hprime := hprime_1786, heq := rfl },
  { C := 125067215, D := 65691648, P := 124776711097, Q := 118778284800, lo := 2296110, hi := 4592217, k := 6796489315945, N0 := 243530979563683693474385355645767068055, pe := [(5, 1), (7, 1), (59, 1), (402732269, 1), (58290826501, 1), (5023628522245063, 1)], hprime := hprime_1787, heq := rfl },
  { C := 125067215, D := 65691648, P := 180303573781, Q := 171635788800, lo := 2297098, hi := 4594194, k := 9816767194885, N0 := 508505690185964409718281627007714597115, pe := [(5, 1), (7, 1), (23, 1), (20662127, 1), (85364172585971, 1), (358137068897579, 1)], hprime := hprime_1788, heq := rfl },
  { C := 125067215, D := 65691648, P := 979021247, Q := 931956480, lo := 2297992, hi := 4595981, k := 53282840975, N0 := 14992407613906620665786993303117425, pe := [(5, 2), (7, 1), (13, 1), (12536529392887, 1), (525669351884354941, 1)], hprime := hprime_1789, heq := rfl },
  { C := 125067215, D := 65691648, P := 24092376991, Q := 22934177280, lo := 2301709, hi := 4603416, k := 1309100264815, N0 := 9079176259041527203358795999472202385, pe := [(5, 1), (7, 2), (43, 1), (861810750739584926754513146603911, 1)], hprime := hprime_1790, heq := rfl },
  { C := 125067215, D := 65691648, P := 180286525571, Q := 171619560000, lo := 2301826, hi := 4603649, k := 9795678505235, N0 := 508409532991215502151702175198727894765, pe := [(5, 1), (7, 1), (23, 1), (937, 1), (674028428234971532181737904371329, 1)], hprime := hprime_1791, heq := rfl },
  { C := 125067215, D := 65691648, P := 124766439859, Q := 118768507200, lo := 2302080, hi := 4604157, k := 6778305608515, N0 := 243490887485046937506598126437876663485, pe := [(5, 1), (7, 1), (61, 1), (163, 1), (383, 1), (5741, 1), (318207863764260423897820099, 1)], hprime := hprime_1792, heq := rfl },
  { C := 125067215, D := 65691648, P := 85900353821, Q := 81770841600, lo := 2302374, hi := 4604745, k := 4666194835085, N0 := 115418932207275206437536288660751468915, pe := [(5, 1), (7, 1), (29, 1), (113713233701748971859641663705173861, 1)], hprime := hprime_1793, heq := rfl },
  { C := 125067215, D := 65691648, P := 1625904323, Q := 1547741760, lo := 2304179, hi := 4608356, k := 88251570515, N0 := 41350152747580056396528313865856685, pe := [(5, 1), (23, 1), (93175603, 1), (38703644627, 1), (99706897391399, 1)], hprime := hprime_1794, heq := rfl },
  { C := 125067215, D := 65691648, P := 33853617877, Q := 32226163200, lo := 2309739, hi := 4619474, k := 1833099304645, N0 := 17926574972401132836917334321733591355, pe := [(5, 1), (7, 1), (271, 1), (6301189, 1), (299942136296551714671019387, 1)], hprime := hprime_1795, heq := rfl },
  { C := 125067215, D := 65691648, P := 180255838793, Q := 171590348160, lo := 2310387, hi := 4620772, k := 9757718863865, N0 := 508236472953530701862236095550601699335, pe := [(5, 1), (7, 1), (23, 1), (23716603, 1), (84138220197439, 1), (316391016075391, 1)], hprime := hprime_1796, heq := rfl },
  { C := 125067215, D := 65691648, P := 11601010721, Q := 11043312000, lo := 2313103, hi := 4626203, k := 627255739985, N0 := 2105129427085899785620827039913540015, pe := [(5, 1), (7, 1), (23, 1), (409, 1), (6393808340554601544809570501947, 1)], hprime := hprime_1797, heq := rfl },
  { C := 125067215, D := 65691648, P := 180245609867, Q := 171580610880, lo := 2313256, hi := 4626509, k := 9745065650075, N0 := 508178792820834787479188430984478644325, pe := [(5, 2), (7, 1), (23, 1), (89, 1), (1019, 1), (9539, 1), (145943115511795332374214757, 1)], hprime := hprime_1798, heq := rfl },
  { C := 125067215, D := 65691648, P := 124745897383, Q := 118748952000, lo := 2314117, hi := 4628230, k := 6741938193655, N0 := 243410713229021485358051542841176046345, pe := [(5, 1), (7, 1), (298697207, 1), (25830742271, 1), (901371031794723211, 1)], hprime := hprime_1799, heq := rfl },
  { C := 125067215, D := 65691648, P := 124742473637, Q := 118745692800, lo := 2316136, hi := 4632268, k := 6735876957845, N0 := 243397352136512362194575170088643746155, pe := [(5, 1), (7, 1), (4651, 1), (1495207495386628756916025248571083, 1)], hprime := hprime_1800, heq := rfl },
  { C := 125067215, D := 65691648, P := 65874165319, Q := 62707377600, lo := 2317036, hi := 4634070, k := 3555707653015, N0 := 67876180569434764005953280465319162985, pe := [(5, 1), (7, 1), (12967, 1), (149558066232821258372248852505413, 1)], hprime := hprime_1801, heq := rfl },
  { C := 125067215, D := 65691648, P := 12829467659, Q := 12212712960, lo := 2319571, hi := 4639138, k := 691743016475, N0 := 2574568302280305268274903441633393125, pe := [(5, 4), (7, 1), (17, 1), (23, 1), (167, 1), (503, 1), (924224687, 1), (19385972048851691, 1)], hprime := hprime_1802, heq := rfl },
  { C := 125067215, D := 65691648, P := 50598718813, Q := 48166272000, lo := 2320689, hi := 4641374, k := 2726882496205, N0 := 40046649442494028570177516537844543795, pe := [(5, 1), (7, 1), (845460937, 1), (3859383355781, 1), (350660361022421, 1)], hprime := hprime_1803, heq := rfl },
  { C := 125067215, D := 65691648, P := 180201284521, Q := 171538416000, lo := 2325773, hi := 4651543, k := 9690235056985, N0 := 507928883403561638904381901915995983015, pe := [(5, 1), (7, 1), (23, 1), (243433, 1), (1631243, 1), (1588945191470976320799817, 1)], hprime := hprime_1804, heq := rfl },
  { C := 125067215, D := 65691648, P := 124725354907, Q := 118729396800, lo := 2326284, hi := 4652565, k := 6705570778795, N0 := 243330552174660112925542125669915685205, pe := [(5, 1), (7, 1), (31, 1), (103, 1), (34939, 1), (73847, 1), (103043, 1), (8189697425678181289, 1)], hprime := hprime_1805, heq := rfl },
  { C := 125067215, D := 65691648, P := 180184236311, Q := 171522187200, lo := 2330625, hi := 4661247, k := 9669146367335, N0 := 507832780763249001172033244411889920665, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (48526782681629144880270735251972281, 1)], hprime := hprime_1806, heq := rfl },
  { C := 125067215, D := 65691648, P := 7059917633, Q := 6720524160, lo := 2332802, hi := 4665600, k := 378499729265, N0 := 779626177119801101776555387895969935, pe := [(5, 1), (7, 1), (91301519, 1), (243972212904741674600352139, 1)], hprime := hprime_1807, heq := rfl },
  { C := 125067215, D := 65691648, P := 10381787489, Q := 9882700800, lo := 2333131, hi := 4666260, k := 556514763665, N0 := 1685898459773352943928907647959604335, pe := [(5, 1), (7, 1), (2221, 1), (3851, 1), (1100827457, 1), (5115899909623154123, 1)], hprime := hprime_1808, heq := rfl },
  { C := 125067215, D := 65691648, P := 20098547311, Q := 19132344000, lo := 2333537, hi := 4667072, k := 1077193315135, N0 := 6318536247164396780880081320236444865, pe := [(5, 1), (7, 1), (17, 1), (589917827, 1), (18001470992495477133546121, 1)], hprime := hprime_1809, heq := rfl },
  { C := 125067215, D := 65691648, P := 180170597743, Q := 171509204160, lo := 2334522, hi := 4669041, k := 9652275415615, N0 := 507755905197531243366262013725190747585, pe := [(5, 1), (7, 1), (23, 1), (1303, 1), (24952951, 1), (19399599900776432272487549, 1)], hprime := hprime_1810, heq := rfl },
  { C := 125067215, D := 65691648, P := 180153549533, Q := 171492975360, lo := 2339412, hi := 4678822, k := 9631186725965, N0 := 507659818923549486584182594512548877235, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (37, 2), (53, 1), (497279, 1), (1028131230803612073519677, 1)], hprime := hprime_1811, heq := rfl },
  { C := 125067215, D := 65691648, P := 85869349703, Q := 81741327360, lo := 2341403, hi := 4682804, k := 4586756491415, N0 := 115335629820030850349175915619998119785, pe := [(5, 1), (7, 2), (659, 1), (15252793973, 1), (19411274899, 1), (2412728912201, 1)], hprime := hprime_1812, heq := rfl },
  { C := 125067215, D := 65691648, P := 180143320607, Q := 171483238080, lo := 2342357, hi := 4684711, k := 9618533512175, N0 := 507602171523515334101673406529354206225, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (4348701405213239101320825928715821, 1)], hprime := hprime_1813, heq := rfl },
  { C := 125067215, D := 65691648, P := 1999598987, Q := 1903471680, lo := 2342928, hi := 4685852, k := 106740146075, N0 := 62542172007002920331331502058676325, pe := [(5, 2), (19, 2), (31, 1), (8849, 1), (16619, 1), (1520074845579886480993, 1)], hprime := hprime_1814, heq := rfl },
  { C := 125067215, D := 65691648, P := 43280117953, Q := 41199500160, lo := 2345980, hi := 4691957, k := 2307320116465, N0 := 29299756740735084498453824526633470735, pe := [(5, 1), (7, 1), (13, 1), (1097, 1), (9601, 1), (6114057527988180410031200561, 1)], hprime := hprime_1815, heq := rfl },
  { C := 125067215, D := 65691648, P := 180119453113, Q := 171460517760, lo := 2349258, hi := 4698512, k := 9589009346665, N0 := 507467673652804107937139153239705456535, pe := [(5, 1), (7, 1), (23, 1), (630394625655657276940545531974789387, 1)], hprime := hprime_1816, heq := rfl },
  { C := 125067215, D := 65691648, P := 12827535583, Q := 12210873696, lo := 2350489, hi := 4700975, k := 682540970671, N0 := 2573792902889857915585646225691200849, pe := [(7, 1), (17, 1), (23, 1), (41, 1), (22935855555663205357349120237497, 1)], hprime := hprime_1817, heq := rfl },
  { C := 125067215, D := 65691648, P := 180112633829, Q := 171454026240, lo := 2351237, hi := 4702471, k := 9580573870805, N0 := 507429248963009933794468928529527223595, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (6498421578574757428372529020036207, 1)], hprime := hprime_1818, heq := rfl },
  { C := 125067215, D := 65691648, P := 7821019783, Q := 7445037600, lo := 2351262, hi := 4702521, k := 416012215255, N0 := 956784016662244050827851426637896745, pe := [(5, 1), (7, 1), (13, 1), (4583, 1), (6917513, 1), (66328881490704653383441, 1)], hprime := hprime_1819, heq := rfl },
  { C := 125067215, D := 65691648, P := 7753570499, Q := 7380828000, lo := 23517997, hi := 47035992, k := 41232997715, N0 := 940352008923556214481598891677082285, pe := [(5, 1), (7, 1), (13, 3), (9887, 1), (458173, 1), (4686080653, 1), (576087655861, 1)], hprime := hprime_1820, heq := rfl },
  { C := 125067215, D := 65691648, P := 6716084129, Q := 6393219840, lo := 2353416, hi := 4706829, k := 356912061905, N0 := 705536356610431927364369994242728495, pe := [(5, 1), (7, 1), (23, 1), (876442679019170096104807446264259, 1)], hprime := hprime_1821, heq := rfl },
  { C := 125067215, D := 65691648, P := 10380093287, Q := 9881088000, lo := 2357550, hi := 4715097, k := 550660762295, N0 := 1685348254266442949791989434783077705, pe := [(5, 1), (7, 1), (18061, 1), (163393, 1), (79059619, 1), (206391427429138949, 1)], hprime := hprime_1822, heq := rfl },
  { C := 125067215, D := 65691648, P := 124663727479, Q := 118670731200, lo := 2363591, hi := 4727179, k := 6596468534215, N0 := 243090148221560473924236872708776137785, pe := [(5, 1), (7, 1), (6945432806330299254978196363107889651, 1)], hprime := hprime_1823, heq := rfl },
  { C := 125067215, D := 65691648, P := 85852125193, Q := 81724930560, lo := 2363676, hi := 4727350, k := 4542624078265, N0 := 115289363710149110818291547084177892935, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (193, 1), (1543, 1), (189509, 1), (170689703, 1), (559653971436947, 1)], hprime := hprime_1824, heq := rfl },
  { C := 125067215, D := 65691648, P := 180061489199, Q := 171405339840, lo := 2366195, hi := 4732386, k := 9517307801855, N0 := 507141110160824457083538418362339020545, pe := [(5, 1), (7, 1), (23, 1), (36784873, 1), (17126305063538511189097967653, 1)], hprime := hprime_1825, heq := rfl },
  { C := 125067215, D := 65691648, P := 180051260273, Q := 171395602560, lo := 2369210, hi := 4738417, k := 9504654588065, N0 := 507083492220185890311513859303779895135, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (2203, 1), (3716171, 1), (18200268979, 1), (325201280120957, 1)], hprime := hprime_1826, heq := rfl },
  { C := 125067215, D := 65691648, P := 124653456241, Q := 118660953600, lo := 2369929, hi := 4739856, k := 6578284826785, N0 := 243050092447499937175551851170846437215, pe := [(5, 1), (7, 1), (29, 1), (31, 1), (37, 1), (41, 1), (411796094531, 1), (12365174519206746113, 1)], hprime := hprime_1827, heq := rfl },
  { C := 125067215, D := 65691648, P := 65849902913, Q := 62684280960, lo := 2370273, hi := 4740543, k := 3474565546865, N0 := 67826189565507181076384521020869000335, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (2905384003662762093655366074999743, 1)], hprime := hprime_1828, heq := rfl },
  { C := 125067215, D := 65691648, P := 180041031347, Q := 171385865280, lo := 2372234, hi := 4744464, k := 9492001374275, N0 := 507025877552813499729543147903513608125, pe := [(5, 4), (7, 1), (23, 1), (59908645409, 1), (84107501523309970073677, 1)], hprime := hprime_1829, heq := rfl },
  { C := 125067215, D := 65691648, P := 31623267733, Q := 30103032960, lo := 2374947, hi := 4749891, k := 1665315762565, N0 := 15642300721852651795832443291074432635, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (11161354145287, 1), (133919712988789619597, 1)], hprime := hprime_1830, heq := rfl },
  { C := 125067215, D := 65691648, P := 180030802421, Q := 171376128000, lo := 2375265, hi := 4750527, k := 9479348160485, N0 := 506968266158707285337626284161540159515, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (577, 1), (857, 1), (5827, 1), (59447, 1), (54875500758404635609, 1)], hprime := hprime_1831, heq := rfl },
  { C := 125067215, D := 65691648, P := 172440939329, Q := 164151066240, lo := 237876339, hi := 475752674, k := 90663528305, N0 := 465122897373161523448581939013024766095, pe := [(5, 1), (7, 1), (23, 1), (13151, 1), (491003, 1), (4535227, 1), (62364151, 1), (316369692259, 1)], hprime := hprime_1832, heq := rfl },
  { C := 125067215, D := 65691648, P := 15131647411, Q := 14404219200, lo := 2381229, hi := 4762455, k := 794746752835, N0 := 3581455559976708044290876696895615165, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (1559, 1), (292238231, 1), (6068342633, 1), (84694819291, 1)], hprime := hprime_1833, heq := rfl },
  { C := 125067215, D := 65691648, P := 173102409877, Q := 164780743680, lo := 23819261, hi := 47638518, k := 908904686725, N0 := 468698112352458460294077729591631223675, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (1997, 1), (6963907, 1), (39854779, 1), (11057635909390613, 1)], hprime := hprime_1834, heq := rfl },
  { C := 125067215, D := 65691648, P := 65842970797, Q := 62677681920, lo := 2385943, hi := 4771884, k := 3451382087965, N0 := 67811909804066211920404524962525265635, pe := [(5, 1), (7, 1), (593, 1), (7673, 1), (521206665705233, 1), (816973704813353, 1)], hprime := hprime_1835, heq := rfl },
  { C := 125067215, D := 65691648, P := 14936229029, Q := 14218195200, lo := 2390966, hi := 4781930, k := 781288194965, N0 := 3489547131812731282496146457918717035, pe := [(5, 1), (23, 1), (89, 1), (3285120731, 1), (103783876109819416675651, 1)], hprime := hprime_1836, heq := rfl },
  { C := 125067215, D := 65691648, P := 85831455781, Q := 81705254400, lo := 2390982, hi := 4781961, k := 4489665182485, N0 := 115233856629911474536490000385910113515, pe := [(5, 1), (7, 1), (919, 1), (1290637, 1), (94675781, 1), (29319295700083873103, 1)], hprime := hprime_1837, heq := rfl },
  { C := 125067215, D := 65691648, P := 124619218781, Q := 118628361600, lo := 2391312, hi := 4782621, k := 6517672468685, N0 := 242916597036969403056113329868125675315, pe := [(5, 1), (7, 1), (31, 1), (89, 1), (223, 1), (4457, 1), (75417553831, 1), (33559656321342311, 1)], hprime := hprime_1838, heq := rfl },
  { C := 125067215, D := 65691648, P := 65839504739, Q := 62674382400, lo := 2393858, hi := 4787712, k := 3439790358515, N0 := 67804770487102117384492563754317545485, pe := [(5, 1), (7, 2), (211, 1), (1311631114945393507776236846006723, 1)], hprime := hprime_1839, heq := rfl },
  { C := 125067215, D := 65691648, P := 17412253633, Q := 16575189120, lo := 2393986, hi := 4787968, k := 909655997425, N0 := 4742388281210591185241893139261096975, pe := [(5, 2), (7, 1), (1019, 1), (1381, 1), (226783, 1), (84914274123322057895881, 1)], hprime := hprime_1840, heq := rfl },
  { C := 125067215, D := 65691648, P := 179966019223, Q := 171314458560, lo := 2394654, hi := 4789306, k := 9399211139815, N0 := 506603470008549130157847720527175343385, pe := [(5, 1), (7, 1), (23, 1), (4051819, 1), (25004143, 1), (5069375219, 1), (1225337801659, 1)], hprime := hprime_1841, heq := rfl },
  { C := 125067215, D := 65691648, P := 179955790297, Q := 171304721280, lo := 2397746, hi := 4795489, k := 9386557926025, N0 := 506545882618394874492992406279349376375, pe := [(5, 3), (7, 1), (23, 1), (1553, 1), (453833, 1), (853133, 1), (41859942906307677703, 1)], hprime := hprime_1842, heq := rfl },
  { C := 125067215, D := 65691648, P := 50577753217, Q := 48146313600, lo := 2400424, hi := 4800846, k := 2635210144945, N0 := 40013469060133295398526923700822623055, pe := [(5, 1), (7, 1), (163, 1), (2371, 1), (70999867, 1), (41664048419271785340103, 1)], hprime := hprime_1843, heq := rfl },
  { C := 125067215, D := 65691648, P := 173095590593, Q := 164774252160, lo := 24041449, hi := 48082895, k := 900469210865, N0 := 468661184636395530402700500607377752335, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (71, 1), (2693, 1), (2953, 1), (24974707, 1), (225801839, 1), (3099024919, 1)], hprime := hprime_1844, heq := rfl },
  { C := 125067215, D := 65691648, P := 179928513161, Q := 171278755200, lo := 2406032, hi := 4812060, k := 9352816022585, N0 := 506392332247284831871419267947911785415, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (30259, 1), (3030739, 1), (27328412868270817268153, 1)], hprime := hprime_1845, heq := rfl },
  { C := 125067215, D := 65691648, P := 10376704883, Q := 9877862400, lo := 2407978, hi := 4815953, k := 538952759555, N0 := 1684248112642075118682037418998728445, pe := [(5, 1), (7, 1), (593, 1), (9043966594387, 1), (8972725508415330997, 1)], hprime := hprime_1846, heq := rfl },
  { C := 125067215, D := 65691648, P := 85817676173, Q := 81692136960, lo := 2409546, hi := 4819089, k := 4454359251965, N0 := 115196859334977566200294845341438559235, pe := [(5, 1), (7, 1), (402611249, 1), (54141561443, 1), (150992686722296603, 1)], hprime := hprime_1847, heq := rfl },
  { C := 125067215, D := 65691648, P := 65832572623, Q := 62667783360, lo := 2409848, hi := 4819692, k := 3416606899615, N0 := 67790492980686708396824714979830399585, pe := [(5, 1), (7, 1), (13, 1), (421, 1), (9899365519, 1), (35749332685454961593413, 1)], hprime := hprime_1848, heq := rfl },
  { C := 125067215, D := 65691648, P := 179914874593, Q := 171265772160, lo := 2410197, hi := 4820391, k := 9335945070865, N0 := 506315565790439613734109625870973892335, pe := [(5, 1), (7, 1), (23, 1), (6619, 1), (16086671, 1), (94487123, 1), (62516436148685261, 1)], hprime := hprime_1849, heq := rfl },
  { C := 125067215, D := 65691648, P := 10236086117, Q := 9744000000, lo := 24122542, hi := 48245080, k := 53070645845, N0 := 1638908992328304926153114857649354155, pe := [(5, 1), (7, 2), (4463, 1), (73643, 1), (973185406447, 1), (20913889403453, 1)], hprime := hprime_1850, heq := rfl },
  { C := 125067215, D := 65691648, P := 179908055309, Q := 171259280640, lo := 2412285, hi := 4824567, k := 9327509595005, N0 := 506277184744194455458824036604700171395, pe := [(5, 1), (7, 1), (23, 1), (12107, 1), (2434932024839, 1), (21333842867266812643, 1)], hprime := hprime_1851, heq := rfl },
  { C := 125067215, D := 65691648, P := 179904645667, Q := 171256034880, lo := 2413331, hi := 4826659, k := 9323291857075, N0 := 506257994766616239019523549914612117325, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (57601133, 1), (1832642527, 1), (62710985060373197, 1)], hprime := hprime_1852, heq := rfl },
  { C := 125067215, D := 65691648, P := 173092180951, Q := 164771006400, lo := 24154112, hi := 48308221, k := 896251472935, N0 := 468642721323908428155354194058299823065, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (177967, 1), (1924189612759, 1), (130772160275226497, 1)], hprime := hprime_1853, heq := rfl },
  { C := 125067215, D := 65691648, P := 7818955009, Q := 7443072000, lo := 2417306, hi := 4834609, k := 404539382065, N0 := 956278884212984777756714293475337935, pe := [(5, 1), (7, 1), (13, 1), (983, 1), (71597, 1), (29862408112161694967002507, 1)], hprime := hprime_1854, heq := rfl },
  { C := 125067215, D := 65691648, P := 179887597457, Q := 171239806080, lo := 2418573, hi := 4837142, k := 9302203167425, N0 := 506162050334168783806444195894659910975, pe := [(5, 2), (7, 1), (23, 1), (15649, 1), (45853, 1), (175254569404484822060756867, 1)], hprime := hprime_1855, heq := rfl },
  { C := 125067215, D := 65691648, P := 120972929291, Q := 115157313600, lo := 242245217, hi := 484490431, k := 62456331035, N0 := 228909256026068420697729023988268532965, pe := [(5, 1), (7, 1), (4813, 1), (1358874809451001280447175946028723, 1)], hprime := hprime_1856, heq := rfl },
  { C := 125067215, D := 65691648, P := 121291337669, Q := 115460419200, lo := 24226687, hi := 48453371, k := 626151261365, N0 := 230115857594106282151404361305141410635, pe := [(5, 1), (7, 1), (6574738788403036632897267465861183161, 1)], hprime := hprime_1857, heq := rfl },
  { C := 125067215, D := 65691648, P := 179873958889, Q := 171226823040, lo := 2422783, hi := 4845564, k := 9285332215705, N0 := 506085301334743172016088407995283822695, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (13469, 1), (13718687, 1), (3686194459916329590571, 1)], hprime := hprime_1858, heq := rfl },
  { C := 125067215, D := 65691648, P := 124567862591, Q := 118579473600, lo := 2424142, hi := 4848281, k := 6426753931535, N0 := 242716422679840683731315789713212532465, pe := [(5, 1), (7, 1), (1759, 1), (25463, 1), (46776907, 1), (10920426299, 1), (303099077579, 1)], hprime := hprime_1859, heq := rfl },
  { C := 125067215, D := 65691648, P := 179863729963, Q := 171217085760, lo := 2425952, hi := 4851900, k := 9272679001915, N0 := 506027743403984502061717722672093401285, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (10103, 1), (38729, 1), (94502411271488340712815103, 1)], hprime := hprime_1860, heq := rfl },
  { C := 125067215, D := 65691648, P := 179856910679, Q := 171210594240, lo := 2428068, hi := 4856134, k := 9264243526055, N0 := 505989373268626597753278292266795808345, pe := [(5, 1), (7, 1), (23, 1), (458629, 1), (48636671, 1), (28178648621979503876831, 1)], hprime := hprime_1861, heq := rfl },
  { C := 125067215, D := 65691648, P := 124561015099, Q := 118572955200, lo := 2428590, hi := 4857177, k := 6414631459915, N0 := 242689738999676003242804779615682012085, pe := [(5, 1), (7, 1), (619, 1), (1511, 1), (7413584754180581825832189594659, 1)], hprime := hprime_1862, heq := rfl },
  { C := 125067215, D := 65691648, P := 18486576469, Q := 17597865600, lo := 2430605, hi := 4861207, k := 951230653765, N0 := 5345645070463859752938873338027842235, pe := [(5, 1), (7, 2), (4826279, 1), (4520865758337025318278747257, 1)], hprime := hprime_1863, heq := rfl },
  { C := 125067215, D := 65691648, P := 179843272111, Q := 171197611200, lo := 2432314, hi := 4864624, k := 9247372574335, N0 := 505912637362265690723137895000591073665, pe := [(5, 1), (7, 1), (23, 1), (14287103, 1), (43988127163051148556382564051, 1)], hprime := hprime_1864, heq := rfl },
  { C := 125067215, D := 65691648, P := 15486274861, Q := 14741798400, lo := 2435740, hi := 4871476, k := 795169744285, N0 := 3751293657279083848154984221420591715, pe := [(5, 1), (7, 2), (3583, 1), (1276967, 1), (3346482020718523661463887, 1)], hprime := hprime_1865, heq := rfl },
  { C := 125067215, D := 65691648, P := 85797006761, Q := 81672460800, lo := 2437951, hi := 4875899, k := 4401400356185, N0 := 115141374530413477473510926906291675815, pe := [(5, 1), (7, 3), (17, 1), (9189070908213307, 1), (429780553731230839, 1)], hprime := hprime_1866, heq := rfl },
  { C := 125067215, D := 65691648, P := 173085361667, Q := 164764514880, lo := 24382649, hi := 48765294, k := 887815997075, N0 := 468605795790022949057346196846241577325, pe := [(5, 2), (7, 1), (23, 1), (479, 1), (858978794543, 1), (282959197420812318629, 1)], hprime := hprime_1867, heq := rfl },
  { C := 125067215, D := 65691648, P := 179802356407, Q := 171158662080, lo := 2445143, hi := 4890283, k := 9196759719175, N0 := 505682464558022182326624411557100479225, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (67, 1), (4729, 1), (8436650041069924299167583149, 1)], hprime := hprime_1868, heq := rfl },
  { C := 125067215, D := 65691648, P := 85790116957, Q := 81665902080, lo := 2447572, hi := 4895141, k := 4383747390925, N0 := 115122882565648587571918637862992167475, pe := [(5, 2), (7, 1), (222982730840053, 1), (2950206236841517024169, 1)], hprime := hprime_1869, heq := rfl },
  { C := 125067215, D := 65691648, P := 10373881213, Q := 9875174400, lo := 2451706, hi := 4903409, k := 529196090605, N0 := 1683331602333247641720293009202117395, pe := [(5, 1), (7, 1), (13, 1), (701, 1), (929, 1), (5680996846328874950101676761, 1)], hprime := hprime_1870, heq := rfl },
  { C := 125067215, D := 65691648, P := 28024558087, Q := 26677324800, lo := 2452493, hi := 4904984, k := 1429139723095, N0 := 12284703566379989565530692335505140905, pe := [(5, 1), (7, 1), (17, 1), (163447671851927, 1), (126319086603259387237, 1)], hprime := hprime_1871, heq := rfl },
  { C := 125067215, D := 65691648, P := 179771669629, Q := 171129450240, lo := 2454858, hi := 4909713, k := 9158800077805, N0 := 505509869324134401024804699386557336595, pe := [(5, 1), (7, 1), (23, 1), (627962570588986833571185961970878679, 1)], hprime := hprime_1872, heq := rfl },
  { C := 125067215, D := 65691648, P := 124519930147, Q := 118533844800, lo := 2455633, hi := 4911263, k := 6341896630195, N0 := 242529667722570772982492107356526153805, pe := [(5, 1), (7, 1), (6929419077787736370928345924472175823, 1)], hprime := hprime_1873, heq := rfl },
  { C := 125067215, D := 65691648, P := 43259025421, Q := 41179420800, lo := 2460278, hi := 4920552, k := 2199056284285, N0 := 29271204692485612053560252312916067715, pe := [(5, 1), (7, 1), (23, 1), (73, 1), (26021, 1), (125261, 1), (79914119, 1), (1912310823165529, 1)], hprime := hprime_1874, heq := rfl },
  { C := 125067215, D := 65691648, P := 179751211777, Q := 171109975680, lo := 2461380, hi := 4922757, k := 9133493650225, N0 := 505394822201206761107194129564326100175, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (2920091418178285489569227962237909, 1)], hprime := hprime_1875, heq := rfl },
  { C := 125067215, D := 65691648, P := 85779782251, Q := 81656064000, lo := 2462149, hi := 4924296, k := 4357267943035, N0 := 115095147402960446163907407830933016965, pe := [(5, 1), (7, 1), (32537, 1), (101067485722154071772274560242127, 1)], hprime := hprime_1876, heq := rfl },
  { C := 125067215, D := 65691648, P := 124509658909, Q := 118524067200, lo := 2462491, hi := 4924979, k := 6323712922765, N0 := 242489658154334515239937168307637349235, pe := [(5, 1), (7, 1), (19, 1), (145349, 1), (2508762375301660661915649207791, 1)], hprime := hprime_1877, heq := rfl },
  { C := 125067215, D := 65691648, P := 7817578493, Q := 7441761600, lo := 2463457, hi := 4926910, k := 396890826605, N0 := 955942203345204820289286917713205395, pe := [(5, 1), (7, 1), (13, 1), (2100971875483966637998432786182869, 1)], hprime := hprime_1878, heq := rfl },
  { C := 125067215, D := 65691648, P := 3658288099, Q := 3482420800, lo := 24660297, hi := 49320592, k := 18553382515, N0 := 209335451858403490951469077292505485, pe := [(5, 1), (23, 1), (941, 1), (1934440251891174892126498889179, 1)], hprime := hprime_1879, heq := rfl },
  { C := 125067215, D := 65691648, P := 124499387671, Q := 118514289600, lo := 2469388, hi := 4938774, k := 6305529215335, N0 := 242449651886514277426391520865108608665, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (1942986401, 1), (9118155664287206640190709, 1)], hprime := hprime_1880, heq := rfl },
  { C := 125067215, D := 65691648, P := 121284490177, Q := 115453900800, lo := 24703588, hi := 49407173, k := 614028789745, N0 := 230089875802415173232202699493517834255, pe := [(5, 1), (7, 1), (41, 1), (547, 1), (293128659718088749189054901290559, 1)], hprime := hprime_1881, heq := rfl },
  { C := 125067215, D := 65691648, P := 12597412483, Q := 11991813120, lo := 2472316, hi := 4944629, k := 637266598675, N0 := 2482274658549896160204908466437055725, pe := [(5, 2), (7, 1), (53, 1), (22441, 1), (464033, 1), (614399767, 1), (41830571732249, 1)], hprime := hprime_1882, heq := rfl },
  { C := 125067215, D := 65691648, P := 179700067147, Q := 171061289280, lo := 2477843, hi := 4955683, k := 9070227581275, N0 := 505107261676045744639110039028872681125, pe := [(5, 3), (7, 1), (23, 1), (331, 1), (12373, 1), (6128366310374705853092277743, 1)], hprime := hprime_1883, heq := rfl },
  { C := 125067215, D := 65691648, P := 124485692687, Q := 118501252800, lo := 2478647, hi := 4957292, k := 6281284272095, N0 := 242396315330067769120122888996074831905, pe := [(5, 1), (7, 1), (6925609009430507689146368257030709483, 1)], hprime := hprime_1884, heq := rfl },
  { C := 125067215, D := 65691648, P := 179689838221, Q := 171051552000, lo := 2481163, hi := 4962324, k := 9057574367485, N0 := 505049759390812069915654763896660512515, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (36905353262024995974837761336986519, 1)], hprime := hprime_1885, heq := rfl },
  { C := 125067215, D := 65691648, P := 179683018937, Q := 171045060480, lo := 2483382, hi := 4966761, k := 9049138891625, N0 := 505011426352470829094492273618681754775, pe := [(5, 2), (7, 1), (23, 1), (1237, 1), (101429811927769715168332978226963, 1)], hprime := hprime_1886, heq := rfl },
  { C := 125067215, D := 65691648, P := 179669380369, Q := 171032077440, lo := 2487832, hi := 4975660, k := 9032267939905, N0 := 504934764640143249038905756607114690495, pe := [(5, 1), (7, 1), (23, 1), (3709517503, 1), (32492980633, 1), (5203941623762741, 1)], hprime := hprime_1887, heq := rfl },
  { C := 125067215, D := 65691648, P := 85759112839, Q := 81636387840, lo := 2491842, hi := 4983682, k := 4304309047255, N0 := 115039687101637259747642880485219119145, pe := [(5, 1), (7, 1), (173629139141954869, 1), (18930279900867770263, 1)], hprime := hprime_1888, heq := rfl },
  { C := 125067215, D := 65691648, P := 124465150211, Q := 118481697600, lo := 2492670, hi := 4985338, k := 6244916857235, N0 := 242316321496784739757417579880391046765, pe := [(5, 1), (7, 1), (63545093, 1), (231760736737, 1), (470102694854761219, 1)], hprime := hprime_1889, heq := rfl },
  { C := 125067215, D := 65691648, P := 65797912043, Q := 62634788160, lo := 2493166, hi := 4986329, k := 3300689605115, N0 := 67719127998865265141606943945960558085, pe := [(5, 1), (7, 1), (41, 1), (47191029964366038426206929579066591, 1)], hprime := hprime_1890, heq := rfl },
  { C := 125067215, D := 65691648, P := 179652332159, Q := 171015848640, lo := 2493417, hi := 4986832, k := 9011179250255, N0 := 504838945682899214444557229488387956145, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8831, 1), (502393, 1), (23478233, 1), (8738137536685859, 1)], hprime := hprime_1891, heq := rfl },
  { C := 125067215, D := 65691648, P := 179642103233, Q := 171006111360, lo := 2496781, hi := 4993559, k := 8998526036465, N0 := 504781458672907695274686576761542366735, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (521908957, 1), (25563181626647087859249713, 1)], hprime := hprime_1892, heq := rfl },
  { C := 125067215, D := 65691648, P := 85755667937, Q := 81633108480, lo := 2496862, hi := 4993722, k := 4295482564625, N0 := 115030445017497685618974820909615521775, pe := [(5, 2), (7, 1), (379, 1), (10216624927, 1), (169757156279686693127341, 1)], hprime := hprime_1893, heq := rfl },
  { C := 125067215, D := 65691648, P := 124454878973, Q := 118471920000, lo := 2499743, hi := 4999484, k := 6226733149805, N0 := 242276329530767254969578862732089250195, pe := [(5, 1), (7, 1), (29, 1), (89, 1), (4741463, 1), (565643200253975307490644859, 1)], hprime := hprime_1894, heq := rfl },
  { C := 125067215, D := 65691648, P := 179631874307, Q := 170996374080, lo := 2500155, hi := 5000306, k := 8985872822675, N0 := 504723974936182352294869771692989615725, pe := [(5, 2), (7, 1), (17, 1), (23, 2), (59, 1), (71, 1), (186553718515499, 1), (410390238464989, 1)], hprime := hprime_1895, heq := rfl },
  { C := 125067215, D := 65691648, P := 12818841241, Q := 12202597008, lo := 2500606, hi := 5001208, k := 641131764553, N0 := 2570305050830044487499299040023389367, pe := [(7, 1), (17, 1), (23, 1), (41315869346963, 1), (22729661959469217757, 1)], hprime := hprime_1896, heq := rfl },
  { C := 125067215, D := 65691648, P := 42872329001, Q := 40811299200, lo := 25030058, hi := 50060114, k := 214219360985, N0 := 28750217140809690348114404601972127015, pe := [(5, 1), (7, 1), (577, 1), (8419, 1), (88381973, 1), (14482572571, 1), (132107464201, 1)], hprime := hprime_1897, heq := rfl },
  { C := 125067215, D := 65691648, P := 179621645381, Q := 170986636800, lo := 2503538, hi := 5007072, k := 8973219608885, N0 := 504666494472723185505106814282729703115, pe := [(5, 1), (7, 1), (23, 1), (626914899966115758391437036376061743, 1)], hprime := hprime_1898, heq := rfl },
  { C := 125067215, D := 65691648, P := 179618235739, Q := 170983391040, lo := 2504667, hi := 5009332, k := 8969001870955, N0 := 504647335045629280172975572403374807445, pe := [(5, 1), (7, 1), (23, 1), (479, 1), (659, 1), (1985963104202179943661849094709, 1)], hprime := hprime_1899, heq := rfl },
  { C := 125067215, D := 65691648, P := 85748778133, Q := 81626549760, lo := 2506965, hi := 5013926, k := 4277829599365, N0 := 115011961963002214739389583171564371835, pe := [(5, 1), (7, 2), (181, 1), (22699, 1), (3187277, 1), (291013147, 1), (123185391971303, 1)], hprime := hprime_1900, heq := rfl },
  { C := 125067215, D := 65691648, P := 65790979927, Q := 62628189120, lo := 2510537, hi := 5021070, k := 3277506146215, N0 := 67704859512552096827187684306899767385, pe := [(5, 1), (7, 2), (19, 1), (37, 1), (2027, 1), (395581, 1), (490240581995719039023893, 1)], hprime := hprime_1901, heq := rfl },
  { C := 125067215, D := 65691648, P := 124434336497, Q := 118452364800, lo := 2514014, hi := 5028025, k := 6190365734945, N0 := 242196355499980345180929303254565849055, pe := [(5, 1), (7, 1), (23857, 1), (18329937869597, 1), (15824235439429287337, 1)], hprime := hprime_1902, heq := rfl },
  { C := 125067215, D := 65691648, P := 179587548961, Q := 170954179200, lo := 2514883, hi := 5029763, k := 8931042229585, N0 := 504474916568115013134063633780644938415, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (12841, 1), (1271363363119, 1), (152933080720248607, 1)], hprime := hprime_1903, heq := rfl },
  { C := 125067215, D := 65691648, P := 50549799089, Q := 48119702400, lo := 2515788, hi := 5031573, k := 2512980343265, N0 := 39969249941368299820215942356596360735, pe := [(5, 1), (7, 1), (613, 1), (33413, 1), (1549477, 1), (88591427, 1), (406167507218771, 1)], hprime := hprime_1904, heq := rfl },
  { C := 125067215, D := 65691648, P := 179580729677, Q := 170947687680, lo := 2517165, hi := 5034327, k := 8922606753725, N0 := 504436605351548280246593461224618436675, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (1471, 1), (4484091190511806489118431652903, 1)], hprime := hprime_1905, heq := rfl },
  { C := 125067215, D := 65691648, P := 179570500751, Q := 170937950400, lo := 2520596, hi := 5041190, k := 8909953539935, N0 := 504379141254419994407099742105822716065, pe := [(5, 1), (7, 1), (23, 1), (319967, 1), (348307, 1), (5622038890062986313662657, 1)], hprime := hprime_1906, heq := rfl },
  { C := 125067215, D := 65691648, P := 173061494173, Q := 164741794560, lo := 25217903, hi := 50435804, k := 858291831565, N0 := 468476567877855388879506673408062651635, pe := [(5, 1), (7, 1), (23, 1), (31139, 1), (9743062187, 1), (1918191035248099397399, 1)], hprime := hprime_1907, heq := rfl },
  { C := 125067215, D := 65691648, P := 179556862183, Q := 170924967360, lo := 2525186, hi := 5050370, k := 8893082588215, N0 := 504302527549996331805636324082550614985, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (13328995045592608214765067373663291, 1)], hprime := hprime_1908, heq := rfl },
  { C := 125067215, D := 65691648, P := 124417217767, Q := 118436068800, lo := 2526035, hi := 5052066, k := 6160059555895, N0 := 242129720558929092362360839153840988105, pe := [(5, 1), (7, 1), (119237, 1), (58018836568929129707428024894919, 1)], hprime := hprime_1909, heq := rfl },
  { C := 125067215, D := 65691648, P := 179550042899, Q := 170918475840, lo := 2527488, hi := 5054973, k := 8884647112355, N0 := 504264222879961951298273846843109790045, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (36343, 1), (25339444729, 1), (23455592625652567763, 1)], hprime := hprime_1910, heq := rfl },
  { C := 125067215, D := 65691648, P := 11147856253, Q := 10611941760, lo := 2532179, hi := 5064354, k := 550605795565, N0 := 1943881782562765697790539787509583635, pe := [(5, 1), (7, 1), (113, 1), (547, 1), (530983, 1), (920849, 1), (1817197, 1), (1011265023649, 1)], hprime := hprime_1911, heq := rfl },
  { C := 125067215, D := 65691648, P := 124406946529, Q := 118426291200, lo := 2533304, hi := 5066605, k := 6141875848465, N0 := 242089743994853033909898816168552823535, pe := [(5, 1), (7, 1), (31, 1), (2741, 1), (299446603, 1), (271843045330644458083277, 1)], hprime := hprime_1912, heq := rfl },
  { C := 125067215, D := 65691648, P := 10368798607, Q := 9870336000, lo := 2534619, hi := 5069235, k := 511634086495, N0 := 1681682512352746549904883362895193505, pe := [(5, 1), (7, 1), (17, 1), (263, 1), (3467, 1), (3099684218303879191652274599, 1)], hprime := hprime_1913, heq := rfl },
  { C := 125067215, D := 65691648, P := 668287003, Q := 636160000, lo := 25347076, hi := 50694148, k := 3297453355, N0 := 6985749449066815411322562129746645, pe := [(5, 1), (7, 1), (71, 1), (1049, 1), (2679853937377099742908379593, 1)], hprime := hprime_1914, heq := rfl },
  { C := 125067215, D := 65691648, P := 124403522783, Q := 118423032000, lo := 2535737, hi := 5071471, k := 6135814612655, N0 := 242076419206920129965524651085981227345, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (688637, 1), (166029529, 1), (108217362547548362881, 1)], hprime := hprime_1915, heq := rfl },
  { C := 125067215, D := 65691648, P := 65780581753, Q := 62618290560, lo := 2537059, hi := 5074115, k := 3242730957865, N0 := 67683459601864294565948978953129317335, pe := [(5, 1), (7, 1), (67, 1), (615103, 1), (606035459, 1), (77427247698195553259, 1)], hprime := hprime_1916, heq := rfl },
  { C := 125067215, D := 65691648, P := 121274218939, Q := 115444123200, lo := 25455324, hi := 50910645, k := 595845082315, N0 := 230050905865225193127574616448049189685, pe := [(5, 1), (7, 1), (6572883024720719803644989041372833991, 1)], hprime := hprime_1917, heq := rfl },
  { C := 125067215, D := 65691648, P := 124386404053, Q := 118406736000, lo := 2547973, hi := 5095943, k := 6105508433605, N0 := 242009800767948976792002645017056686395, pe := [(5, 1), (7, 1), (109, 1), (30328553, 1), (2091638954920341238308205061, 1)], hprime := hprime_1918, heq := rfl },
  { C := 125067215, D := 65691648, P := 179478440417, Q := 170850314880, lo := 2551920, hi := 5103838, k := 8796074615825, N0 := 503862111677243350404079414659838958575, pe := [(5, 2), (7, 1), (23, 1), (7129219, 1), (17559165083294689200280425677, 1)], hprime := hprime_1919, heq := rfl },
  { C := 125067215, D := 65691648, P := 1293519127, Q := 1231335360, lo := 2555111, hi := 5110219, k := 63315025255, N0 := 26171754508878632645038171533435545, pe := [(5, 1), (23, 1), (4884227, 1), (46594982991218258185393729, 1)], hprime := hprime_1920, heq := rfl },
  { C := 125067215, D := 65691648, P := 179464801849, Q := 170837331840, lo := 2556630, hi := 5113257, k := 8779203664105, N0 := 503785537252013802083262168536080918295, pe := [(5, 1), (7, 1), (23, 1), (3259, 1), (1429741, 1), (134309917800503060330497301, 1)], hprime := hprime_1921, heq := rfl },
  { C := 125067215, D := 65691648, P := 84095225173, Q := 80052456960, lo := 255789965, hi := 511579928, k := 41117936965, N0 := 110618976382688889712919817336375874235, pe := [(5, 1), (7, 1), (127, 1), (263, 1), (487469, 1), (194113222356184772164091509, 1)], hprime := hprime_1922, heq := rfl },
  { C := 125067215, D := 65691648, P := 84239911057, Q := 80190190080, lo := 25582513, hi := 51165023, k := 411830207425, N0 := 110999947760211465468533509110521510975, pe := [(5, 2), (7, 1), (13, 1), (19, 1), (7907, 1), (602157583, 1), (539344027450946335411, 1)], hprime := hprime_1923, heq := rfl },
  { C := 125067215, D := 65691648, P := 179454572923, Q := 170827594560, lo := 2560174, hi := 5120346, k := 8766550450315, N0 := 503728110251902179731045389544604032885, pe := [(5, 1), (7, 1), (23, 1), (229, 1), (773, 1), (14530141, 1), (4118033383, 1), (59077980188107, 1)], hprime := hprime_1924, heq := rfl },
  { C := 125067215, D := 65691648, P := 7814825461, Q := 7439140800, lo := 2561308, hi := 5122613, k := 381593715685, N0 := 955269019445787844346425877419916315, pe := [(5, 1), (7, 1), (13, 1), (197, 1), (2744629, 1), (3882973464095999813127461, 1)], hprime := hprime_1925, heq := rfl },
  { C := 125067215, D := 65691648, P := 50539316291, Q := 48109723200, lo := 2561997, hi := 5123990, k := 2467144167635, N0 := 39952674074551314027174000249560600365, pe := [(5, 1), (7, 1), (47, 1), (223, 1), (566233, 1), (3004134097, 1), (64026622993422919, 1)], hprime := hprime_1926, heq := rfl },
  { C := 125067215, D := 65691648, P := 124365861577, Q := 118387180800, lo := 2562818, hi := 5125632, k := 6069141018745, N0 := 241929870742708999390143640291000805255, pe := [(5, 1), (7, 1), (1181, 1), (3898091, 1), (1501480091106750023981739283, 1)], hprime := hprime_1927, heq := rfl },
  { C := 125067215, D := 65691648, P := 12685527997, Q := 12075687792, lo := 256282529, hi := 512565054, k := 6190604077, N0 := 2517120786623938416282222630063235283, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (29666585579029764355630990253789, 1)], hprime := hprime_1928, heq := rfl },
  { C := 125067215, D := 65691648, P := 65770183579, Q := 62608392000, lo := 2564156, hi := 5128309, k := 3207955769515, N0 := 67662063073714832557178494525143750485, pe := [(5, 1), (7, 1), (23, 1), (1553, 1), (54122506288141831324008026560609, 1)], hprime := hprime_1929, heq := rfl },
  { C := 125067215, D := 65691648, P := 124362437831, Q := 118383921600, lo := 2565309, hi := 5130615, k := 6063079782935, N0 := 241916550355330788684448530683575961065, pe := [(5, 1), (7, 1), (173, 1), (2383, 1), (13967, 1), (3175973, 1), (377961406383728639011, 1)], hprime := hprime_1930, heq := rfl },
  { C := 125067215, D := 65691648, P := 179437524713, Q := 170811365760, lo := 2566104, hi := 5132205, k := 8745461760665, N0 := 503632405858974311788581530466126642535, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (48895639229, 1), (73960792327007334535411, 1)], hprime := hprime_1931, heq := rfl },
  { C := 125067215, D := 65691648, P := 179434115071, Q := 170808120000, lo := 2567293, hi := 5134584, k := 8741244022735, N0 := 503613266071477463596773374536528777265, pe := [(5, 1), (7, 1), (23, 1), (701, 1), (528370833949529, 1), (1689057470515348937, 1)], hprime := hprime_1932, heq := rfl },
  { C := 125067215, D := 65691648, P := 124355590339, Q := 118377403200, lo := 2570307, hi := 5140611, k := 6050957311315, N0 := 241889910680713040582728075337512960685, pe := [(5, 1), (7, 1), (29, 1), (11126616696518153, 1), (21418476922211129443, 1)], hprime := hprime_1933, heq := rfl },
  { C := 125067215, D := 65691648, P := 121270795193, Q := 115440864000, lo := 25716204, hi := 51432404, k := 589783846505, N0 := 230037916619587648632478431345417433495, pe := [(5, 1), (7, 1), (23, 1), (1061, 1), (107171, 1), (2513106412532223088964897989, 1)], hprime := hprime_1934, heq := rfl },
  { C := 125067215, D := 65691648, P := 10366539671, Q := 9868185600, lo := 2573325, hi := 5146647, k := 503828751335, N0 := 1680949842884588882663256656195312665, pe := [(5, 1), (7, 2), (13, 2), (521, 1), (77922744913353621170737567333, 1)], hprime := hprime_1935, heq := rfl },
  { C := 125067215, D := 65691648, P := 179413657219, Q := 170788645440, lo := 2574454, hi := 5148905, k := 8715937595155, N0 := 503498434984117452222716750161624875245, pe := [(5, 1), (7, 1), (23, 1), (827, 1), (3301, 1), (234683, 1), (4103689, 1), (169398253, 1), (1404385097, 1)], hprime := hprime_1936, heq := rfl },
  { C := 125067215, D := 65691648, P := 85703994407, Q := 81583918080, lo := 2574717, hi := 5149431, k := 4163085325175, N0 := 114891858306751168798989183801803353225, pe := [(5, 2), (7, 1), (47, 1), (197, 1), (1069, 1), (25160683, 1), (2636252410604657700379, 1)], hprime := hprime_1937, heq := rfl },
  { C := 125067215, D := 65691648, P := 10394346527, Q := 9894655680, lo := 2578600, hi := 5157197, k := 504146708975, N0 := 1689979782330837070532483303586641425, pe := [(5, 2), (7, 1), (13, 1), (107, 1), (10937, 1), (634772521270589427060138553, 1)], hprime := hprime_1938, heq := rfl },
  { C := 125067215, D := 65691648, P := 179396609009, Q := 170772416640, lo := 2580453, hi := 5160903, k := 8694848905505, N0 := 503402752412964092213945208805099740895, pe := [(5, 1), (7, 1), (23, 2), (37, 1), (47, 1), (6889277167, 1), (2269439606249315530561, 1)], hprime := hprime_1939, heq := rfl },
  { C := 125067215, D := 65691648, P := 179393199367, Q := 170769170880, lo := 2581656, hi := 5163309, k := 8690631167575, N0 := 503383616989822145608875516419892326825, pe := [(5, 2), (7, 1), (23, 1), (97, 1), (1289322192456482411753539134071569, 1)], hprime := hprime_1940, heq := rfl },
  { C := 125067215, D := 65691648, P := 173044445963, Q := 164725565760, lo := 25850582, hi := 51701160, k := 837203141915, N0 := 468384273137194385576467458384625261285, pe := [(5, 1), (7, 1), (23, 2), (733, 1), (1049, 1), (10711, 1), (19181, 1), (160139275941554152577, 1)], hprime := hprime_1941, heq := rfl },
  { C := 125067215, D := 65691648, P := 6702645683, Q := 6380424960, lo := 25856212, hi := 51712421, k := 32420885315, N0 := 702715445576284707113670705708829885, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (1453, 1), (55943403872826067533729557021, 1)], hprime := hprime_1942, heq := rfl },
  { C := 125067215, D := 65691648, P := 179365922231, Q := 170743204800, lo := 2591325, hi := 5182646, k := 8656889264135, N0 := 503230546697751277528533367971404367865, pe := [(5, 1), (7, 1), (23, 1), (625131113910250034196935860834042693, 1)], hprime := hprime_1943, heq := rfl },
  { C := 125067215, D := 65691648, P := 10365410203, Q := 9867110400, lo := 2593131, hi := 5186259, k := 499926083755, N0 := 1680583568014832750634417616305084245, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (21122399, 1), (5201964563903796593068789, 1)], hprime := hprime_1944, heq := rfl },
  { C := 125067215, D := 65691648, P := 14924747963, Q := 14207265600, lo := 2594781, hi := 5189560, k := 719366084555, N0 := 3484184442510674711478734608488507445, pe := [(5, 1), (23, 1), (661, 1), (45835485660865285949861666887963, 1)], hprime := hprime_1945, heq := rfl },
  { C := 125067215, D := 65691648, P := 6716733857, Q := 6393838080, lo := 2595535, hi := 5191067, k := 323649513425, N0 := 705672845362799766377622829524604975, pe := [(5, 2), (7, 1), (23, 2), (1559, 1), (4889490087092325269112437687, 1)], hprime := hprime_1946, heq := rfl },
  { C := 125067215, D := 65691648, P := 124321352879, Q := 118344811200, lo := 2595599, hi := 5191195, k := 5990344953215, N0 := 241756734310397766267521075982931718785, pe := [(5, 1), (7, 1), (419, 1), (5431, 1), (6595607, 1), (200024663, 1), (2300797478563999, 1)], hprime := hprime_1947, heq := rfl },
  { C := 125067215, D := 65691648, P := 173041036321, Q := 164722320000, lo := 25980962, hi := 51961920, k := 832985403985, N0 := 468365815280150910312544231266035396015, pe := [(5, 1), (7, 1), (23, 1), (75167, 1), (1414211, 1), (7366123, 1), (743034389439284573, 1)], hprime := hprime_1948, heq := rfl },
  { C := 125067215, D := 65691648, P := 179345464379, Q := 170723730240, lo := 2598625, hi := 5197248, k := 8631582836555, N0 := 503115759253940282021861379040404977845, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (13879, 1), (641696851, 1), (1047391763021989182703, 1)], hprime := hprime_1949, heq := rfl },
  { C := 125067215, D := 65691648, P := 85686769897, Q := 81567521280, lo := 2601781, hi := 5203558, k := 4118952912025, N0 := 114845681299563619488175328318466710375, pe := [(5, 3), (7, 1), (3217, 1), (96167, 1), (151157, 1), (2806733786053542561703, 1)], hprime := hprime_1950, heq := rfl },
  { C := 125067215, D := 65691648, P := 124311081641, Q := 118335033600, lo := 2603287, hi := 5206571, k := 5972161245785, N0 := 241716788550204560485812441323670818215, pe := [(5, 1), (7, 1), (983, 1), (7025629662845649193018818233503003, 1)], hprime := hprime_1951, heq := rfl },
  { C := 125067215, D := 65691648, P := 124304234149, Q := 118328515200, lo := 2608438, hi := 5216874, k := 5960038774165, N0 := 241690159876973545480789624665474697835, pe := [(5, 1), (7, 1), (47513, 1), (498739, 1), (1095623887, 1), (265976734256905109, 1)], hprime := hprime_1952, heq := rfl },
  { C := 125067215, D := 65691648, P := 33821598271, Q := 32195681280, lo := 2609599, hi := 5219196, k := 1620929113615, N0 := 17892679305229585136051401541404889585, pe := [(5, 1), (7, 1), (59, 1), (6728496734629, 1), (1287766953417275847821, 1)], hprime := hprime_1953, heq := rfl },
  { C := 125067215, D := 65691648, P := 50528833493, Q := 48099744000, lo := 2609955, hi := 5219906, k := 2421307992005, N0 := 39936101645581539624400063177278887995, pe := [(5, 1), (7, 1), (127, 1), (487, 1), (613, 1), (315349, 1), (277068167, 1), (344450150066767, 1)], hprime := hprime_1954, heq := rfl },
  { C := 125067215, D := 65691648, P := 6712187641, Q := 6389510400, lo := 2612250, hi := 5224496, k := 321360988585, N0 := 704717898697029210310819239193507415, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (2309, 1), (21563, 1), (251608361, 1), (5375487852930313, 1)], hprime := hprime_1955, heq := rfl },
  { C := 125067215, D := 65691648, P := 179301139033, Q := 170681535360, lo := 2614592, hi := 5229181, k := 8576752243465, N0 := 502867098042168987254255423667591359735, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (12889, 1), (126832507, 1), (421532039, 1), (13530135573973, 1)], hprime := hprime_1956, heq := rfl },
  { C := 125067215, D := 65691648, P := 85676435191, Q := 81557683200, lo := 2618299, hi := 5236595, k := 4092473464135, N0 := 114817979550385799412690540681088903865, pe := [(5, 1), (7, 2), (937, 1), (33768883, 1), (1228478789899, 1), (12056461594813, 1)], hprime := hprime_1957, heq := rfl },
  { C := 125067215, D := 65691648, P := 179290910107, Q := 170671798080, lo := 2618306, hi := 5236608, k := 8564099029675, N0 := 502809723414316183942900207208799888725, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (571, 1), (877, 1), (4706805059660921809536344759, 1)], hprime := hprime_1958, heq := rfl },
  { C := 125067215, D := 65691648, P := 85672990289, Q := 81554403840, lo := 2623853, hi := 5247703, k := 4083646981505, N0 := 114808746376515644306029532410733664895, pe := [(5, 1), (7, 1), (13, 1), (877, 1), (287715980744836027681856309373197, 1)], hprime := hprime_1959, heq := rfl },
  { C := 125067215, D := 65691648, P := 20452370833, Q := 19469157120, lo := 2630155, hi := 5260306, k := 972536927425, N0 := 6542962638043618840710775302433286975, pe := [(5, 2), (7, 1), (19, 1), (3673, 1), (787981, 1), (679901683602928757714351, 1)], hprime := hprime_1960, heq := rfl },
  { C := 125067215, D := 65691648, P := 179249994403, Q := 170632848960, lo := 2633270, hi := 5266538, k := 8513486174515, N0 := 502580257635566732598017817956562388685, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (101, 1), (15725639, 1), (2458983767771, 1), (3016118060981, 1)], hprime := hprime_1961, heq := rfl },
  { C := 125067215, D := 65691648, P := 179239765477, Q := 170623111680, lo := 2637039, hi := 5274076, k := 8500832960725, N0 := 502522899374044810236931839789235109675, pe := [(5, 2), (7, 1), (23, 2), (641, 1), (8468453488596037538175722762869, 1)], hprime := hprime_1962, heq := rfl },
  { C := 125067215, D := 65691648, P := 24074165201, Q := 22916839680, lo := 2650611, hi := 5301220, k := 1135923000065, N0 := 9065454756831323114416921666544635135, pe := [(5, 1), (7, 1), (43, 1), (742646159, 1), (8110939382049657966597553, 1)], hprime := hprime_1963, heq := rfl },
  { C := 125067215, D := 65691648, P := 10362021799, Q := 9863884800, lo := 2654449, hi := 5308895, k := 488218081015, N0 := 1679484982862855160915797750473246985, pe := [(5, 1), (7, 1), (311, 1), (190031, 1), (24203456389867, 1), (33546394330993, 1)], hprime := hprime_1964, heq := rfl },
  { C := 125067215, D := 65691648, P := 43227386623, Q := 41149301760, lo := 2654508, hi := 5309013, k := 2036660536015, N0 := 29228402717285478219360677831522811185, pe := [(5, 1), (7, 2), (5195657378553241, 1), (22961406851064427093, 1)], hprime := hprime_1965, heq := rfl },
  { C := 125067215, D := 65691648, P := 124242606721, Q := 118269849600, lo := 2655760, hi := 5311518, k := 5850936529585, N0 := 241450567826214809015770106868910894415, pe := [(5, 1), (7, 1), (1483, 1), (2144011979, 1), (59830083851, 1), (36263708636167, 1)], hprime := hprime_1966, heq := rfl },
  { C := 125067215, D := 65691648, P := 179188620847, Q := 170574425280, lo := 2656054, hi := 5312105, k := 8437566891775, N0 := 502236157165427841282309663826991290625, pe := [(5, 5), (7, 1), (23, 1), (8861, 1), (12589, 1), (8948662060217705092739077, 1)], hprime := hprime_1967, heq := rfl },
  { C := 125067215, D := 65691648, P := 85652320877, Q := 81534727680, lo := 2657686, hi := 5315369, k := 4030688085725, N0 := 114753355129780455310319652680694544675, pe := [(5, 2), (7, 2), (23, 1), (7669, 1), (110573, 1), (6089652859, 1), (788716816334407, 1)], hprime := hprime_1968, heq := rfl },
  { C := 125067215, D := 65691648, P := 179171572637, Q := 170558196480, lo := 2662456, hi := 5324909, k := 8416478202125, N0 := 502140594614034274908845869941203564275, pe := [(5, 2), (7, 1), (23, 1), (16758491027, 1), (18652277587, 1), (399110052424339, 1)], hprime := hprime_1969, heq := rfl },
  { C := 125067215, D := 65691648, P := 6471675053, Q := 6160560000, lo := 2673546, hi := 5347089, k := 302742072605, N0 := 655119499746225535770202346653127395, pe := [(5, 1), (7, 3), (19, 1), (31, 1), (89, 1), (558715723, 1), (13042480843435331191, 1)], hprime := hprime_1970, heq := rfl },
  { C := 125067215, D := 65691648, P := 173020578469, Q := 164702845440, lo := 26791837, hi := 53583670, k := 807678976405, N0 := 468255075775511136505797179757179493995, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (227, 1), (77868097, 1), (59538174737, 1), (6996463734107, 1)], hprime := hprime_1971, heq := rfl },
  { C := 125067215, D := 65691648, P := 179127247291, Q := 170516001600, lo := 2679252, hi := 5358500, k := 8361647609035, N0 := 501892174532871292808540025395962374965, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (413111, 1), (34311825551, 1), (2314996605535409507, 1)], hprime := hprime_1972, heq := rfl },
  { C := 125067215, D := 65691648, P := 124211793007, Q := 118240516800, lo := 2680090, hi := 5360176, k := 5796385407295, N0 := 241330816356451709824885784656489856705, pe := [(5, 1), (7, 1), (113, 1), (236107, 1), (258438630573370457956711493393, 1)], hprime := hprime_1973, heq := rfl },
  { C := 125067215, D := 65691648, P := 10360327597, Q := 9862272000, lo := 2686224, hi := 5372445, k := 482364079645, N0 := 1678935824981592444638430022841680355, pe := [(5, 1), (7, 1), (89, 1), (206251, 1), (2613244122342372836261756027, 1)], hprime := hprime_1974, heq := rfl },
  { C := 125067215, D := 65691648, P := 33814482803, Q := 32188907520, lo := 2687215, hi := 5374427, k := 1573780182275, N0 := 17885151290664023855193053355076496125, pe := [(5, 3), (7, 1), (69095651, 1), (2014046634557, 1), (146880563469281, 1)], hprime := hprime_1975, heq := rfl },
  { C := 125067215, D := 65691648, P := 124198098023, Q := 118227480000, lo := 2691050, hi := 5382097, k := 5772140464055, N0 := 241277603015536612201630706091565135945, pe := [(5, 1), (7, 1), (6893645800443903205760877316901861027, 1)], hprime := hprime_1976, heq := rfl },
  { C := 125067215, D := 65691648, P := 7811384171, Q := 7435864800, lo := 2695236, hi := 5390470, k := 362472327035, N0 := 954427873014284635027837785611384965, pe := [(5, 1), (7, 1), (13, 1), (62225299, 1), (33710463600254805128954177, 1)], hprime := hprime_1977, heq := rfl },
  { C := 125067215, D := 65691648, P := 124191250531, Q := 118220961600, lo := 2696565, hi := 5393127, k := 5760017992435, N0 := 241250998545356410009342694546676151565, pe := [(5, 1), (7, 1), (61, 1), (112998125782368341924750676602658619, 1)], hprime := hprime_1978, heq := rfl },
  { C := 125067215, D := 65691648, P := 179069283377, Q := 170460823680, lo := 2701551, hi := 5403098, k := 8289946064225, N0 := 501567410246199821087870886693559446175, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (653, 1), (17113391, 1), (87553993, 1), (2403047437474081, 1)], hprime := hprime_1979, heq := rfl },
  { C := 125067215, D := 65691648, P := 85624761661, Q := 81508492800, lo := 2704205, hi := 5408406, k := 3960076224685, N0 := 114679520924762181034056266086221887315, pe := [(5, 1), (7, 1), (4027, 1), (66551475589, 1), (12225834342427997642503, 1)], hprime := hprime_1980, heq := rfl },
  { C := 125067215, D := 65691648, P := 179059054451, Q := 170451086400, lo := 2705526, hi := 5411049, k := 8277292850435, N0 := 501510109812380344751069550489405645565, pe := [(5, 1), (7, 1), (23, 1), (622993925232770614597601926073795833, 1)], hprime := hprime_1981, heq := rfl },
  { C := 125067215, D := 65691648, P := 179045415883, Q := 170438103360, lo := 2710845, hi := 5421687, k := 8260421898715, N0 := 501433714325701761486529309685656104485, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (1005852013, 1), (2188250948932738520187263, 1)], hprime := hprime_1982, heq := rfl },
  { C := 125067215, D := 65691648, P := 50507867897, Q := 48079785600, lo := 2711532, hi := 5423061, k := 2329635640745, N0 := 39902967101183624989656204136977607255, pe := [(5, 1), (7, 2), (1910776730555201, 1), (85237197454720468699, 1)], hprime := hprime_1983, heq := rfl },
  { C := 125067215, D := 65691648, P := 179038596599, Q := 170431611840, lo := 2713513, hi := 5427023, k := 8251986422855, N0 := 501395518764539920647628421055976559545, pe := [(5, 1), (7, 1), (23, 1), (6528811, 1), (17742653, 1), (5376899414576105491643, 1)], hprime := hprime_1984, heq := rfl },
  { C := 125067215, D := 65691648, P := 124167284309, Q := 118198147200, lo := 2716051, hi := 5432099, k := 5717589341765, N0 := 241157894451181772087867174761824930235, pe := [(5, 1), (7, 1), (6890225555748050631081919278909283721, 1)], hprime := hprime_1985, heq := rfl },
  { C := 125067215, D := 65691648, P := 173010349543, Q := 164693108160, lo := 27216632, hi := 54433261, k := 795025762615, N0 := 468199710933090513887504425490190800585, pe := [(5, 1), (7, 1), (23, 1), (443, 1), (481038817373, 1), (2729300856580649964923, 1)], hprime := hprime_1986, heq := rfl },
  { C := 125067215, D := 65691648, P := 7810695913, Q := 7435209600, lo := 2723736, hi := 5447469, k := 358648049305, N0 := 954259688187019727912118595057422695, pe := [(5, 1), (7, 2), (13, 1), (557, 1), (6113, 1), (70459, 1), (641579, 1), (2352887, 1), (827293981, 1)], hprime := hprime_1987, heq := rfl },
  { C := 125067215, D := 65691648, P := 179004500179, Q := 170399154240, lo := 2726934, hi := 5453865, k := 8209809043555, N0 := 501204562780505224386816295629531090845, pe := [(5, 1), (7, 1), (23, 2), (1597, 1), (2633, 1), (951781, 1), (6763920484337106340583, 1)], hprime := hprime_1988, heq := rfl },
  { C := 125067215, D := 65691648, P := 28006557857, Q := 26660188800, lo := 2728781, hi := 5457559, k := 1283614926545, N0 := 12268927148346856042725708693346097455, pe := [(5, 1), (7, 1), (17, 1), (1453, 1), (33156940087, 1), (428005710156629933599, 1)], hprime := hprime_1989, heq := rfl },
  { C := 125067215, D := 65691648, P := 10358068661, Q := 9860121600, lo := 2729811, hi := 5459618, k := 474558744485, N0 := 1678203754156661793316546450738919515, pe := [(5, 1), (7, 1), (235007, 1), (204030853081781976502407703447, 1)], hprime := hprime_1990, heq := rfl },
  { C := 125067215, D := 65691648, P := 24070522843, Q := 22913372160, lo := 2733559, hi := 5467116, k := 1101287547115, N0 := 9062711701581754202319682297324216085, pe := [(5, 1), (7, 1), (43, 1), (6648234041, 1), (905764645581346610764637, 1)], hprime := hprime_1991, heq := rfl },
  { C := 125067215, D := 65691648, P := 178984042327, Q := 170379679680, lo := 2735053, hi := 5470103, k := 8184502615975, N0 := 501090006647504012977282874551225614425, pe := [(5, 2), (7, 1), (23, 1), (6841, 1), (73617623, 1), (20182796017, 1), (12248055480047, 1)], hprime := hprime_1992, heq := rfl },
  { C := 125067215, D := 65691648, P := 178956765191, Q := 170353713600, lo := 2745957, hi := 5491911, k := 8150760712535, N0 := 500937285503825271836017809653973751465, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (677, 1), (758137, 1), (41807396061369612069179053, 1)], hprime := hprime_1993, heq := rfl },
  { C := 125067215, D := 65691648, P := 85600647347, Q := 81485537280, lo := 2746291, hi := 5492579, k := 3898290846275, N0 := 114614935486585545152966227546289096125, pe := [(5, 3), (7, 1), (29, 1), (103, 1), (173, 1), (3764009, 1), (25343251, 1), (2657289414477163, 1)], hprime := hprime_1994, heq := rfl },
  { C := 125067215, D := 65691648, P := 20448672059, Q := 19465635840, lo := 2748398, hi := 5496793, k := 930527482955, N0 := 6540596179307539990142047749123435445, pe := [(5, 1), (7, 2), (127, 1), (353, 1), (647, 1), (4457, 1), (206502783918663461268289, 1)], hprime := hprime_1995, heq := rfl },
  { C := 125067215, D := 65691648, P := 178936307339, Q := 170334239040, lo := 2754194, hi := 5508385, k := 8125454284955, N0 := 500822759921308371533653633386401433445, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (94903, 1), (385619790384366399468335194199, 1)], hprime := hprime_1996, heq := rfl },
  { C := 125067215, D := 65691648, P := 12806282747, Q := 12190641792, lo := 2755197, hi := 5510391, k := 581318466827, N0 := 2565271217313335217418805042711372533, pe := [(7, 1), (17, 1), (23, 1), (806789, 1), (1161712126220294890144161281, 1)], hprime := hprime_1997, heq := rfl },
  { C := 125067215, D := 65691648, P := 178926078413, Q := 170324501760, lo := 2758332, hi := 5516661, k := 8112801071165, N0 := 500765502039949185667552316740054532035, pe := [(5, 1), (7, 1), (23, 2), (4201, 1), (6438104246747433315840560790569, 1)], hprime := hprime_1998, heq := rfl },
  { C := 125067215, D := 65691648, P := 13259101643, Q := 12621692160, lo := 2758346, hi := 5516690, k := 601186225115, N0 := 2749889959826170362761966473565058085, pe := [(5, 1), (7, 3), (17, 1), (8769137197, 1), (102621631643, 1), (104810909417, 1)], hprime := hprime_1999, heq := rfl }]
