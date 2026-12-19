-- fac_part_26.lean (t387): gap-table entries 10400..10799 (400 entries).
-- hprime_10400.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_10400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (10589, 1), (1061737, 1), (16953240713620057748939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP10589
  · exact FacP6.primeP1061737
  · exact FacP24.primeP16953240713620057748939

private theorem hprime_10401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (18863737, 1), (54554537, 1), (341546143, 1), (400790849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP8.primeP18863737
  · exact FacP9.primeP54554537
  · exact FacP10.primeP341546143
  · exact FacP10.primeP400790849

private theorem hprime_10402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (8443, 1), (17339300888737, 1), (44883358367203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8443
  · exact FacP17.primeP17339300888737
  · exact FacP17.primeP44883358367203

private theorem hprime_10403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (131, 1), (17324955451, 1), (23397392044781511899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP131
  · exact FacP13.primeP17324955451
  · exact FacP22.primeP23397392044781511899

private theorem hprime_10404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (131, 1), (397, 1), (3011, 1), (45979, 1), (4204151454068672269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP131
  · exact FacP0.primeP397
  · exact FacP0.primeP3011
  · exact FacP2.primeP45979
  · exact FacP21.primeP4204151454068672269

private theorem hprime_10405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (196708267502161, 1), (264962145216732149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP196708267502161
  · exact FacP21.primeP264962145216732149

private theorem hprime_10406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3237834884479434578421155456937959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3237834884479434578421155456937959

private theorem hprime_10407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (7582519480852350024950148391417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP7582519480852350024950148391417

private theorem hprime_10408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (17123074181, 1), (331118692133059827089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP13.primeP17123074181
  · exact FacP23.primeP331118692133059827089

private theorem hprime_10409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (257, 1), (2499895199, 1), (1106646974516752541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP257
  · exact FacP12.primeP2499895199
  · exact FacP21.primeP1106646974516752541

private theorem hprime_10410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (152423, 1), (1902611, 1), (11161979854936701589753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP152423
  · exact FacP6.primeP1902611
  · exact FacP24.primeP11161979854936701589753

private theorem hprime_10411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2089698737017555529026367070911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP28.primeP2089698737017555529026367070911

private theorem hprime_10412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (1783, 1), (542854229861, 1), (998555231327057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP1783
  · exact FacP15.primeP542854229861
  · exact FacP18.primeP998555231327057

private theorem hprime_10413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (14914050927561339708557065247027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP14914050927561339708557065247027

private theorem hprime_10414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14087, 1), (27910417, 1), (8230205973413912733991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14087
  · exact FacP8.primeP27910417
  · exact FacP24.primeP8230205973413912733991

private theorem hprime_10415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (985578976287771665611215178933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP985578976287771665611215178933

private theorem hprime_10416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19051, 1), (24068467, 1), (7055206048700231490077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19051
  · exact FacP8.primeP24068467
  · exact FacP24.primeP7055206048700231490077

private theorem hprime_10417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (5029695775259, 1), (877425548242696897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP16.primeP5029695775259
  · exact FacP21.primeP877425548242696897

private theorem hprime_10418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (462088001457509094587166151900987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP462088001457509094587166151900987

private theorem hprime_10419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38200834303, 1), (84668778494830541357963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP38200834303
  · exact FacP24.primeP84668778494830541357963

private theorem hprime_10420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 2), (53, 1), (8297, 1), (55952627669, 1), (1183424583825149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8297
  · exact FacP14.primeP55952627669
  · exact FacP19.primeP1183424583825149

private theorem hprime_10421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1187, 1), (24527799419, 1), (111069231646070940313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1187
  · exact FacP13.primeP24527799419
  · exact FacP23.primeP111069231646070940313

private theorem hprime_10422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (48463, 1), (119699, 1), (903147659, 1), (308362482536023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP48463
  · exact FacP3.primeP119699
  · exact FacP11.primeP903147659
  · exact FacP18.primeP308362482536023

private theorem hprime_10423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (491, 1), (169756255423, 1), (34419566240951399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP14.primeP169756255423
  · exact FacP20.primeP34419566240951399

private theorem hprime_10424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4129, 1), (4004677, 1), (11283445841, 1), (17328031097063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4129
  · exact FacP7.primeP4004677
  · exact FacP13.primeP11283445841
  · exact FacP17.primeP17328031097063

private theorem hprime_10425 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (8543, 1), (4280537, 1), (65037449789517712319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP8543
  · exact FacP7.primeP4280537
  · exact FacP22.primeP65037449789517712319

private theorem hprime_10426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (193, 1), (881507357743930135778294273717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP28.primeP881507357743930135778294273717

private theorem hprime_10427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (19609, 1), (108587, 1), (27908645959, 1), (155849756813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP1.primeP19609
  · exact FacP3.primeP108587
  · exact FacP13.primeP27908645959
  · exact FacP14.primeP155849756813

private theorem hprime_10428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10369, 1), (120871, 1), (741941, 1), (72536159, 1), (47916025669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10369
  · exact FacP3.primeP120871
  · exact FacP5.primeP741941
  · exact FacP9.primeP72536159
  · exact FacP14.primeP47916025669

private theorem hprime_10429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (22777, 1), (8346383019160910572705890251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP22777
  · exact FacP27.primeP8346383019160910572705890251

private theorem hprime_10430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (69322153420801, 1), (3329069085973860637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP69322153420801
  · exact FacP21.primeP3329069085973860637

private theorem hprime_10431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (273629, 1), (1686568625664952126858738463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP273629
  · exact FacP27.primeP1686568625664952126858738463

private theorem hprime_10432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (842163073, 1), (1707826161367, 1), (2246040960749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP842163073
  · exact FacP15.primeP1707826161367
  · exact FacP16.primeP2246040960749

private theorem hprime_10433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (957438749, 1), (481853975392857269422313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP957438749
  · exact FacP25.primeP481853975392857269422313

private theorem hprime_10434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (158519, 1), (2606809279, 1), (7813532371091535289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP158519
  · exact FacP12.primeP2606809279
  · exact FacP22.primeP7813532371091535289

private theorem hprime_10435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (47533229, 1), (1656597123816929703624401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP9.primeP47533229
  · exact FacP25.primeP1656597123816929703624401

private theorem hprime_10436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (3408852232389991545545611652947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP29.primeP3408852232389991545545611652947

private theorem hprime_10437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (72193171, 1), (661327631, 1), (9658893250726177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP72193171
  · exact FacP11.primeP661327631
  · exact FacP19.primeP9658893250726177

private theorem hprime_10438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (725434921, 1), (234181650800375261547211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP725434921
  · exact FacP25.primeP234181650800375261547211

private theorem hprime_10439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (11933470515349, 1), (142281811627241311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1901
  · exact FacP16.primeP11933470515349
  · exact FacP20.primeP142281811627241311

private theorem hprime_10440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (39318380359, 1), (175015522404595289029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP13.primeP39318380359
  · exact FacP23.primeP175015522404595289029

private theorem hprime_10441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (306827, 1), (809036611737996074263185389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP306827
  · exact FacP27.primeP809036611737996074263185389

private theorem hprime_10442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (19213, 1), (1127137926878478041238630157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP1.primeP19213
  · exact FacP27.primeP1127137926878478041238630157

private theorem hprime_10443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (1951, 1), (1481156577739, 1), (765299925149959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1459
  · exact FacP0.primeP1951
  · exact FacP15.primeP1481156577739
  · exact FacP18.primeP765299925149959

private theorem hprime_10444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (75036072196833566152775078485373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP75036072196833566152775078485373

private theorem hprime_10445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (364961, 1), (2597083, 1), (19605889, 1), (1325282585267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP4.primeP364961
  · exact FacP6.primeP2597083
  · exact FacP8.primeP19605889
  · exact FacP15.primeP1325282585267

private theorem hprime_10446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (261542549, 1), (6258837643, 1), (40218563940913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP261542549
  · exact FacP12.primeP6258837643
  · exact FacP17.primeP40218563940913

private theorem hprime_10447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109789, 1), (47714803, 1), (1645591579, 1), (374206514863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP109789
  · exact FacP9.primeP47714803
  · exact FacP11.primeP1645591579
  · exact FacP15.primeP374206514863

private theorem hprime_10448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (17269073, 1), (31791089017, 1), (3935179357553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP8.primeP17269073
  · exact FacP13.primeP31791089017
  · exact FacP16.primeP3935179357553

private theorem hprime_10449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 2), (89, 1), (644877757, 1), (6585614967799080371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP11.primeP644877757
  · exact FacP22.primeP6585614967799080371

private theorem hprime_10450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (251857, 1), (753244397759196871618602931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP251857
  · exact FacP27.primeP753244397759196871618602931

private theorem hprime_10451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (2137, 1), (437291657479, 1), (6195475757978699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP0.primeP2137
  · exact FacP15.primeP437291657479
  · exact FacP19.primeP6195475757978699

private theorem hprime_10452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8741, 1), (9511, 1), (17209, 1), (1849814009, 1), (1218338573519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8741
  · exact FacP1.primeP9511
  · exact FacP1.primeP17209
  · exact FacP12.primeP1849814009
  · exact FacP15.primeP1218338573519

private theorem hprime_10453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3223634386801503288304808206897009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3223634386801503288304808206897009

private theorem hprime_10454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3223288423076905142007268578114539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3223288423076905142007268578114539

private theorem hprime_10455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (5164781, 1), (267938179, 1), (2871916604424481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP7.primeP5164781
  · exact FacP10.primeP267938179
  · exact FacP19.primeP2871916604424481

private theorem hprime_10456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8597, 1), (1144783, 1), (327473224999669734791009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8597
  · exact FacP6.primeP1144783
  · exact FacP25.primeP327473224999669734791009

private theorem hprime_10457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9340152417481, 1), (49293224958850485167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP9340152417481
  · exact FacP22.primeP49293224958850485167

private theorem hprime_10458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11933, 1), (270069957538377185449426999073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11933
  · exact FacP28.primeP270069957538377185449426999073

private theorem hprime_10459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (31, 1), (53, 1), (470376169136658762806639764039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP470376169136658762806639764039

private theorem hprime_10460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (19469, 1), (6381477417089768509784270537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19469
  · exact FacP27.primeP6381477417089768509784270537

private theorem hprime_10461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (383, 1), (36781, 1), (816203287181, 1), (2479516393931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP383
  · exact FacP2.primeP36781
  · exact FacP15.primeP816203287181
  · exact FacP16.primeP2479516393931

private theorem hprime_10462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (10141, 1), (15558707, 1), (122261200753784877971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP1.primeP10141
  · exact FacP8.primeP15558707
  · exact FacP23.primeP122261200753784877971

private theorem hprime_10463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (61, 1), (22223153214289, 1), (48492494974224559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP22223153214289
  · exact FacP20.primeP48492494974224559

private theorem hprime_10464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3038897479, 1), (1059815149454115851859871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3038897479
  · exact FacP25.primeP1059815149454115851859871

private theorem hprime_10465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (78545687336836707751891446084629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP78545687336836707751891446084629

private theorem hprime_10466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (577558453, 1), (44224007719, 1), (12967196129687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP11.primeP577558453
  · exact FacP14.primeP44224007719
  · exact FacP16.primeP12967196129687

private theorem hprime_10467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (73237, 1), (87959, 1), (11625195578439206717461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP3.primeP73237
  · exact FacP3.primeP87959
  · exact FacP24.primeP11625195578439206717461

private theorem hprime_10468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (257, 1), (431, 1), (32264458576706991187399877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP431
  · exact FacP26.primeP32264458576706991187399877

private theorem hprime_10469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (24575837059052004989813936486389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP24575837059052004989813936486389

private theorem hprime_10470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (111009878583159136413218232378421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP111009878583159136413218232378421

private theorem hprime_10471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (189363982171956707379018448530077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP189363982171956707379018448530077

private theorem hprime_10472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (513067231837, 1), (6155706306216583703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP15.primeP513067231837
  · exact FacP22.primeP6155706306216583703

private theorem hprime_10473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75833, 1), (1354939, 1), (31320477904095731758697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP75833
  · exact FacP6.primeP1354939
  · exact FacP24.primeP31320477904095731758697

private theorem hprime_10474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (18864187, 1), (227896616659, 1), (106921663030769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18864187
  · exact FacP14.primeP227896616659
  · exact FacP17.primeP106921663030769

private theorem hprime_10475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (1038539, 1), (12929206447, 1), (723941897911733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP6.primeP1038539
  · exact FacP13.primeP12929206447
  · exact FacP18.primeP723941897911733

private theorem hprime_10476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (278813, 1), (657472280687, 1), (17549952004711219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP278813
  · exact FacP15.primeP657472280687
  · exact FacP20.primeP17549952004711219

private theorem hprime_10477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (1260766691, 1), (5974989447838311179077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP11.primeP1260766691
  · exact FacP24.primeP5974989447838311179077

private theorem hprime_10478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (263, 1), (32941, 1), (41788283, 1), (181393207, 1), (550260497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP263
  · exact FacP2.primeP32941
  · exact FacP9.primeP41788283
  · exact FacP10.primeP181393207
  · exact FacP11.primeP550260497

private theorem hprime_10479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (3581, 1), (7001, 1), (595097, 1), (716123230154720177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP3581
  · exact FacP0.primeP7001
  · exact FacP5.primeP595097
  · exact FacP21.primeP716123230154720177

private theorem hprime_10480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (258835420729, 1), (12423845519579799016121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP258835420729
  · exact FacP24.primeP12423845519579799016121

private theorem hprime_10481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (311, 1), (691, 1), (6216585199063037612112527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP311
  · exact FacP0.primeP691
  · exact FacP26.primeP6216585199063037612112527

private theorem hprime_10482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3215188300032128837726029233156739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3215188300032128837726029233156739

private theorem hprime_10483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (86423406149, 1), (37202178015909407327461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP86423406149
  · exact FacP24.primeP37202178015909407327461

private theorem hprime_10484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (349, 1), (9377, 1), (1992707157856683993834931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP9377
  · exact FacP25.primeP1992707157856683993834931

private theorem hprime_10485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (843238159, 1), (17569379454182913420913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP843238159
  · exact FacP24.primeP17569379454182913420913

private theorem hprime_10486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (124406343731, 1), (25839486249673604742089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP124406343731
  · exact FacP24.primeP25839486249673604742089

private theorem hprime_10487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (2053, 1), (16597760415001, 1), (188999525753387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP2053
  · exact FacP17.primeP16597760415001
  · exact FacP18.primeP188999525753387

private theorem hprime_10488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (459072897367463328403209225901337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP459072897367463328403209225901337

private theorem hprime_10489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35972669, 1), (42387010006106641563739981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP35972669
  · exact FacP26.primeP42387010006106641563739981

private theorem hprime_10490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (281, 1), (1283, 1), (60913037, 1), (4719776312510918639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP1283
  · exact FacP9.primeP60913037
  · exact FacP22.primeP4719776312510918639

private theorem hprime_10491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (479, 1), (353138923, 1), (11360037863, 1), (12763628489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP479
  · exact FacP10.primeP353138923
  · exact FacP13.primeP11360037863
  · exact FacP13.primeP12763628489

private theorem hprime_10492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6761, 1), (2694121, 1), (2859788003605199504249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP6761
  · exact FacP6.primeP2694121
  · exact FacP24.primeP2859788003605199504249

private theorem hprime_10493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (29, 1), (53, 1), (253512989706653742777881785433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP28.primeP253512989706653742777881785433

private theorem hprime_10494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (67, 1), (479, 1), (1982291, 1), (4412377, 1), (96170601651781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP479
  · exact FacP6.primeP1982291
  · exact FacP7.primeP4412377
  · exact FacP17.primeP96170601651781

private theorem hprime_10495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3701, 1), (29849039069, 1), (29074805460154635631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3701
  · exact FacP13.primeP29849039069
  · exact FacP22.primeP29074805460154635631

private theorem hprime_10496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5898887717627491, 1), (544489434145498199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5898887717627491
  · exact FacP21.primeP544489434145498199

private theorem hprime_10497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31608519158782081, 1), (51086953991150669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP31608519158782081
  · exact FacP20.primeP51086953991150669

private theorem hprime_10498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (8623, 1), (53209578488383609960058152969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8623
  · exact FacP28.primeP53209578488383609960058152969

private theorem hprime_10499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 2), (449, 1), (5333, 1), (20307450460039002955883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP449
  · exact FacP0.primeP5333
  · exact FacP24.primeP20307450460039002955883

private theorem hprime_10500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 5), (13, 1), (53, 1), (1337541874197041463511439807339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP28.primeP1337541874197041463511439807339

private theorem hprime_10501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (198277, 1), (16195232225569821226969580867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP198277
  · exact FacP27.primeP16195232225569821226969580867

private theorem hprime_10502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (8943036604439543090357543974801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP29.primeP8943036604439543090357543974801

private theorem hprime_10503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (19, 1), (53, 1), (2003149144769, 1), (291833173444629541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP2003149144769
  · exact FacP21.primeP291833173444629541

private theorem hprime_10504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 3), (53, 1), (3499, 1), (2717900401, 1), (285301331245117417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3499
  · exact FacP12.primeP2717900401
  · exact FacP21.primeP285301331245117417

private theorem hprime_10505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3724412663, 1), (8665051193, 1), (99448229676751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3724412663
  · exact FacP13.primeP8665051193
  · exact FacP17.primeP99448229676751

private theorem hprime_10506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (131111, 1), (1995492770507, 1), (13003636712299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP131111
  · exact FacP16.primeP1995492770507
  · exact FacP16.primeP13003636712299

private theorem hprime_10507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4219, 1), (40020513705225324219826374019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP4219
  · exact FacP28.primeP40020513705225324219826374019

private theorem hprime_10508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (7103, 1), (231613, 1), (42736741, 1), (73222539881507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP7103
  · exact FacP4.primeP231613
  · exact FacP9.primeP42736741
  · exact FacP17.primeP73222539881507

private theorem hprime_10509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (320389, 1), (10319999, 1), (1051903207, 1), (7038410207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP4.primeP320389
  · exact FacP8.primeP10319999
  · exact FacP11.primeP1051903207
  · exact FacP12.primeP7038410207

private theorem hprime_10510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3253, 1), (985783366852390447823600783713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3253
  · exact FacP28.primeP985783366852390447823600783713

private theorem hprime_10511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51157, 1), (62683581864166011783002054687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51157
  · exact FacP28.primeP62683581864166011783002054687

private theorem hprime_10512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (277, 1), (76662350033744263760715418607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP277
  · exact FacP28.primeP76662350033744263760715418607

private theorem hprime_10513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (1917959, 1), (2529092325773348752243961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP6.primeP1917959
  · exact FacP25.primeP2529092325773348752243961

private theorem hprime_10514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (941, 1), (1904271203543, 1), (255612637909599029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP16.primeP1904271203543
  · exact FacP21.primeP255612637909599029

private theorem hprime_10515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1877, 1), (748896055209551, 1), (2280759993409357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1877
  · exact FacP18.primeP748896055209551
  · exact FacP19.primeP2280759993409357

private theorem hprime_10516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3205816753192908031702419182706839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3205816753192908031702419182706839

private theorem hprime_10517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3559, 1), (4253, 1), (6553, 1), (1114201246218094774891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3559
  · exact FacP0.primeP4253
  · exact FacP0.primeP6553
  · exact FacP23.primeP1114201246218094774891

private theorem hprime_10518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (527646953, 1), (6030668462393551536509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP527646953
  · exact FacP24.primeP6030668462393551536509

private theorem hprime_10519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23362885955489, 1), (69105466408433055581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP23362885955489
  · exact FacP22.primeP69105466408433055581

private theorem hprime_10520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28336423, 1), (1074586870873, 1), (105215163365491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP28336423
  · exact FacP15.primeP1074586870873
  · exact FacP17.primeP105215163365491

private theorem hprime_10521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (175013161980719, 1), (109610205334161293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP18.primeP175013161980719
  · exact FacP20.primeP109610205334161293

private theorem hprime_10522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (347, 1), (2857, 1), (232643930918750460886783063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP2857
  · exact FacP26.primeP232643930918750460886783063

private theorem hprime_10523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7529659, 1), (14667338346298542203225669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP7529659
  · exact FacP26.primeP14667338346298542203225669

private theorem hprime_10524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61637, 1), (399067, 1), (3175216074565611065581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP2.primeP61637
  · exact FacP5.primeP399067
  · exact FacP24.primeP3175216074565611065581

private theorem hprime_10525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (367, 1), (713863621, 1), (10951407281, 1), (85847926379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP11.primeP713863621
  · exact FacP13.primeP10951407281
  · exact FacP14.primeP85847926379

private theorem hprime_10526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1101479909753, 1), (27167145318147760909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP15.primeP1101479909753
  · exact FacP22.primeP27167145318147760909

private theorem hprime_10527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11717, 1), (484350829, 1), (564184571199721296973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11717
  · exact FacP11.primeP484350829
  · exact FacP23.primeP564184571199721296973

private theorem hprime_10528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (1992338869, 1), (3084442706142984840091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP12.primeP1992338869
  · exact FacP24.primeP3084442706142984840091

private theorem hprime_10529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (2746832873, 1), (7366429841, 1), (982718341733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP12.primeP2746832873
  · exact FacP12.primeP7366429841
  · exact FacP15.primeP982718341733

private theorem hprime_10530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (3691, 1), (21364411, 1), (240223713067579615331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3691
  · exact FacP8.primeP21364411
  · exact FacP23.primeP240223713067579615331

private theorem hprime_10531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (719, 1), (1110196285801, 1), (18554767043295629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP719
  · exact FacP15.primeP1110196285801
  · exact FacP20.primeP18554767043295629

private theorem hprime_10532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (919, 1), (6924268003904117057584981387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP919
  · exact FacP27.primeP6924268003904117057584981387

private theorem hprime_10533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (7535997319, 1), (5116563810933799628557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP12.primeP7535997319
  · exact FacP24.primeP5116563810933799628557

private theorem hprime_10534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (728163797, 1), (21634893737, 1), (203139006752831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP728163797
  · exact FacP13.primeP21634893737
  · exact FacP18.primeP203139006752831

private theorem hprime_10535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (131, 1), (119359, 1), (271393, 1), (1766054659137318811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP131
  · exact FacP3.primeP119359
  · exact FacP4.primeP271393
  · exact FacP21.primeP1766054659137318811

private theorem hprime_10536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34499, 1), (92754983376583125666243200891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34499
  · exact FacP28.primeP92754983376583125666243200891

private theorem hprime_10537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (58702361, 1), (54500602565133405687832519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP58702361
  · exact FacP26.primeP54500602565133405687832519

private theorem hprime_10538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (403363, 1), (30346647953, 1), (37326593780581883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP403363
  · exact FacP13.primeP30346647953
  · exact FacP20.primeP37326593780581883

private theorem hprime_10539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (567379399, 1), (5165804472543049954321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP11.primeP567379399
  · exact FacP24.primeP5165804472543049954321

private theorem hprime_10540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (109, 1), (437846220904737326052282902503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP109
  · exact FacP28.primeP437846220904737326052282902503

private theorem hprime_10541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (188082003273628531261100003861017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP188082003273628531261100003861017

private theorem hprime_10542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (12899, 1), (111601878324592771224077821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2221
  · exact FacP1.primeP12899
  · exact FacP26.primeP111601878324592771224077821

private theorem hprime_10543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (6497581, 1), (2148599597919398784585241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP7.primeP6497581
  · exact FacP25.primeP2148599597919398784585241

private theorem hprime_10544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19935527, 1), (160352167702269525674890907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP19935527
  · exact FacP26.primeP160352167702269525674890907

private theorem hprime_10545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (83, 1), (9371, 1), (111443, 1), (1017859, 1), (398103995658689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP9371
  · exact FacP3.primeP111443
  · exact FacP6.primeP1017859
  · exact FacP18.primeP398103995658689

private theorem hprime_10546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1044131761, 1), (27089559158174907934873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP11.primeP1044131761
  · exact FacP24.primeP27089559158174907934873

private theorem hprime_10547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (397, 1), (521, 1), (28411681, 1), (8117126026935643961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP397
  · exact FacP0.primeP521
  · exact FacP8.primeP28411681
  · exact FacP22.primeP8117126026935643961

private theorem hprime_10548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3195474641098322888728024208512739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3195474641098322888728024208512739

private theorem hprime_10549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (349, 1), (919, 1), (3329, 1), (96529210713296043411061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP919
  · exact FacP0.primeP3329
  · exact FacP24.primeP96529210713296043411061

private theorem hprime_10550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (911, 1), (113125801531724468820504652199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP28.primeP113125801531724468820504652199

private theorem hprime_10551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (353, 1), (420163573519, 1), (936484803939864769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP15.primeP420163573519
  · exact FacP21.primeP936484803939864769

private theorem hprime_10552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (678631, 1), (52884826393944451290322651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP678631
  · exact FacP26.primeP52884826393944451290322651

private theorem hprime_10553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (123794269597, 1), (25800859530197588655587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP123794269597
  · exact FacP24.primeP25800859530197588655587

private theorem hprime_10554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2953, 1), (1081528134181505678479201698013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2953
  · exact FacP28.primeP1081528134181505678479201698013

private theorem hprime_10555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15584016538933, 1), (204915607974664111523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP15584016538933
  · exact FacP23.primeP204915607974664111523

private theorem hprime_10556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (863, 1), (770449, 1), (1869399803721401654603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP863
  · exact FacP5.primeP770449
  · exact FacP23.primeP1869399803721401654603

private theorem hprime_10557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1879, 1), (242744464500101487543401512103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1879
  · exact FacP28.primeP242744464500101487543401512103

private theorem hprime_10558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3192719566508814363228020409858739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3192719566508814363228020409858739

private theorem hprime_10559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2052857253409, 1), (1555160650177651068971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2052857253409
  · exact FacP23.primeP1555160650177651068971

private theorem hprime_10560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (5543839303, 1), (44296217503601056058581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP5543839303
  · exact FacP24.primeP44296217503601056058581

private theorem hprime_10561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (562421, 1), (5675956085368883264758076309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP562421
  · exact FacP27.primeP5675956085368883264758076309

private theorem hprime_10562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (3229, 1), (47161, 1), (456647, 1), (3604933, 1), (7006185149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP0.primeP3229
  · exact FacP2.primeP47161
  · exact FacP5.primeP456647
  · exact FacP7.primeP3604933
  · exact FacP12.primeP7006185149

private theorem hprime_10563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (857, 1), (300681919, 1), (6886763089, 1), (16503045133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP857
  · exact FacP10.primeP300681919
  · exact FacP12.primeP6886763089
  · exact FacP13.primeP16503045133

private theorem hprime_10564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3191834259159741086289545775532159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3191834259159741086289545775532159

private theorem hprime_10565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (107, 1), (311, 1), (347, 1), (252600001, 1), (37728403234662809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP311
  · exact FacP0.primeP347
  · exact FacP10.primeP252600001
  · exact FacP20.primeP37728403234662809

private theorem hprime_10566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (76871, 1), (1951196134463, 1), (10761011864870483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP76871
  · exact FacP16.primeP1951196134463
  · exact FacP19.primeP10761011864870483

private theorem hprime_10567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (169553, 1), (15121009, 1), (1244706866364340789117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP169553
  · exact FacP8.primeP15121009
  · exact FacP23.primeP1244706866364340789117

private theorem hprime_10568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1820457131, 1), (93465385787, 1), (604867139537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP1820457131
  · exact FacP14.primeP93465385787
  · exact FacP15.primeP604867139537

private theorem hprime_10569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (23731324289, 1), (31094625649, 1), (139460262299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP13.primeP23731324289
  · exact FacP13.primeP31094625649
  · exact FacP14.primeP139460262299

private theorem hprime_10570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (431, 1), (1153, 1), (4597, 1), (58991, 1), (82480381607141477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP1153
  · exact FacP0.primeP4597
  · exact FacP2.primeP58991
  · exact FacP20.primeP82480381607141477

private theorem hprime_10571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (40272623, 1), (304060386877364889477120047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP40272623
  · exact FacP27.primeP304060386877364889477120047

private theorem hprime_10572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1367, 1), (2237, 1), (21287367759942483146210579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1367
  · exact FacP0.primeP2237
  · exact FacP26.primeP21287367759942483146210579

private theorem hprime_10573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8641, 1), (2517121, 1), (8938185203, 1), (16405959094373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8641
  · exact FacP6.primeP2517121
  · exact FacP13.primeP8938185203
  · exact FacP17.primeP16405959094373

private theorem hprime_10574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (419, 1), (2129, 1), (45605233, 1), (795862013, 1), (3396660629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP2129
  · exact FacP9.primeP45605233
  · exact FacP11.primeP795862013
  · exact FacP12.primeP3396660629

private theorem hprime_10575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (461183, 1), (1077023, 1), (6418892893225466880271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP461183
  · exact FacP6.primeP1077023
  · exact FacP24.primeP6418892893225466880271

private theorem hprime_10576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (811, 1), (34788765098433680728334627363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP811
  · exact FacP28.primeP34788765098433680728334627363

private theorem hprime_10577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (4967, 1), (94253, 1), (6599785433, 1), (12431809995551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP4967
  · exact FacP3.primeP94253
  · exact FacP12.primeP6599785433
  · exact FacP16.primeP12431809995551

private theorem hprime_10578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3187557004217043087968615350179289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3187557004217043087968615350179289

private theorem hprime_10579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9836146473653, 1), (19061508466055456189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP16.primeP9836146473653
  · exact FacP22.primeP19061508466055456189

private theorem hprime_10580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (11863, 1), (69067, 1), (222705713, 1), (25799574479359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP1.primeP11863
  · exact FacP3.primeP69067
  · exact FacP10.primeP222705713
  · exact FacP17.primeP25799574479359

private theorem hprime_10581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (158269, 1), (7918143463, 1), (2542913516850063947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP158269
  · exact FacP12.primeP7918143463
  · exact FacP21.primeP2542913516850063947

private theorem hprime_10582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1321, 1), (85313, 1), (1663222594407241871067199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1321
  · exact FacP3.primeP85313
  · exact FacP25.primeP1663222594407241871067199

private theorem hprime_10583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (835687, 1), (15939809, 1), (239205123617246874383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP835687
  · exact FacP8.primeP15939809
  · exact FacP23.primeP239205123617246874383

private theorem hprime_10584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1153, 1), (1777, 1), (1183933, 1), (1313550211550877744443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP0.primeP1777
  · exact FacP6.primeP1183933
  · exact FacP23.primeP1313550211550877744443

private theorem hprime_10585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5939, 1), (49559, 1), (246711534907, 1), (43866326318977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5939
  · exact FacP2.primeP49559
  · exact FacP14.primeP246711534907
  · exact FacP17.primeP43866326318977

private theorem hprime_10586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (151, 1), (193, 1), (30952221403, 1), (72056660717114209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP193
  · exact FacP13.primeP30952221403
  · exact FacP20.primeP72056660717114209

private theorem hprime_10587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (1617747270042721, 1), (2621232139186159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP19.primeP1617747270042721
  · exact FacP19.primeP2621232139186159

private theorem hprime_10588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (31491461, 1), (263971669043758145708243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP9.primeP31491461
  · exact FacP25.primeP263971669043758145708243

private theorem hprime_10589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (41306471840789, 1), (77074497108425968951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP41306471840789
  · exact FacP22.primeP77074497108425968951

private theorem hprime_10590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (601, 1), (22777, 1), (1560381607173983150152093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP601
  · exact FacP1.primeP22777
  · exact FacP25.primeP1560381607173983150152093

private theorem hprime_10591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (1391233, 1), (6431723, 1), (228129400678783819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1559
  · exact FacP6.primeP1391233
  · exact FacP7.primeP6431723
  · exact FacP20.primeP228129400678783819

private theorem hprime_10592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (5592708784064350563181353793961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP29.primeP5592708784064350563181353793961

private theorem hprime_10593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (1795991, 1), (158869769, 1), (37300200143524459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP1795991
  · exact FacP10.primeP158869769
  · exact FacP20.primeP37300200143524459

private theorem hprime_10594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3181956666263691968185984509269989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3181956666263691968185984509269989

private theorem hprime_10595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 3), (53, 1), (109, 1), (947, 1), (2131, 1), (370917977, 1), (7936871827943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP947
  · exact FacP0.primeP2131
  · exact FacP10.primeP370917977
  · exact FacP16.primeP7936871827943

private theorem hprime_10596 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (23, 1), (41, 2), (163, 1), (199, 1), (67529285849, 1), (5679314703493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP163
  · exact FacP0.primeP199
  · exact FacP14.primeP67529285849
  · exact FacP16.primeP5679314703493

private theorem hprime_10597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (241, 1), (50902981914887, 1), (8942430380503063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP17.primeP50902981914887
  · exact FacP19.primeP8942430380503063

private theorem hprime_10598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51419, 1), (3352763, 1), (18452726292177665163437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51419
  · exact FacP7.primeP3352763
  · exact FacP24.primeP18452726292177665163437

private theorem hprime_10599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (191, 1), (863, 1), (216836676803474439511915807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP191
  · exact FacP0.primeP863
  · exact FacP26.primeP216836676803474439511915807

private theorem hprime_10600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (244686581702894993925633200724703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP244686581702894993925633200724703

private theorem hprime_10601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (229, 1), (2220669667, 1), (118018880481782435371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP12.primeP2220669667
  · exact FacP23.primeP118018880481782435371

private theorem hprime_10602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (157, 1), (108131, 1), (49318235241570815741083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP157
  · exact FacP3.primeP108131
  · exact FacP24.primeP49318235241570815741083

private theorem hprime_10603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167370625873222711711828230472261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP167370625873222711711828230472261

private theorem hprime_10604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1080251915657, 1), (71798808161278860197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP15.primeP1080251915657
  · exact FacP22.primeP71798808161278860197

private theorem hprime_10605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (732073, 1), (12956387453, 1), (335207766152988731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP732073
  · exact FacP13.primeP12956387453
  · exact FacP21.primeP335207766152988731

private theorem hprime_10606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67, 1), (15267898584233, 1), (72245130568675733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP17.primeP15267898584233
  · exact FacP20.primeP72245130568675733

private theorem hprime_10607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (151, 1), (8594961712199, 1), (22461397175268979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP151
  · exact FacP16.primeP8594961712199
  · exact FacP20.primeP22461397175268979

private theorem hprime_10608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (227, 1), (263, 1), (60337, 1), (49566009541, 1), (936586187743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP263
  · exact FacP2.primeP60337
  · exact FacP14.primeP49566009541
  · exact FacP15.primeP936586187743

private theorem hprime_10609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (113, 1), (89909, 1), (489263, 1), (4608949, 1), (1558145113619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP113
  · exact FacP3.primeP89909
  · exact FacP5.primeP489263
  · exact FacP7.primeP4608949
  · exact FacP15.primeP1558145113619

private theorem hprime_10610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1117, 1), (84017, 1), (94292134563234944269489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP1117
  · exact FacP3.primeP84017
  · exact FacP24.primeP94292134563234944269489

private theorem hprime_10611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1613523904689384071054650231838309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1613523904689384071054650231838309

private theorem hprime_10612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (852985249, 1), (250213030957, 1), (14883736890863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP852985249
  · exact FacP14.primeP250213030957
  · exact FacP17.primeP14883736890863

private theorem hprime_10613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (29, 1), (53, 1), (397, 1), (3438356782451, 1), (474807047655047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP16.primeP3438356782451
  · exact FacP18.primeP474807047655047

private theorem hprime_10614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (2753, 1), (31021777181, 1), (279639588935258231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2753
  · exact FacP13.primeP31021777181
  · exact FacP21.primeP279639588935258231

private theorem hprime_10615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5095613557277, 1), (9303331116673248101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP16.primeP5095613557277
  · exact FacP22.primeP9303331116673248101

private theorem hprime_10616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40123, 1), (92503, 1), (855724008707833388207831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40123
  · exact FacP3.primeP92503
  · exact FacP25.primeP855724008707833388207831

private theorem hprime_10617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1045691, 1), (12556056229, 1), (241875994584375551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1045691
  · exact FacP13.primeP12556056229
  · exact FacP20.primeP241875994584375551

private theorem hprime_10618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109484025653979123865025318227391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP109484025653979123865025318227391

private theorem hprime_10619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61981, 1), (918353, 1), (537071273, 1), (3350273029451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP61981
  · exact FacP5.primeP918353
  · exact FacP11.primeP537071273
  · exact FacP16.primeP3350273029451

private theorem hprime_10620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (15636709263255563578804541789353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP15636709263255563578804541789353

private theorem hprime_10621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (63277, 1), (304890925217, 1), (164511907126217471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP63277
  · exact FacP15.primeP304890925217
  · exact FacP20.primeP164511907126217471

private theorem hprime_10622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (664253, 1), (537974917, 1), (723337687, 1), (6241809697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP664253
  · exact FacP11.primeP537974917
  · exact FacP11.primeP723337687
  · exact FacP12.primeP6241809697

private theorem hprime_10623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (244097781725804454952382432835943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP244097781725804454952382432835943

private theorem hprime_10624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2438876269, 1), (1300919136651033281987411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2438876269
  · exact FacP25.primeP1300919136651033281987411

private theorem hprime_10625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6179507, 1), (1966645682597, 1), (15355034246323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP6179507
  · exact FacP16.primeP1966645682597
  · exact FacP17.primeP15355034246323

private theorem hprime_10626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (167, 1), (719, 1), (212215433, 1), (19782422279008307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP719
  · exact FacP10.primeP212215433
  · exact FacP20.primeP19782422279008307

private theorem hprime_10627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3257, 1), (22446661, 1), (1161462619365644732693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3257
  · exact FacP8.primeP22446661
  · exact FacP23.primeP1161462619365644732693

private theorem hprime_10628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (77239, 1), (494756023214200558122733907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP77239
  · exact FacP27.primeP494756023214200558122733907

private theorem hprime_10629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (51993510158144405359828633514099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP51993510158144405359828633514099

private theorem hprime_10630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (950706854759, 1), (2571808730926455233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1297
  · exact FacP15.primeP950706854759
  · exact FacP21.primeP2571808730926455233

private theorem hprime_10631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (83, 1), (14489, 1), (28411, 1), (746069, 1), (503592389102809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP14489
  · exact FacP2.primeP28411
  · exact FacP5.primeP746069
  · exact FacP18.primeP503592389102809

private theorem hprime_10632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1187383, 1), (1094774651, 1), (2439059693192587273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1187383
  · exact FacP11.primeP1094774651
  · exact FacP21.primeP2439059693192587273

private theorem hprime_10633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 2), (177907, 1), (236153, 1), (9884843, 1), (2939654780549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP177907
  · exact FacP4.primeP236153
  · exact FacP8.primeP9884843
  · exact FacP16.primeP2939654780549

private theorem hprime_10634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1117477, 1), (6311807, 1), (82012439, 1), (5480399815609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1117477
  · exact FacP7.primeP6311807
  · exact FacP9.primeP82012439
  · exact FacP16.primeP5480399815609

private theorem hprime_10635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (50111, 1), (3720962396325368832167809457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP50111
  · exact FacP27.primeP3720962396325368832167809457

private theorem hprime_10636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (55849, 1), (182493773691105619001628581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP2.primeP55849
  · exact FacP26.primeP182493773691105619001628581

private theorem hprime_10637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3169594444708995708274935944714509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3169594444708995708274935944714509

private theorem hprime_10638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (151, 1), (257, 1), (281, 1), (3193932757215170742832387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP257
  · exact FacP0.primeP281
  · exact FacP25.primeP3193932757215170742832387

private theorem hprime_10639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229819, 1), (3492542609, 1), (564041240943549997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP229819
  · exact FacP12.primeP3492542609
  · exact FacP21.primeP564041240943549997

private theorem hprime_10640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61156477, 1), (5945715229, 1), (512657867137469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP61156477
  · exact FacP12.primeP5945715229
  · exact FacP18.primeP512657867137469

private theorem hprime_10641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (59887, 1), (2300465403974554221310180039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP59887
  · exact FacP27.primeP2300465403974554221310180039

private theorem hprime_10642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (1307627, 1), (1502048560142812119883759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP6.primeP1307627
  · exact FacP25.primeP1502048560142812119883759

private theorem hprime_10643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (4567, 1), (511189159692014120194003487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP0.primeP4567
  · exact FacP27.primeP511189159692014120194003487

private theorem hprime_10644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (12243246359, 1), (3861985853563924418663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP13.primeP12243246359
  · exact FacP24.primeP3861985853563924418663

private theorem hprime_10645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1896786217, 1), (289948126579, 1), (5759920773713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP1896786217
  · exact FacP15.primeP289948126579
  · exact FacP16.primeP5759920773713

private theorem hprime_10646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (102181754839809089435994397389539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP102181754839809089435994397389539

private theorem hprime_10647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (157, 1), (1663, 1), (40574999789136620765235401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1663
  · exact FacP26.primeP40574999789136620765235401

private theorem hprime_10648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1643077, 1), (1927777834588297702076927507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1643077
  · exact FacP27.primeP1927777834588297702076927507

private theorem hprime_10649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (5227, 1), (2792474590966249382751251401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP5227
  · exact FacP27.primeP2792474590966249382751251401

private theorem hprime_10650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (901213, 1), (3513878048486532164687500253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP901213
  · exact FacP27.primeP3513878048486532164687500253

private theorem hprime_10651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3166458664216274722781245771048589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3166458664216274722781245771048589

private theorem hprime_10652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5325139, 1), (8958041, 1), (66375785425500814141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5325139
  · exact FacP8.primeP8958041
  · exact FacP22.primeP66375785425500814141

private theorem hprime_10653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1543, 1), (293122657119682330913971725539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP28.primeP293122657119682330913971725539

private theorem hprime_10654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (277, 1), (394089871798247988262894242583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP28.primeP394089871798247988262894242583

private theorem hprime_10655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (475435061, 1), (69867766817, 1), (135939803707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP11.primeP475435061
  · exact FacP14.primeP69867766817
  · exact FacP14.primeP135939803707

private theorem hprime_10656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (2596622761803792991663108403231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP28.primeP2596622761803792991663108403231

private theorem hprime_10657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (227, 1), (6325903, 1), (2873011162838450569879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP7.primeP6325903
  · exact FacP24.primeP2873011162838450569879

private theorem hprime_10658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32599207, 1), (128526449347, 1), (755334114627091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP32599207
  · exact FacP14.primeP128526449347
  · exact FacP18.primeP755334114627091

private theorem hprime_10659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5039, 1), (286063, 1), (2195359848168049791388327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5039
  · exact FacP4.primeP286063
  · exact FacP25.primeP2195359848168049791388327

private theorem hprime_10660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (730778819, 1), (4330244032972976709649361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP730778819
  · exact FacP26.primeP4330244032972976709649361

private theorem hprime_10661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (1114480421113572090288313788751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP28.primeP1114480421113572090288313788751

private theorem hprime_10662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (53826109, 1), (168403924969079757834029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP9.primeP53826109
  · exact FacP25.primeP168403924969079757834029

private theorem hprime_10663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46861, 1), (67505460746489083061756898419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP46861
  · exact FacP28.primeP67505460746489083061756898419

private theorem hprime_10664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (659, 1), (3178592510557, 1), (1510115002413510943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP16.primeP3178592510557
  · exact FacP21.primeP1510115002413510943

private theorem hprime_10665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (9967, 1), (98079824819, 1), (104368798111455203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP9967
  · exact FacP14.primeP98079824819
  · exact FacP20.primeP104368798111455203

private theorem hprime_10666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (51846541475915743019641503131669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP51846541475915743019641503131669

private theorem hprime_10667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (91775977, 1), (142982668952393293079387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP9.primeP91775977
  · exact FacP25.primeP142982668952393293079387

private theorem hprime_10668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (391370542891, 1), (8080307314252742917549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP391370542891
  · exact FacP24.primeP8080307314252742917549

private theorem hprime_10669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (20940739063593832893458074556639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP20940739063593832893458074556639

private theorem hprime_10670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (10627203363701, 1), (637058469503539927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP16.primeP10627203363701
  · exact FacP21.primeP637058469503539927

private theorem hprime_10671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (251912599483, 1), (965283063145470588971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP251912599483
  · exact FacP23.primeP965283063145470588971

private theorem hprime_10672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (349, 1), (14177, 1), (95233, 1), (291654757985124495487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP1.primeP14177
  · exact FacP3.primeP95233
  · exact FacP23.primeP291654757985124495487

private theorem hprime_10673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (408207484913, 1), (7742710054850252129303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP408207484913
  · exact FacP24.primeP7742710054850252129303

private theorem hprime_10674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18313, 1), (172586864999321751267858998453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18313
  · exact FacP28.primeP172586864999321751267858998453

private theorem hprime_10675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (164387, 1), (213882026909, 1), (470607108684563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP4.primeP164387
  · exact FacP14.primeP213882026909
  · exact FacP18.primeP470607108684563

private theorem hprime_10676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (132242701, 1), (23897648851550816938775909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP132242701
  · exact FacP26.primeP23897648851550816938775909

private theorem hprime_10677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (107, 1), (157, 1), (1621, 1), (4583, 1), (212766424616593544533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP157
  · exact FacP0.primeP1621
  · exact FacP0.primeP4583
  · exact FacP23.primeP212766424616593544533

private theorem hprime_10678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54121657, 1), (1813572521, 1), (32188930148812247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP54121657
  · exact FacP12.primeP1813572521
  · exact FacP20.primeP32188930148812247

private theorem hprime_10679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (3100403310444942101621562836411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP29.primeP3100403310444942101621562836411

private theorem hprime_10680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2579, 1), (1224786293559147765789007619771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2579
  · exact FacP28.primeP1224786293559147765789007619771

private theorem hprime_10681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (34421004391, 1), (400693481841525283351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP13.primeP34421004391
  · exact FacP23.primeP400693481841525283351

private theorem hprime_10682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2749, 1), (5039, 1), (1157334943763727605503427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP2749
  · exact FacP0.primeP5039
  · exact FacP25.primeP1157334943763727605503427

private theorem hprime_10683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (138239, 1), (1694536915157, 1), (709471851698047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP138239
  · exact FacP15.primeP1694536915157
  · exact FacP18.primeP709471851698047

private theorem hprime_10684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (3793, 1), (20563, 1), (183173102257919435121631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3793
  · exact FacP1.primeP20563
  · exact FacP25.primeP183173102257919435121631

private theorem hprime_10685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (43, 1), (53, 1), (17805770075712252700299942281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP27.primeP17805770075712252700299942281

private theorem hprime_10686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (7323604921622477135928925530619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP29.primeP7323604921622477135928925530619

private theorem hprime_10687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1470941, 1), (211509161543, 1), (10145285726873443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1470941
  · exact FacP14.primeP211509161543
  · exact FacP19.primeP10145285726873443

private theorem hprime_10688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (71287, 1), (7007831, 1), (14380423, 1), (439314962425789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP71287
  · exact FacP7.primeP7007831
  · exact FacP8.primeP14380423
  · exact FacP18.primeP439314962425789

private theorem hprime_10689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5517860402474419, 1), (81701962261238483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5517860402474419
  · exact FacP20.primeP81701962261238483

private theorem hprime_10690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (133925963, 1), (462619799, 1), (50932944378000007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP133925963
  · exact FacP11.primeP462619799
  · exact FacP20.primeP50932944378000007

private theorem hprime_10691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (6635903, 1), (36577791059966299693604401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6635903
  · exact FacP26.primeP36577791059966299693604401

private theorem hprime_10692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (149759, 1), (146661919, 1), (951378699101973379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP3.primeP149759
  · exact FacP10.primeP146661919
  · exact FacP21.primeP951378699101973379

private theorem hprime_10693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14251, 1), (34543, 1), (6409465468991543510200573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14251
  · exact FacP2.primeP34543
  · exact FacP26.primeP6409465468991543510200573

private theorem hprime_10694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (61, 1), (27381287, 1), (2832115416303150366511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP27381287
  · exact FacP24.primeP2832115416303150366511

private theorem hprime_10695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (54517, 1), (13455449118053, 1), (18947166784907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP2.primeP54517
  · exact FacP17.primeP13455449118053
  · exact FacP17.primeP18947166784907

private theorem hprime_10696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1439, 1), (2237, 1), (4421, 1), (1977821, 1), (3163577, 1), (2724769793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP0.primeP2237
  · exact FacP0.primeP4421
  · exact FacP6.primeP1977821
  · exact FacP7.primeP3163577
  · exact FacP12.primeP2724769793

private theorem hprime_10697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (23, 1), (53, 1), (149, 1), (10327651, 1), (748864150211490411503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP8.primeP10327651
  · exact FacP23.primeP748864150211490411503

private theorem hprime_10698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3153295556725487351475563641944139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3153295556725487351475563641944139

private theorem hprime_10699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3153100029658774672441730005511459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3153100029658774672441730005511459

private theorem hprime_10700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (450428895485536482060376086161977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP450428895485536482060376086161977

private theorem hprime_10701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2971, 1), (168109, 1), (3097319, 1), (119869385306726597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2971
  · exact FacP4.primeP168109
  · exact FacP7.primeP3097319
  · exact FacP20.primeP119869385306726597

private theorem hprime_10702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (50384264221, 1), (4812658133820780528193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP50384264221
  · exact FacP24.primeP4812658133820780528193

private theorem hprime_10703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (277, 1), (383, 1), (958465125611485084234599379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP383
  · exact FacP27.primeP958465125611485084234599379

private theorem hprime_10704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (422750039, 1), (2716579601, 1), (11985461945819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP11.primeP422750039
  · exact FacP12.primeP2716579601
  · exact FacP16.primeP11985461945819

private theorem hprime_10705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21929, 1), (153271793833, 1), (937607355536179637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP21929
  · exact FacP14.primeP153271793833
  · exact FacP21.primeP937607355536179637

private theorem hprime_10706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (416693087731, 1), (7562503237186272001789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP416693087731
  · exact FacP24.primeP7562503237186272001789

private theorem hprime_10707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (14270618871301940636725776500743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP29.primeP14270618871301940636725776500743

private theorem hprime_10708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7649, 1), (3566353187, 1), (16499366271794094929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7649
  · exact FacP12.primeP3566353187
  · exact FacP22.primeP16499366271794094929

private theorem hprime_10709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3150167851125937766236438527411659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3150167851125937766236438527411659

private theorem hprime_10710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (639361, 1), (3515764303, 1), (200187096969421489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP639361
  · exact FacP12.primeP3515764303
  · exact FacP20.primeP200187096969421489

private theorem hprime_10711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1695319, 1), (265401511801414649298482483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1695319
  · exact FacP27.primeP265401511801414649298482483

private theorem hprime_10712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (953, 1), (9154172172993529456569788033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP27.primeP9154172172993529456569788033

private theorem hprime_10713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (15281346823, 1), (194238549322426111453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP13.primeP15281346823
  · exact FacP23.primeP194238549322426111453

private theorem hprime_10714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (1665357356633138197008953012449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1665357356633138197008953012449

private theorem hprime_10715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1783, 1), (1186181, 1), (249698959, 1), (5963115119278477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1783
  · exact FacP6.primeP1186181
  · exact FacP10.primeP249698959
  · exact FacP19.primeP5963115119278477

private theorem hprime_10716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2753, 1), (21815622141139, 1), (3084295799549431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2753
  · exact FacP17.primeP21815622141139
  · exact FacP19.primeP3084295799549431

private theorem hprime_10717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (449793676334117975841549116458487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP449793676334117975841549116458487

private theorem hprime_10718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (331, 1), (503, 1), (743, 1), (79613, 1), (170373026187910087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP503
  · exact FacP0.primeP743
  · exact FacP3.primeP79613
  · exact FacP20.primeP170373026187910087

private theorem hprime_10719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3147578894673226959958471176598009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3147578894673226959958471176598009

private theorem hprime_10720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (4139, 1), (9161843940521909191531267147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP4139
  · exact FacP27.primeP9161843940521909191531267147

private theorem hprime_10721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (480864421, 1), (28580598964516346819051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP11.primeP480864421
  · exact FacP24.primeP28580598964516346819051

private theorem hprime_10722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (9343, 1), (345011, 1), (4049653732006115583323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP9343
  · exact FacP4.primeP345011
  · exact FacP24.primeP4049653732006115583323

private theorem hprime_10723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (311, 1), (449, 1), (1185623255608894332286753349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP449
  · exact FacP27.primeP1185623255608894332286753349

private theorem hprime_10724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (73529, 1), (42779420700534582763634781821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP73529
  · exact FacP28.primeP42779420700534582763634781821

private theorem hprime_10725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (2591, 1), (1591090442922459438729892783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP2591
  · exact FacP27.primeP1591090442922459438729892783

private theorem hprime_10726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (139721, 1), (1003137481, 1), (22441464420499145159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP139721
  · exact FacP11.primeP1003137481
  · exact FacP22.primeP22441464420499145159

private theorem hprime_10727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8039, 1), (200568503341212902817749899501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8039
  · exact FacP28.primeP200568503341212902817749899501

private theorem hprime_10728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (4645409430719859419815259271257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP29.primeP4645409430719859419815259271257

private theorem hprime_10729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (521, 1), (3989, 1), (10453, 1), (274696166892198285181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP0.primeP3989
  · exact FacP1.primeP10453
  · exact FacP23.primeP274696166892198285181

private theorem hprime_10730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (28627, 1), (20505491803831, 1), (34119786979171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP28627
  · exact FacP17.primeP20505491803831
  · exact FacP17.primeP34119786979171

private theorem hprime_10731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (107, 1), (109, 1), (281, 1), (18436314431, 1), (1210167929451391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP109
  · exact FacP0.primeP281
  · exact FacP13.primeP18436314431
  · exact FacP19.primeP1210167929451391

private theorem hprime_10732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (19663121, 1), (458106270350511794834191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP8.primeP19663121
  · exact FacP25.primeP458106270350511794834191

private theorem hprime_10733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (1267012577, 1), (5289929561194328774443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP11.primeP1267012577
  · exact FacP24.primeP5289929561194328774443

private theorem hprime_10734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (108380640727693320753044545786691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP108380640727693320753044545786691

private theorem hprime_10735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (68111, 1), (46138664392990476369156235549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP68111
  · exact FacP28.primeP46138664392990476369156235549

private theorem hprime_10736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (33161, 1), (496182607, 1), (2145467539444032563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP33161
  · exact FacP11.primeP496182607
  · exact FacP21.primeP2145467539444032563

private theorem hprime_10737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (7912548917248666150067800950187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP29.primeP7912548917248666150067800950187

private theorem hprime_10738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (917783, 1), (3422153216954128574605751533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP917783
  · exact FacP27.primeP3422153216954128574605751533

private theorem hprime_10739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16349, 1), (192085373650396226238277707191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16349
  · exact FacP28.primeP192085373650396226238277707191

private theorem hprime_10740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (347, 1), (52727, 1), (268637, 1), (468752821, 1), (6281259709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP2.primeP52727
  · exact FacP4.primeP268637
  · exact FacP11.primeP468752821
  · exact FacP12.primeP6281259709

private theorem hprime_10741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (11701, 1), (31651051, 1), (139003040997413288119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP11701
  · exact FacP9.primeP31651051
  · exact FacP23.primeP139003040997413288119

private theorem hprime_10742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (39093569, 1), (4227458412337696122171799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP39093569
  · exact FacP25.primeP4227458412337696122171799

private theorem hprime_10743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (557, 1), (91813, 1), (8770550982161657666555507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP3.primeP91813
  · exact FacP26.primeP8770550982161657666555507

private theorem hprime_10744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (83, 1), (311, 1), (738174081833, 1), (3362356096445659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP311
  · exact FacP15.primeP738174081833
  · exact FacP19.primeP3362356096445659

private theorem hprime_10745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (463579, 1), (6771311928282878643605888921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP463579
  · exact FacP27.primeP6771311928282878643605888921

private theorem hprime_10746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (241, 1), (1049, 1), (74933, 1), (119121539712671223317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP241
  · exact FacP0.primeP1049
  · exact FacP3.primeP74933
  · exact FacP23.primeP119121539712671223317

private theorem hprime_10747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (863, 1), (2243, 1), (393611, 1), (1365563, 1), (1705359580853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP863
  · exact FacP0.primeP2243
  · exact FacP5.primeP393611
  · exact FacP6.primeP1365563
  · exact FacP15.primeP1705359580853

private theorem hprime_10748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (269, 1), (28816084769, 1), (2578579277975807401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP269
  · exact FacP13.primeP28816084769
  · exact FacP21.primeP2578579277975807401

private theorem hprime_10749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6521, 1), (3045181099, 1), (158028087488753447321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6521
  · exact FacP12.primeP3045181099
  · exact FacP23.primeP158028087488753447321

private theorem hprime_10750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1332202919, 1), (2355434231845528935809531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1332202919
  · exact FacP25.primeP2355434231845528935809531

private theorem hprime_10751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (43, 1), (53, 1), (89, 1), (7537, 1), (2653345351667621820161321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP7537
  · exact FacP25.primeP2653345351667621820161321

private theorem hprime_10752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2287, 1), (105397, 1), (3898771, 1), (196382511134500393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2287
  · exact FacP3.primeP105397
  · exact FacP7.primeP3898771
  · exact FacP20.primeP196382511134500393

private theorem hprime_10753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8641, 1), (15785134340269938358258412273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP8641
  · exact FacP27.primeP15785134340269938358258412273

private theorem hprime_10754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (491, 1), (343596789723349, 1), (641136919778119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP18.primeP343596789723349
  · exact FacP18.primeP641136919778119

private theorem hprime_10755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1428084703, 1), (2196436522031385902213213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1428084703
  · exact FacP25.primeP2196436522031385902213213

private theorem hprime_10756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (9626659367439197, 1), (25061852181036799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP9626659367439197
  · exact FacP20.primeP25061852181036799

private theorem hprime_10757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (209147, 1), (1750999, 1), (3544325989, 1), (83310965873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP209147
  · exact FacP6.primeP1750999
  · exact FacP12.primeP3544325989
  · exact FacP14.primeP83310965873

private theorem hprime_10758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (6284012825573044960204203447961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP29.primeP6284012825573044960204203447961

private theorem hprime_10759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (13859249, 1), (180222369527, 1), (407163117001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3083
  · exact FacP8.primeP13859249
  · exact FacP14.primeP180222369527
  · exact FacP15.primeP407163117001

private theorem hprime_10760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 2), (455114486890384993722612745081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP455114486890384993722612745081

private theorem hprime_10761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 4), (53, 1), (797, 1), (1790474791249032762511746851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP27.primeP1790474791249032762511746851

private theorem hprime_10762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (153649, 1), (222504809, 1), (91699547629575229229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP153649
  · exact FacP10.primeP222504809
  · exact FacP23.primeP91699547629575229229

private theorem hprime_10763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13309597321533547, 1), (235529010852813047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP13309597321533547
  · exact FacP20.primeP235529010852813047

private theorem hprime_10764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24109, 1), (1094514947, 1), (61088617516985036843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24109
  · exact FacP11.primeP1094514947
  · exact FacP22.primeP61088617516985036843

private theorem hprime_10765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (14560231223, 1), (151500202225582870273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP13.primeP14560231223
  · exact FacP23.primeP151500202225582870273

private theorem hprime_10766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (83, 1), (241, 1), (5839, 1), (72330384429575421780227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP241
  · exact FacP0.primeP5839
  · exact FacP24.primeP72330384429575421780227

private theorem hprime_10767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2087, 1), (848227, 1), (188638421, 1), (9384903987781291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2087
  · exact FacP5.primeP848227
  · exact FacP10.primeP188638421
  · exact FacP19.primeP9384903987781291

private theorem hprime_10768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1543, 1), (261563, 1), (307231814716121309754427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP4.primeP261563
  · exact FacP25.primeP307231814716121309754427

private theorem hprime_10769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (109, 1), (383, 1), (3559, 1), (3767, 1), (12893, 1), (13458283, 1), (51790867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP109
  · exact FacP0.primeP383
  · exact FacP0.primeP3559
  · exact FacP0.primeP3767
  · exact FacP1.primeP12893
  · exact FacP8.primeP13458283
  · exact FacP9.primeP51790867

private theorem hprime_10770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6089957, 1), (2752417458547, 1), (186938375097841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6089957
  · exact FacP16.primeP2752417458547
  · exact FacP18.primeP186938375097841

private theorem hprime_10771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16587041, 1), (188867296542316422554702329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP16587041
  · exact FacP26.primeP188867296542316422554702329

private theorem hprime_10772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16563731, 1), (55097981, 1), (201902817274791307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP16563731
  · exact FacP9.primeP55097981
  · exact FacP20.primeP201902817274791307

private theorem hprime_10773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8221, 1), (381013392475831750340813830859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8221
  · exact FacP28.primeP381013392475831750340813830859

private theorem hprime_10774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (746574473849, 1), (4195251265587160363061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP746574473849
  · exact FacP24.primeP4195251265587160363061

private theorem hprime_10775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (3166410867683866738044331002301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP3166410867683866738044331002301

private theorem hprime_10776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (70382537317, 1), (6355354726118654859461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP70382537317
  · exact FacP24.primeP6355354726118654859461

private theorem hprime_10777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49052483, 1), (63824542098556471730850773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP49052483
  · exact FacP26.primeP63824542098556471730850773

private theorem hprime_10778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8243, 1), (77319621917339, 1), (4911867636492407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8243
  · exact FacP17.primeP77319621917339
  · exact FacP19.primeP4911867636492407

private theorem hprime_10779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (227, 1), (161627, 1), (433107206953422239531893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP227
  · exact FacP3.primeP161627
  · exact FacP25.primeP433107206953422239531893

private theorem hprime_10780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (65479, 1), (47801916595163645723317464271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP65479
  · exact FacP28.primeP47801916595163645723317464271

private theorem hprime_10781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (131, 1), (17906509, 1), (11807546195392532656007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP131
  · exact FacP8.primeP17906509
  · exact FacP24.primeP11807546195392532656007

private theorem hprime_10782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1039, 1), (2902951, 1), (27578940211460939127461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1039
  · exact FacP7.primeP2902951
  · exact FacP24.primeP27578940211460939127461

private theorem hprime_10783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (349, 1), (11344362800279, 1), (8685990071834969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP16.primeP11344362800279
  · exact FacP19.primeP8685990071834969

private theorem hprime_10784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (947, 1), (126831011, 1), (1917040192140803477311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP10.primeP126831011
  · exact FacP23.primeP1917040192140803477311

private theorem hprime_10785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (750234371, 1), (4170111280345654725036479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP750234371
  · exact FacP25.primeP4170111280345654725036479

private theorem hprime_10786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (109, 1), (4582045229, 1), (272322534989555256953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP12.primeP4582045229
  · exact FacP23.primeP272322534989555256953

private theorem hprime_10787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15497, 1), (185567189953961, 1), (1087612289352217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15497
  · exact FacP18.primeP185567189953961
  · exact FacP18.primeP1087612289352217

private theorem hprime_10788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (184234394660593, 1), (150219549178462051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP18.primeP184234394660593
  · exact FacP20.primeP150219549178462051

private theorem hprime_10789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (67, 1), (10903, 1), (96847, 1), (101147087798999072231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP10903
  · exact FacP3.primeP96847
  · exact FacP23.primeP101147087798999072231

private theorem hprime_10790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (183921304404940414181287427503367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP183921304404940414181287427503367

private theorem hprime_10791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (3409569355143643, 1), (17301291224765641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3409569355143643
  · exact FacP20.primeP17301291224765641

private theorem hprime_10792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2194903, 1), (1424111258925762017871425653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2194903
  · exact FacP27.primeP1424111258925762017871425653

private theorem hprime_10793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15199, 1), (4284682203811, 1), (47997526748905901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15199
  · exact FacP16.primeP4284682203811
  · exact FacP20.primeP47997526748905901

private theorem hprime_10794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (15080152229, 1), (106667812896686355887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP13.primeP15080152229
  · exact FacP23.primeP106667812896686355887

private theorem hprime_10795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (521, 1), (34349110811, 1), (630432146188942607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP521
  · exact FacP13.primeP34349110811
  · exact FacP21.primeP630432146188942607

private theorem hprime_10796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (705259, 1), (575074807, 1), (7705216333466228593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP705259
  · exact FacP11.primeP575074807
  · exact FacP22.primeP7705216333466228593

private theorem hprime_10797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (3714666161905377088488834923779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP3714666161905377088488834923779

private theorem hprime_10798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (408251, 1), (29771075742044115906219187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP5.primeP408251
  · exact FacP26.primeP29771075742044115906219187

private theorem hprime_10799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (208627, 1), (19987661698139383541193443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP4.primeP208627
  · exact FacP26.primeP19987661698139383541193443

def facTablePart_26 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2615099811799, Q := 2422105969920, lo := 565744, hi := 1131484, k := 15624694036315, N0 := 78137734731672367721693992643571845285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (10589, 1), (1061737, 1), (16953240713620057748939, 1)], hprime := hprime_10400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615039823961, Q := 2422050408960, lo := 565772, hi := 1131540, k := 15623560390165, N0 := 78134149959152061540903207197906541035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (18863737, 1), (54554537, 1), (341546143, 1), (400790849, 1)], hprime := hprime_10401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2614759880717, Q := 2421791124480, lo := 565903, hi := 1131802, k := 15618270041465, N0 := 78117422108017500685657860174991321735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (8443, 1), (17339300888737, 1), (44883358367203, 1)], hprime := hprime_10402, heq := rfl },
  { C := 3380195, D := 1824768, P := 2614699892879, Q := 2421735563520, lo := 565931, hi := 1131859, k := 15617136395315, N0 := 78113837801480137928486354039407246285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (131, 1), (17324955451, 1), (23397392044781511899, 1)], hprime := hprime_10403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2614559921257, Q := 2421605921280, lo := 565996, hi := 1131990, k := 15614491220965, N0 := 78105474739351840903452345131923678235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (131, 1), (397, 1), (3011, 1), (45979, 1), (4204151454068672269, 1)], hprime := hprime_10404, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846655607019, Q := 1710370072320, lo := 5660771, hi := 11321539, k := 1102686854815, N0 := 38963270608976484296728938805325586785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (196708267502161, 1), (264962145216732149, 1)], hprime := hprime_10405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2614140006391, Q := 2421216994560, lo := 566193, hi := 1132383, k := 15606555697915, N0 := 78080388239221564858626163844058881285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3237834884479434578421155456937959, 1)], hprime := hprime_10406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2614100014499, Q := 2421179953920, lo := 566212, hi := 1132421, k := 15605799933815, N0 := 78077999258882137703664297752001947785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (7582519480852350024950148391417, 1)], hprime := hprime_10407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613980038823, Q := 2421068832000, lo := 566268, hi := 1132534, k := 15603532641515, N0 := 78070832537149947261658360327634078485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (17123074181, 1), (331118692133059827089, 1)], hprime := hprime_10408, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613860063147, Q := 2420957710080, lo := 566325, hi := 1132646, k := 15601265349215, N0 := 78063666144346893353971914180970605985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (257, 1), (2499895199, 1), (1106646974516752541, 1)], hprime := hprime_10409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613800075309, Q := 2420902149120, lo := 566353, hi := 1132702, k := 15600131703065, N0 := 78060083071293792600498500336778018535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (152423, 1), (1902611, 1), (11161979854936701589753, 1)], hprime := hprime_10410, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613780079363, Q := 2420883628800, lo := 566362, hi := 1132721, k := 15599753821015, N0 := 78058888731883266601247334126364066985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2089698737017555529026367070911, 1)], hprime := hprime_10411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613740087471, Q := 2420846588160, lo := 566381, hi := 1132759, k := 15598998056915, N0 := 78056500080472975980604959312011530285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (1783, 1), (542854229861, 1), (998555231327057, 1)], hprime := hprime_10412, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613540128011, Q := 2420661384960, lo := 566475, hi := 1132947, k := 15595219236415, N0 := 78044557371636750434592237369756174785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (14914050927561339708557065247027, 1)], hprime := hprime_10413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613360164497, Q := 2420494702080, lo := 566559, hi := 1133116, k := 15591818297965, N0 := 78033809714890846712189579406274297235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14087, 1), (27910417, 1), (8230205973413912733991, 1)], hprime := hprime_10414, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613260184767, Q := 2420402100480, lo := 566606, hi := 1133210, k := 15589928887715, N0 := 78027839114268671830332052613219195485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (985578976287771665611215178933, 1)], hprime := hprime_10415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2613000237469, Q := 2420161336320, lo := 566729, hi := 1133454, k := 15585016421065, N0 := 78012316621670710874040829603815220535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19051, 1), (24068467, 1), (7055206048700231490077, 1)], hprime := hprime_10416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612940249631, Q := 2420105775360, lo := 566757, hi := 1133511, k := 15583882774915, N0 := 78008734727280349368545592838063388285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (5029695775259, 1), (877425548242696897, 1)], hprime := hprime_10417, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612840269901, Q := 2420013173760, lo := 566804, hi := 1133605, k := 15581993364665, N0 := 78002765086034822711786582271646110535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (462088001457509094587166151900987, 1)], hprime := hprime_10418, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612760286117, Q := 2419939092480, lo := 566841, hi := 1133680, k := 15580481836465, N0 := 77997989537502969653539119457364486735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38200834303, 1), (84668778494830541357963, 1)], hprime := hprime_10419, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612700298279, Q := 2419883531520, lo := 566870, hi := 1133736, k := 15579348190315, N0 := 77994407972041744682363373969317051285, pe := [(5, 1), (7, 2), (13, 1), (29, 2), (53, 1), (8297, 1), (55952627669, 1), (1183424583825149, 1)], hprime := hprime_10420, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612480342873, Q := 2419679808000, lo := 566973, hi := 1133943, k := 15575191487765, N0 := 77981276268893461819791219079344192235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1187, 1), (24527799419, 1), (111069231646070940313, 1)], hprime := hprime_10421, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846555627289, Q := 1710277470720, lo := 5670180, hi := 11340357, k := 1100797444565, N0 := 38959051693060161555462253820560277035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (48463, 1), (119699, 1), (903147659, 1), (308362482536023, 1)], hprime := hprime_10422, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612280383413, Q := 2419494604800, lo := 567067, hi := 1134132, k := 15571412667265, N0 := 77969339316317125624369594496915780735, pe := [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (491, 1), (169756255423, 1), (34419566240951399, 1)], hprime := hprime_10423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2612180403683, Q := 2419402003200, lo := 567115, hi := 1134226, k := 15569523257015, N0 := 77963371182663474749908252286643654985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4129, 1), (4004677, 1), (11283445841, 1), (17328031097063, 1)], hprime := hprime_10424, heq := rfl },
  { C := 3380195, D := 1824768, P := 57574962703, Q := 53325941760, lo := 567171, hi := 1134339, k := 343133156275, N0 := 37874909722078160324871660096949325, pe := [(5, 2), (7, 2), (13, 1), (8543, 1), (4280537, 1), (65037449789517712319, 1)], hprime := hprime_10425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2611980444223, Q := 2419216800000, lo := 567209, hi := 1134415, k := 15565744436515, N0 := 77951435600625207447484508027983563485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (193, 1), (881507357743930135778294273717, 1)], hprime := hprime_10426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2611880464493, Q := 2419124198400, lo := 567256, hi := 1134509, k := 15563855026265, N0 := 77945468152240591019522105979595597735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (19609, 1), (108587, 1), (27908645959, 1), (155849756813, 1)], hprime := hprime_10427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2611760488817, Q := 2419013076480, lo := 567312, hi := 1134622, k := 15561587733965, N0 := 77938307515697426462426757192759069235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10369, 1), (120871, 1), (741941, 1), (72536159, 1), (47916025669, 1)], hprime := hprime_10428, heq := rfl },
  { C := 3380195, D := 1824768, P := 2611700500979, Q := 2418957515520, lo := 567341, hi := 1134679, k := 15560454087815, N0 := 77934727320774270384248892028479953785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (22777, 1), (8346383019160910572705890251, 1)], hprime := hprime_10429, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846495639451, Q := 1710221909760, lo := 5675841, hi := 11351679, k := 1099663798415, N0 := 38956520453153413422142073255602556785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (69322153420801, 1), (3329069085973860637, 1)], hprime := hprime_10430, heq := rfl },
  { C := 3380195, D := 1824768, P := 2611160610437, Q := 2418457466880, lo := 567596, hi := 1135188, k := 15550251272465, N0 := 77902509266918651691742382424142378735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (273629, 1), (1686568625664952126858738463, 1)], hprime := hprime_10431, heq := rfl },
  { C := 3380195, D := 1824768, P := 2611140614491, Q := 2418438946560, lo := 567605, hi := 1135207, k := 15549873390415, N0 := 77901316133581626318329350898644548785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (842163073, 1), (1707826161367, 1), (2246040960749, 1)], hprime := hprime_10432, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610740695571, Q := 2418068540160, lo := 567794, hi := 1135585, k := 15542315749415, N0 := 77877455385594415300265752841963597785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (957438749, 1), (481853975392857269422313, 1)], hprime := hprime_10433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610480748273, Q := 2417827776000, lo := 567917, hi := 1135831, k := 15537403282765, N0 := 77861947859272166655511382968109677235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (158519, 1), (2606809279, 1), (7813532371091535289, 1)], hprime := hprime_10434, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610360772597, Q := 2417716654080, lo := 567974, hi := 1135945, k := 15535135990465, N0 := 77854791060235594998810099087824444735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (47533229, 1), (1656597123816929703624401, 1)], hprime := hprime_10435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610240796921, Q := 2417605532160, lo := 568031, hi := 1136058, k := 15532868698165, N0 := 77847634590128159876428306485243609035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (3408852232389991545545611652947, 1)], hprime := hprime_10436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610180809083, Q := 2417549971200, lo := 568059, hi := 1136115, k := 15531735052015, N0 := 77844056478422868515607219413092339985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (72193171, 1), (661327631, 1), (9658893250726177, 1)], hprime := hprime_10437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610080829353, Q := 2417457369600, lo := 568106, hi := 1136210, k := 15529845641765, N0 := 77838093141652458766638458336009334235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (725434921, 1), (234181650800375261547211, 1)], hprime := hprime_10438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2610060833407, Q := 2417438849280, lo := 568116, hi := 1136229, k := 15529467759715, N0 := 77836900501709138194704663727068099485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (11933470515349, 1), (142281811627241311, 1)], hprime := hprime_10439, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609900865839, Q := 2417290686720, lo := 568192, hi := 1136380, k := 15526444703315, N0 := 77827359711091710153553798133242618285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (39318380359, 1), (175015522404595289029, 1)], hprime := hprime_10440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609780890163, Q := 2417179564800, lo := 568249, hi := 1136494, k := 15524177411015, N0 := 77820204501879298412730055428528636985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (306827, 1), (809036611737996074263185389, 1)], hprime := hprime_10441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609640918541, Q := 2417049922560, lo := 568315, hi := 1136627, k := 15521532236665, N0 := 77811857173528032279311712637905382535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (19213, 1), (1127137926878478041238630157, 1)], hprime := hprime_10442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609600926649, Q := 2417012881920, lo := 568334, hi := 1136665, k := 15520776472565, N0 := 77809472304802811803343487517153409035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (1951, 1), (1481156577739, 1), (765299925149959, 1)], hprime := hprime_10443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609580930703, Q := 2416994361600, lo := 568343, hi := 1136684, k := 15520398590515, N0 := 77808279884145582254289353760015105485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (75036072196833566152775078485373, 1)], hprime := hprime_10444, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609460955027, Q := 2416883239680, lo := 568400, hi := 1136798, k := 15518131298215, N0 := 77801125552077534604984254462512848985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (364961, 1), (2597083, 1), (19605889, 1), (1325282585267, 1)], hprime := hprime_10445, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609340979351, Q := 2416772117760, lo := 568457, hi := 1136911, k := 15515864005915, N0 := 77793971548938623489998646442714989285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (261542549, 1), (6258837643, 1), (40218563940913, 1)], hprime := hprime_10446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609300987459, Q := 2416735077120, lo := 568476, hi := 1136949, k := 15515108241815, N0 := 77791586954321016792629997386716679785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109789, 1), (47714803, 1), (1645591579, 1), (374206514863, 1)], hprime := hprime_10447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609161015837, Q := 2416605434880, lo := 568543, hi := 1137082, k := 15512463067465, N0 := 77783241160972387819369280558713943735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (17269073, 1), (31791089017, 1), (3935179357553, 1)], hprime := hprime_10448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2609061036107, Q := 2416512833280, lo := 568590, hi := 1137177, k := 15510573657215, N0 := 77777280154116695188496916032037081985, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 2), (89, 1), (644877757, 1), (6585614967799080371, 1)], hprime := hprime_10449, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608981052323, Q := 2416438752000, lo := 568628, hi := 1137253, k := 15509062129015, N0 := 77772511513096709350958770049547790985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (251857, 1), (753244397759196871618602931, 1)], hprime := hprime_10450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608881072593, Q := 2416346150400, lo := 568676, hi := 1137348, k := 15507172718765, N0 := 77766550917402437387985769620001425235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (2137, 1), (437291657479, 1), (6195475757978699, 1)], hprime := hprime_10451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608681113133, Q := 2416160947200, lo := 568771, hi := 1137538, k := 15503393898265, N0 := 77754630411282927908538708922792853735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8741, 1), (9511, 1), (17209, 1), (1849814009, 1), (1218338573519, 1)], hprime := hprime_10452, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608401169889, Q := 2415901662720, lo := 568904, hi := 1137804, k := 15498103549565, N0 := 77737943237718251797470449909321372035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3223634386801503288304808206897009, 1)], hprime := hprime_10453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608261198267, Q := 2415772020480, lo := 568970, hi := 1137937, k := 15495458375215, N0 := 77729600322499567499505281761232107985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3223288423076905142007268578114539, 1)], hprime := hprime_10454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608201210429, Q := 2415716459520, lo := 568999, hi := 1137995, k := 15494324729065, N0 := 77726024924459652546819997730142112535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (5164781, 1), (267938179, 1), (2871916604424481, 1)], hprime := hprime_10455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608101230699, Q := 2415623857920, lo := 569046, hi := 1138090, k := 15492435318815, N0 := 77720066110464870144744241721494562785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8597, 1), (1144783, 1), (327473224999669734791009, 1)], hprime := hprime_10456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608081234753, Q := 2415605337600, lo := 569056, hi := 1138109, k := 15492057436765, N0 := 77718874375076675042189048126240419235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9340152417481, 1), (49293224958850485167, 1)], hprime := hprime_10457, heq := rfl },
  { C := 3380195, D := 1824768, P := 2608041242861, Q := 2415568296960, lo := 569075, hi := 1138147, k := 15491301672665, N0 := 77716490931711046214938618542207498535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11933, 1), (270069957538377185449426999073, 1)], hprime := hprime_10458, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607961259077, Q := 2415494215680, lo := 569113, hi := 1138223, k := 15489790144465, N0 := 77711724154622834071877589800043122735, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (31, 1), (53, 1), (470376169136658762806639764039, 1)], hprime := hprime_10459, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846315675937, Q := 1710055226880, lo := 5692894, hi := 11385786, k := 1096262859965, N0 := 38948927226826873823660768477285991235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (19469, 1), (6381477417089768509784270537, 1)], hprime := hprime_10460, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607561340157, Q := 2415123809280, lo := 569303, hi := 1138604, k := 15482232503465, N0 := 77687892462042683585369054607250555735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (383, 1), (36781, 1), (816203287181, 1), (2479516393931, 1)], hprime := hprime_10461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607541344211, Q := 2415105288960, lo := 569313, hi := 1138623, k := 15481854621415, N0 := 77686700973351340883553479470274709785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (10141, 1), (15558707, 1), (122261200753784877971, 1)], hprime := hprime_10462, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607381376643, Q := 2414957126400, lo := 569389, hi := 1138776, k := 15478831565015, N0 := 77677169392749735803348369652172338985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (61, 1), (22223153214289, 1), (48492494974224559, 1)], hprime := hprime_10463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607201413129, Q := 2414790443520, lo := 569475, hi := 1138947, k := 15475430626565, N0 := 77666447063547345223546540071929015035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3038897479, 1), (1059815149454115851859871, 1)], hprime := hprime_10464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607081437453, Q := 2414679321600, lo := 569532, hi := 1139062, k := 15473163334265, N0 := 77659299255240505504911351115563961735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (78545687336836707751891446084629, 1)], hprime := hprime_10465, heq := rfl },
  { C := 3380195, D := 1824768, P := 193750489577, Q := 179451740160, lo := 569561, hi := 1139119, k := 1149860838245, N0 := 428913671693243827227147013778048155, pe := [(5, 1), (7, 1), (37, 1), (577558453, 1), (44224007719, 1), (12967196129687, 1)], hprime := hprime_10466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2607001453669, Q := 2414605240320, lo := 569571, hi := 1139138, k := 15471651806065, N0 := 77654534232441021544887609187823035535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (73237, 1), (87959, 1), (11625195578439206717461, 1)], hprime := hprime_10467, heq := rfl },
  { C := 3380195, D := 1824768, P := 2606941465831, Q := 2414549679360, lo := 569599, hi := 1139195, k := 15470518159915, N0 := 77650960561279073397379654364681123285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (257, 1), (431, 1), (32264458576706991187399877, 1)], hprime := hprime_10468, heq := rfl },
  { C := 3380195, D := 1824768, P := 2606701514479, Q := 2414327435520, lo := 569714, hi := 1139424, k := 15465983575315, N0 := 77636666698954122143146563266374466285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (24575837059052004989813936486389, 1)], hprime := hprime_10469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2606641526641, Q := 2414271874560, lo := 569742, hi := 1139482, k := 15464849929165, N0 := 77633093438953594663537972540363050035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (111009878583159136413218232378421, 1)], hprime := hprime_10470, heq := rfl },
  { C := 3380195, D := 1824768, P := 2606601534749, Q := 2414234833920, lo := 569761, hi := 1139520, k := 15464094165065, N0 := 77630711311304511973565508067147716535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (189363982171956707379018448530077, 1)], hprime := hprime_10471, heq := rfl },
  { C := 3380195, D := 1824768, P := 2606241607721, Q := 2413901468160, lo := 569933, hi := 1139864, k := 15457292288165, N0 := 77609273807108450435410784196731699035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (513067231837, 1), (6155706306216583703, 1)], hprime := hprime_10472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2606181619883, Q := 2413845907200, lo := 569962, hi := 1139921, k := 15456158642015, N0 := 77605701177555434646581218419653709985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75833, 1), (1354939, 1), (31320477904095731758697, 1)], hprime := hprime_10473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605981660423, Q := 2413660704000, lo := 570058, hi := 1140113, k := 15452379821515, N0 := 77593793006278545204115080636360018485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (18864187, 1), (227896616659, 1), (106921663030769, 1)], hprime := hprime_10474, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605941668531, Q := 2413623663360, lo := 570077, hi := 1140151, k := 15451624057415, N0 := 77591411481666212827061683505602745785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (1038539, 1), (12929206447, 1), (723941897911733, 1)], hprime := hprime_10475, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605761705017, Q := 2413456980480, lo := 570163, hi := 1140323, k := 15448223118965, N0 := 77580695073188279865010696924038564235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (278813, 1), (657472280687, 1), (17549952004711219, 1)], hprime := hprime_10476, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605561745557, Q := 2413271777280, lo := 570259, hi := 1140515, k := 15444444298465, N0 := 77568788820664686872741591594020520735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (1260766691, 1), (5974989447838311179077, 1)], hprime := hprime_10477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605341790151, Q := 2413068053760, lo := 570364, hi := 1140725, k := 15440287595915, N0 := 77555692998203047628853943580302279285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (263, 1), (32941, 1), (41788283, 1), (181393207, 1), (550260497, 1)], hprime := hprime_10478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605281802313, Q := 2413012492800, lo := 570393, hi := 1140783, k := 15439153949765, N0 := 77552121602134293843722470094615778235, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (3581, 1), (7001, 1), (595097, 1), (716123230154720177, 1)], hprime := hprime_10479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605201818529, Q := 2412938411520, lo := 570431, hi := 1140859, k := 15437642421565, N0 := 77547359868626175226893640943918820035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (258835420729, 1), (12423845519579799016121, 1)], hprime := hprime_10480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2605161826637, Q := 2412901370880, lo := 570450, hi := 1140898, k := 15436886657465, N0 := 77544979056693638674199141581521073735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (311, 1), (691, 1), (6216585199063037612112527, 1)], hprime := hprime_10481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604981863123, Q := 2412734688000, lo := 570537, hi := 1141070, k := 15433485719015, N0 := 77534265855274786921763194957574760985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3215188300032128837726029233156739, 1)], hprime := hprime_10482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604961867177, Q := 2412716167680, lo := 570546, hi := 1141090, k := 15433107836965, N0 := 77533075545246183467925796899039670235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (86423406149, 1), (37202178015909407327461, 1)], hprime := hprime_10483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604901879339, Q := 2412660606720, lo := 570575, hi := 1141147, k := 15431974190815, N0 := 77529504669981895862133517936385130785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (349, 1), (9377, 1), (1992707157856683993834931, 1)], hprime := hprime_10484, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604861887447, Q := 2412623566080, lo := 570594, hi := 1141185, k := 15431218426715, N0 := 77527124132156973088038594638741048485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (843238159, 1), (17569379454182913420913, 1)], hprime := hprime_10485, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604741911771, Q := 2412512444160, lo := 570652, hi := 1141301, k := 15428951134415, N0 := 77519982737968295788633485597611732785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (124406343731, 1), (25839486249673604742089, 1)], hprime := hprime_10486, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604361988797, Q := 2412160558080, lo := 570834, hi := 1141665, k := 15421771375465, N0 := 77497370493056093421097284146668739735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (2053, 1), (16597760415001, 1), (188999525753387, 1)], hprime := hprime_10487, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604302000959, Q := 2412104997120, lo := 570863, hi := 1141723, k := 15420637729315, N0 := 77493800440114647151103733378275192285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (459072897367463328403209225901337, 1)], hprime := hprime_10488, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793926297417, Q := 1661531988480, lo := 57091734, hi := 114183464, k := 106211888965, N0 := 36769922136682369348679974710839554235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35972669, 1), (42387010006106641563739981, 1)], hprime := hprime_10489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604142033391, Q := 2411956834560, lo := 570940, hi := 1141877, k := 15417614672915, N0 := 77484280700961957306400309557531106285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (281, 1), (1283, 1), (60913037, 1), (4719776312510918639, 1)], hprime := hprime_10490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604082045553, Q := 2411901273600, lo := 570969, hi := 1141934, k := 15416481026765, N0 := 77480710949538886192866292460366589235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (479, 1), (353138923, 1), (11360037863, 1), (12763628489, 1)], hprime := hprime_10491, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846135712423, Q := 1709888544000, lo := 5710054, hi := 11420105, k := 1092861921515, N0 := 38941334740590891427398319073804318485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6761, 1), (2694121, 1), (2859788003605199504249, 1)], hprime := hprime_10492, heq := rfl },
  { C := 3380195, D := 1824768, P := 2604002061769, Q := 2411827192320, lo := 571007, hi := 1142011, k := 15414969498565, N0 := 77475951408891677804834071827698943035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (29, 1), (53, 1), (253512989706653742777881785433, 1)], hprime := hprime_10493, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603882086093, Q := 2411716070400, lo := 571065, hi := 1142127, k := 15412702206265, N0 := 77468812372028479001385316943451137735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (67, 1), (479, 1), (1982291, 1), (4412377, 1), (96170601651781, 1)], hprime := hprime_10494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603662130687, Q := 2411512346880, lo := 571171, hi := 1142338, k := 15408545503715, N0 := 77455724992081344138364611724145747485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3701, 1), (29849039069, 1), (29074805460154635631, 1)], hprime := hprime_10495, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603642134741, Q := 2411493826560, lo := 571180, hi := 1142358, k := 15408167621665, N0 := 77454535285089490997446281008068717535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5898887717627491, 1), (544489434145498199, 1)], hprime := hprime_10496, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846115716477, Q := 1709870023680, lo := 5711967, hi := 11423931, k := 1092484039465, N0 := 38940491176693717902024642928654187735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31608519158782081, 1), (51086953991150669, 1)], hprime := hprime_10497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603602142849, Q := 2411456785920, lo := 571200, hi := 1142396, k := 15407411857565, N0 := 77452155898516546093469577182390024035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (8623, 1), (53209578488383609960058152969, 1)], hprime := hprime_10498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603582146903, Q := 2411438265600, lo := 571209, hi := 1142415, k := 15407033975515, N0 := 77450966218935454330411204072788360485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 2), (449, 1), (5333, 1), (20307450460039002955883, 1)], hprime := hprime_10499, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603462171227, Q := 2411327143680, lo := 571267, hi := 1142531, k := 15404766683215, N0 := 77443828333324233397080668660505943985, pe := [(5, 1), (7, 5), (13, 1), (53, 1), (1337541874197041463511439807339, 1)], hprime := hprime_10500, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603342195551, Q := 2411216021760, lo := 571325, hi := 1142646, k := 15402499390915, N0 := 77436690776642148998069624525927924285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (198277, 1), (16195232225569821226969580867, 1)], hprime := hprime_10501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2603102244199, Q := 2410993777920, lo := 571440, hi := 1142877, k := 15397964806315, N0 := 77422416650065389803006010089885075285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (8943036604439543090357543974801, 1)], hprime := hprime_10502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2602862292847, Q := 2410771534080, lo := 571556, hi := 1143109, k := 15393430221715, N0 := 77408143839205176745220360764659813485, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (19, 1), (53, 1), (2003149144769, 1), (291833173444629541, 1)], hprime := hprime_10503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2602762313117, Q := 2410678932480, lo := 571604, hi := 1143205, k := 15391540811465, N0 := 77402197222999207490825739637550311735, pe := [(5, 1), (7, 2), (13, 3), (53, 1), (3499, 1), (2717900401, 1), (285301331245117417, 1)], hprime := hprime_10504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2602642337441, Q := 2410567810560, lo := 571662, hi := 1143321, k := 15389273519165, N0 := 77395061585070419542011727956247940035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3724412663, 1), (8665051193, 1), (99448229676751, 1)], hprime := hprime_10505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2602162434737, Q := 2410123322880, lo := 571894, hi := 1143784, k := 15380204349965, N0 := 77366522322646633089950594008082421235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (131111, 1), (1995492770507, 1), (13003636712299, 1)], hprime := hprime_10506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2602102446899, Q := 2410067761920, lo := 571923, hi := 1143842, k := 15379070703815, N0 := 77362955284888938384552379951979177785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4219, 1), (40020513705225324219826374019, 1)], hprime := hprime_10507, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601782511763, Q := 2409771436800, lo := 572077, hi := 1144151, k := 15373024591015, N0 := 77343932472326476433999757047513776985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (7103, 1), (231613, 1), (42736741, 1), (73222539881507, 1)], hprime := hprime_10508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601602548249, Q := 2409604753920, lo := 572164, hi := 1144325, k := 15369623652565, N0 := 77333233168163643256562316906578229035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (320389, 1), (10319999, 1), (1051903207, 1), (7038410207, 1)], hprime := hprime_10509, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601562556357, Q := 2409567713280, lo := 572183, hi := 1144364, k := 15368867888465, N0 := 77330855645522472047062730321224450735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3253, 1), (985783366852390447823600783713, 1)], hprime := hprime_10510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601542560411, Q := 2409549192960, lo := 572193, hi := 1144383, k := 15368490006415, N0 := 77329666897907267131242915831785244785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51157, 1), (62683581864166011783002054687, 1)], hprime := hprime_10511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601482572573, Q := 2409493632000, lo := 572222, hi := 1144441, k := 15367356360265, N0 := 77326100709883175139503387576418359735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (277, 1), (76662350033744263760715418607, 1)], hprime := hprime_10512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601382592843, Q := 2409401030400, lo := 572271, hi := 1144538, k := 15365466950015, N0 := 77320157245914764339003891193975993985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (1917959, 1), (2529092325773348752243961, 1)], hprime := hprime_10513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601362596897, Q := 2409382510080, lo := 572280, hi := 1144557, k := 15365089067965, N0 := 77318968580531843556763949523962887235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (941, 1), (1904271203543, 1), (255612637909599029, 1)], hprime := hprime_10514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601262617167, Q := 2409289908480, lo := 572329, hi := 1144654, k := 15363199657715, N0 := 77313025390671046534864029206274185485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1877, 1), (748896055209551, 1), (2280759993409357, 1)], hprime := hprime_10515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2601182633383, Q := 2409215827200, lo := 572367, hi := 1144732, k := 15361688129515, N0 := 77308271003246977184503838590975422485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3205816753192908031702419182706839, 1)], hprime := hprime_10516, heq := rfl },
  { C := 3380195, D := 1824768, P := 2600842702301, Q := 2408900981760, lo := 572532, hi := 1145061, k := 15355264134665, N0 := 77288066487634984428140506061239980535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3559, 1), (4253, 1), (6553, 1), (1114201246218094774891, 1)], hprime := hprime_10517, heq := rfl },
  { C := 3380195, D := 1824768, P := 2600582755003, Q := 2408660217600, lo := 572658, hi := 1145313, k := 15350351668015, N0 := 77272617757395891292995202077046987985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 2), (527646953, 1), (6030668462393551536509, 1)], hprime := hprime_10518, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845955748909, Q := 1709721861120, lo := 5727320, hi := 11454638, k := 1089460983065, N0 := 38933742994445466233354725045157538535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23362885955489, 1), (69105466408433055581, 1)], hprime := hprime_10519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2600362799597, Q := 2408456494080, lo := 572765, hi := 1145526, k := 15346194965465, N0 := 77259546960959390035248848775338269735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28336423, 1), (1074586870873, 1), (105215163365491, 1)], hprime := hprime_10520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2600282815813, Q := 2408382412800, lo := 572803, hi := 1145604, k := 15344683437265, N0 := 77254794218181003356486114548561490735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (175013161980719, 1), (109610205334161293, 1)], hprime := hprime_10521, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845935752963, Q := 1709703340800, lo := 5729245, hi := 11458488, k := 1089083101015, N0 := 38932899512780576841560921719433506985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (347, 1), (2857, 1), (232643930918750460886783063, 1)], hprime := hprime_10522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599942884731, Q := 2408067567360, lo := 572968, hi := 1145934, k := 15338259442415, N0 := 77234596692313161954411971670044480785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7529659, 1), (14667338346298542203225669, 1)], hprime := hprime_10523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599702933379, Q := 2407845323520, lo := 573085, hi := 1146167, k := 15333724857815, N0 := 77220341205054139704119529637250783785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61637, 1), (399067, 1), (3175216074565611065581, 1)], hprime := hprime_10524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599642945541, Q := 2407789762560, lo := 573114, hi := 1146225, k := 15332591211665, N0 := 77216777538820094475496101177617607535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (367, 1), (713863621, 1), (10951407281, 1), (85847926379, 1)], hprime := hprime_10525, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599582957703, Q := 2407734201600, lo := 573143, hi := 1146283, k := 15331457565515, N0 := 77213213954818333380452545537410530485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1101479909753, 1), (27167145318147760909, 1)], hprime := hprime_10526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599562961757, Q := 2407715681280, lo := 573153, hi := 1146303, k := 15331079683465, N0 := 77212026111758253934011332061658415735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11717, 1), (484350829, 1), (564184571199721296973, 1)], hprime := hprime_10527, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599502973919, Q := 2407660120320, lo := 573182, hi := 1146361, k := 15329946037315, N0 := 77208462637399538350407606847352804285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (1992338869, 1), (3084442706142984840091, 1)], hprime := hprime_10528, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599402994189, Q := 2407567518720, lo := 573231, hi := 1146458, k := 15328056627065, N0 := 77202523696206754896801115533345894535, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (2746832873, 1), (7366429841, 1), (982718341733, 1)], hprime := hprime_10529, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599382998243, Q := 2407548998400, lo := 573240, hi := 1146478, k := 15327678745015, N0 := 77201335935378959583939774877019878985, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (3691, 1), (21364411, 1), (240223713067579615331, 1)], hprime := hprime_10530, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845895761071, Q := 1709666300160, lo := 5733100, hi := 11466197, k := 1088327336915, N0 := 38931212576861559435833272674460810285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (719, 1), (1110196285801, 1), (18554767043295629, 1)], hprime := hprime_10531, heq := rfl },
  { C := 3380195, D := 1824768, P := 2599143046891, Q := 2407326754560, lo := 573357, hi := 1146711, k := 15323144160415, N0 := 77187083518125211653962584769467218785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (919, 1), (6924268003904117057584981387, 1)], hprime := hprime_10532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2598963083377, Q := 2407160071680, lo := 573445, hi := 1146886, k := 15319743221965, N0 := 77176395068623884109068356792776765235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (7535997319, 1), (5116563810933799628557, 1)], hprime := hprime_10533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2598903095539, Q := 2407104510720, lo := 573474, hi := 1146945, k := 15318609575815, N0 := 77172832416588009861263359772732145785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (728163797, 1), (21634893737, 1), (203139006752831, 1)], hprime := hprime_10534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2598843107701, Q := 2407048949760, lo := 573503, hi := 1147003, k := 15317475929665, N0 := 77169269846784419747038235572113625535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (131, 1), (119359, 1), (271393, 1), (1766054659137318811, 1)], hprime := hprime_10535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2598803115809, Q := 2407011909120, lo := 573523, hi := 1147042, k := 15316720165565, N0 := 77166894845933295300654748782493556035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34499, 1), (92754983376583125666243200891, 1)], hprime := hprime_10536, heq := rfl },
  { C := 3380195, D := 1824768, P := 2598543168511, Q := 2406771144960, lo := 573649, hi := 1147295, k := 15311807698915, N0 := 77151458231250731179610706860412512285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (58702361, 1), (54500602565133405687832519, 1)], hprime := hprime_10537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2598143249591, Q := 2406400738560, lo := 573844, hi := 1147685, k := 15304250057915, N0 := 77127712608461307173369056000270441285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (403363, 1), (30346647953, 1), (37326593780581883, 1)], hprime := hprime_10538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597883302293, Q := 2406159974400, lo := 573971, hi := 1147939, k := 15299337591265, N0 := 77112279913517620086298951804166792735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (567379399, 1), (5165804472543049954321, 1)], hprime := hprime_10539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597843310401, Q := 2406122933760, lo := 573990, hi := 1147978, k := 15298581827165, N0 := 77109905789810859731434108421758448035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (109, 1), (437846220904737326052282902503, 1)], hprime := hprime_10540, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597763326617, Q := 2406048852480, lo := 574029, hi := 1148056, k := 15297070298965, N0 := 77105157652040384533144252082843224235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (188082003273628531261100003861017, 1)], hprime := hprime_10541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597703338779, Q := 2405993291520, lo := 574059, hi := 1148115, k := 15295936652815, N0 := 77101596644650192956936711451320588785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (12899, 1), (111601878324592771224077821, 1)], hprime := hprime_10542, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597603359049, Q := 2405900689920, lo := 574108, hi := 1148212, k := 15294047242565, N0 := 77095661815071616182323861108618639035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (6497581, 1), (2148599597919398784585241, 1)], hprime := hprime_10543, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597483383373, Q := 2405789568000, lo := 574166, hi := 1148329, k := 15291779950265, N0 := 77088540321095699209247974368605329735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19935527, 1), (160352167702269525674890907, 1)], hprime := hprime_10544, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597303419859, Q := 2405622885120, lo := 574254, hi := 1148505, k := 15288379011815, N0 := 77077858696873954751483190404281109785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (83, 1), (9371, 1), (111443, 1), (1017859, 1), (398103995658689, 1)], hprime := hprime_10545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597283423913, Q := 2405604364800, lo := 574264, hi := 1148525, k := 15288001129765, N0 := 77076671895422807663720365974592918235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1044131761, 1), (27089559158174907934873, 1)], hprime := hprime_10546, heq := rfl },
  { C := 3380195, D := 1824768, P := 2597183444183, Q := 2405511763200, lo := 574313, hi := 1148623, k := 15286111719515, N0 := 77070738025220879114206031858528792485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (397, 1), (521, 1), (28411681, 1), (8117126026935643961, 1)], hprime := hprime_10547, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596983484723, Q := 2405326560000, lo := 574411, hi := 1148818, k := 15282332899015, N0 := 77058870970086056461676303788284700985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3195474641098322888728024208512739, 1)], hprime := hprime_10548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596803521209, Q := 2405159877120, lo := 574499, hi := 1148994, k := 15278931960565, N0 := 77048191401671415343408340309612961035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (349, 1), (919, 1), (3329, 1), (96529210713296043411061, 1)], hprime := hprime_10549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596703541479, Q := 2405067275520, lo := 574548, hi := 1149092, k := 15277042550315, N0 := 77042258627899941908292310452563491285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (911, 1), (113125801531724468820504652199, 1)], hprime := hprime_10550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596643553641, Q := 2405011714560, lo := 574577, hi := 1149151, k := 15275908904165, N0 := 77038699073280103358662522964235275035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (353, 1), (420163573519, 1), (936484803939864769, 1)], hprime := hprime_10551, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596443594181, Q := 2404826511360, lo := 574675, hi := 1149347, k := 15272130083665, N0 := 77026834485113804713528979476774159535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (678631, 1), (52884826393944451290322651, 1)], hprime := hprime_10552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596383606343, Q := 2404770950400, lo := 574704, hi := 1149405, k := 15270996437515, N0 := 77023275286833864076078640872625706485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (123794269597, 1), (25800859530197588655587, 1)], hprime := hprime_10553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596283626613, Q := 2404678348800, lo := 574753, hi := 1149503, k := 15269107027265, N0 := 77017343472439038866061127242214060735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2953, 1), (1081528134181505678479201698013, 1)], hprime := hprime_10554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596143654991, Q := 2404548706560, lo := 574822, hi := 1149641, k := 15266461852915, N0 := 77009039316036942862076014650292886285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15584016538933, 1), (204915607974664111523, 1)], hprime := hprime_10555, heq := rfl },
  { C := 3380195, D := 1824768, P := 2596043675261, Q := 2404456104960, lo := 574871, hi := 1149739, k := 15264572442665, N0 := 77003108049857345209257653149388568535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (863, 1), (770449, 1), (1869399803721401654603, 1)], hprime := hprime_10556, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595903703639, Q := 2404326462720, lo := 574939, hi := 1149876, k := 15261927268315, N0 := 76994804660956567785351353538777653285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1879, 1), (242744464500101487543401512103, 1)], hprime := hprime_10557, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595863711747, Q := 2404289422080, lo := 574959, hi := 1149915, k := 15261171504215, N0 := 76992432346360058369243712183743490985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3192719566508814363228020409858739, 1)], hprime := hprime_10558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595783727963, Q := 2404215340800, lo := 574998, hi := 1149994, k := 15259659976015, N0 := 76987687826810085048468259899576631985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2052857253409, 1), (1555160650177651068971, 1)], hprime := hprime_10559, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595743736071, Q := 2404178300160, lo := 575018, hi := 1150033, k := 15258904211915, N0 := 76985315621856621143800448970443935285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (5543839303, 1), (44296217503601056058581, 1)], hprime := hprime_10560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595683748233, Q := 2404122739200, lo := 575047, hi := 1150092, k := 15257770565765, N0 := 76981757382953328731448626592933306235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (562421, 1), (5675956085368883264758076309, 1)], hprime := hprime_10561, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845715797557, Q := 1709499617280, lo := 5750511, hi := 11501019, k := 1084926398465, N0 := 38923621817503543844748152478927220735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (3229, 1), (47161, 1), (456647, 1), (3604933, 1), (7006185149, 1)], hprime := hprime_10562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595663752287, Q := 2404104218880, lo := 575057, hi := 1150111, k := 15257392683715, N0 := 76980571321592738845904657538080007485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (857, 1), (300681919, 1), (6886763089, 1), (16503045133, 1)], hprime := hprime_10563, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595503784719, Q := 2403956056320, lo := 575136, hi := 1150268, k := 15254369627315, N0 := 76971083159637156295872396376958014285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3191834259159741086289545775532159, 1)], hprime := hprime_10564, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595303825259, Q := 2403770853120, lo := 575234, hi := 1150465, k := 15250590806815, N0 := 76959223779515519444130798119816514785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (107, 1), (311, 1), (347, 1), (252600001, 1), (37728403234662809, 1)], hprime := hprime_10565, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845695801611, Q := 1709481096960, lo := 5752452, hi := 11504901, k := 1084548516415, N0 := 38922778445481699964394179579104654785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (76871, 1), (1951196134463, 1), (10761011864870483, 1)], hprime := hprime_10566, heq := rfl },
  { C := 3380195, D := 1824768, P := 2595243837421, Q := 2403715292160, lo := 575263, hi := 1150524, k := 15249457160665, N0 := 76955666143648977344698043084763946535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (169553, 1), (15121009, 1), (1244706866364340789117, 1)], hprime := hprime_10567, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594943898231, Q := 2403437487360, lo := 575411, hi := 1150818, k := 15243788929915, N0 := 76937879197800528851232360200892593285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1820457131, 1), (93465385787, 1), (604867139537, 1)], hprime := hprime_10568, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594843918501, Q := 2403344885760, lo := 575460, hi := 1150917, k := 15241899519665, N0 := 76931950672697068984409759347524915535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (23731324289, 1), (31094625649, 1), (139460262299, 1)], hprime := hprime_10569, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594783930663, Q := 2403289324800, lo := 575489, hi := 1150976, k := 15240765873515, N0 := 76928393667278038575756029261405774485, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (431, 1), (1153, 1), (4597, 1), (58991, 1), (82480381607141477, 1)], hprime := hprime_10570, heq := rfl },
  { C := 3380195, D := 1824768, P := 193676429473, Q := 179383142400, lo := 575551, hi := 1151099, k := 1137459439165, N0 := 428585826548119219957205297250064835, pe := [(5, 1), (7, 1), (40272623, 1), (304060386877364889477120047, 1)], hprime := hprime_10571, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594643959041, Q := 2403159682560, lo := 575558, hi := 1151113, k := 15238120699165, N0 := 76920094307759183697263497802673720035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1367, 1), (2237, 1), (21287367759942483146210579, 1)], hprime := hprime_10572, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594543979311, Q := 2403067080960, lo := 575607, hi := 1151212, k := 15236231288915, N0 := 76914166467924758276939837111190202285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8641, 1), (2517121, 1), (8938185203, 1), (16405959094373, 1)], hprime := hprime_10573, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594463995527, Q := 2402992999680, lo := 575647, hi := 1151291, k := 15234719760715, N0 := 76909424360521786207840654196855586485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (419, 1), (2129, 1), (45605233, 1), (795862013, 1), (3396660629, 1)], hprime := hprime_10574, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594064076607, Q := 2402622593280, lo := 575844, hi := 1151684, k := 15227162119715, N0 := 76885716016367836091141348143211819485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (461183, 1), (1077023, 1), (6418892893225466880271, 1)], hprime := hprime_10575, heq := rfl },
  { C := 3380195, D := 1824768, P := 2594004088769, Q := 2402567032320, lo := 575873, hi := 1151743, k := 15226028473565, N0 := 76882160079968499419025964709631968035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (811, 1), (34788765098433680728334627363, 1)], hprime := hprime_10576, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593984092823, Q := 2402548512000, lo := 575883, hi := 1151763, k := 15225650591515, N0 := 76880974786109228113560808636088928485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (4967, 1), (94253, 1), (6599785433, 1), (12431809995551, 1)], hprime := hprime_10577, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593764137417, Q := 2402344788480, lo := 575992, hi := 1151980, k := 15221493888965, N0 := 76867937156693994066363159169573554235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3187557004217043087968615350179289, 1)], hprime := hprime_10578, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593684153633, Q := 2402270707200, lo := 576031, hi := 1152059, k := 15219982360765, N0 := 76863196474650613645981771791957991235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9836146473653, 1), (19061508466055456189, 1)], hprime := hprime_10579, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593584173903, Q := 2402178105600, lo := 576080, hi := 1152158, k := 15218092950515, N0 := 76857270827677098454454719618503785485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (11863, 1), (69067, 1), (222705713, 1), (25799574479359, 1)], hprime := hprime_10580, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593444202281, Q := 2402048463360, lo := 576149, hi := 1152296, k := 15215447776165, N0 := 76848975305664836476356253066323027035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (158269, 1), (7918143463, 1), (2542913516850063947, 1)], hprime := hprime_10581, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593344222551, Q := 2401955861760, lo := 576199, hi := 1152394, k := 15213558365915, N0 := 76843050206906548842028353022376149285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1321, 1), (85313, 1), (1663222594407241871067199, 1)], hprime := hprime_10582, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593284234713, Q := 2401900300800, lo := 576228, hi := 1152454, k := 15212424719765, N0 := 76839495257294621772871443421909488235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (835687, 1), (15939809, 1), (239205123617246874383, 1)], hprime := hprime_10583, heq := rfl },
  { C := 3380195, D := 1824768, P := 2593264238767, Q := 2401881780480, lo := 576238, hi := 1152473, k := 15212046837715, N0 := 76838310292364487001725778626070845485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1153, 1), (1777, 1), (1183933, 1), (1313550211550877744443, 1)], hprime := hprime_10584, heq := rfl },
  { C := 3380195, D := 1824768, P := 2592864319847, Q := 2401511374080, lo := 576436, hi := 1152868, k := 15204489196715, N0 := 76814612912515088029009515162573638485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5939, 1), (49559, 1), (246711534907, 1), (43866326318977, 1)], hprime := hprime_10585, heq := rfl },
  { C := 3380195, D := 1824768, P := 2592684356333, Q := 2401344691200, lo := 576525, hi := 1153046, k := 15201088258265, N0 := 76803950283950978428195352485678333735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (151, 1), (193, 1), (30952221403, 1), (72056660717114209, 1)], hprime := hprime_10586, heq := rfl },
  { C := 3380195, D := 1824768, P := 2592564380657, Q := 2401233569280, lo := 576584, hi := 1153165, k := 15198820965965, N0 := 76796842276069659362218608131545293235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (1617747270042721, 1), (2621232139186159, 1)], hprime := hprime_10587, heq := rfl },
  { C := 3380195, D := 1824768, P := 2592244445521, Q := 2400937244160, lo := 576742, hi := 1153481, k := 15192774853165, N0 := 76777889196484142687398136100412014035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (31491461, 1), (263971669043758145708243, 1)], hprime := hprime_10588, heq := rfl },
  { C := 3380195, D := 1824768, P := 2592184457683, Q := 2400881683200, lo := 576772, hi := 1153541, k := 15191641207015, N0 := 76774335754464091400538894856090504985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (41306471840789, 1), (77074497108425968951, 1)], hprime := hprime_10589, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591764542817, Q := 2400492756480, lo := 576980, hi := 1153957, k := 15183705683965, N0 := 76749463962827688132760645089770719235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (601, 1), (22777, 1), (1560381607173983150152093, 1)], hprime := hprime_10590, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591664563087, Q := 2400400154880, lo := 577029, hi := 1154056, k := 15181816273715, N0 := 76743542701575993398826809952375137485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (1391233, 1), (6431723, 1), (228129400678783819, 1)], hprime := hprime_10591, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591604575249, Q := 2400344593920, lo := 577059, hi := 1154115, k := 15180682627565, N0 := 76739990054468022069906339295839254035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (5592708784064350563181353793961, 1)], hprime := hprime_10592, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591584579303, Q := 2400326073600, lo := 577069, hi := 1154135, k := 15180304745515, N0 := 76738805857039205878839487481310870485, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (1795991, 1), (158869769, 1), (37300200143524459, 1)], hprime := hprime_10593, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591484599573, Q := 2400233472000, lo := 577119, hi := 1154234, k := 15178415335265, N0 := 76732885006948931812805016441045784735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3181956666263691968185984509269989, 1)], hprime := hprime_10594, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591304636059, Q := 2400066789120, lo := 577208, hi := 1154413, k := 15175014396815, N0 := 76722228052412427429002078304551324785, pe := [(5, 1), (7, 1), (13, 1), (17, 3), (53, 1), (109, 1), (947, 1), (2131, 1), (370917977, 1), (7936871827943, 1)], hprime := hprime_10595, heq := rfl },
  { C := 3380195, D := 1824768, P := 59817670001, Q := 55403136000, lo := 577215, hi := 1154426, k := 350295865805, N0 := 40883046180897548412793072838854195, pe := [(5, 1), (17, 1), (23, 1), (41, 2), (163, 1), (199, 1), (67529285849, 1), (5679314703493, 1)], hprime := hprime_10596, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591244648221, Q := 2400011228160, lo := 577238, hi := 1154472, k := 15173880750665, N0 := 76718675898698160901560844564572036535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (241, 1), (50902981914887, 1), (8942430380503063, 1)], hprime := hprime_10597, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591164664437, Q := 2399937146880, lo := 577277, hi := 1154552, k := 15172369222465, N0 := 76713939821662691961652335074818028735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51419, 1), (3352763, 1), (18452726292177665163437, 1)], hprime := hprime_10598, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591104676599, Q := 2399881585920, lo := 577307, hi := 1154611, k := 15171235576315, N0 := 76710387859823755079230804580166305285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (191, 1), (863, 1), (216836676803474439511915807, 1)], hprime := hprime_10599, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591064684707, Q := 2399844545280, lo := 577327, hi := 1154651, k := 15170479812215, N0 := 76708019930949066120716380261190766985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (244686581702894993925633200724703, 1)], hprime := hprime_10600, heq := rfl },
  { C := 3380195, D := 1824768, P := 2591044688761, Q := 2399826024960, lo := 577337, hi := 1154671, k := 15170101930165, N0 := 76706835980217102330389146904940681035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (229, 1), (2220669667, 1), (118018880481782435371, 1)], hprime := hprime_10601, heq := rfl },
  { C := 3380195, D := 1824768, P := 2590984700923, Q := 2399770464000, lo := 577367, hi := 1154730, k := 15168968284015, N0 := 76703284182842733715127362049141155985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (157, 1), (108131, 1), (49318235241570815741083, 1)], hprime := hprime_10602, heq := rfl },
  { C := 3380195, D := 1824768, P := 2590704757679, Q := 2399511179520, lo := 577506, hi := 1155008, k := 15163677935315, N0 := 76686710215722548165684017778932906285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167370625873222711711828230472261, 1)], hprime := hprime_10603, heq := rfl },
  { C := 3380195, D := 1824768, P := 2590684761733, Q := 2399492659200, lo := 577516, hi := 1155028, k := 15163300053265, N0 := 76685526429455152642516530061535018735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1080251915657, 1), (71798808161278860197, 1)], hprime := hprime_10604, heq := rfl },
  { C := 3380195, D := 1824768, P := 2590464806327, Q := 2399288935680, lo := 577625, hi := 1155247, k := 15159143350715, N0 := 76672505383550552200593232512616316485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (732073, 1), (12956387453, 1), (335207766152988731, 1)], hprime := hprime_10605, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589804940109, Q := 2398677765120, lo := 577953, hi := 1155903, k := 15146673243065, N0 := 76633448879241004316933080632898878535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67, 1), (15267898584233, 1), (72245130568675733, 1)], hprime := hprime_10606, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589664968487, Q := 2398548122880, lo := 578023, hi := 1156043, k := 15144028068715, N0 := 76625165445374509975075918536354702485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (151, 1), (8594961712199, 1), (22461397175268979, 1)], hprime := hprime_10607, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589564988757, Q := 2398455521280, lo := 578073, hi := 1156142, k := 15142138658465, N0 := 76619248981006056366634664532148240735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (227, 1), (263, 1), (60337, 1), (49566009541, 1), (936586187743, 1)], hprime := hprime_10608, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589485004973, Q := 2398381440000, lo := 578113, hi := 1156222, k := 15140627130265, N0 := 76614515973975861747041406967635269735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (113, 1), (89909, 1), (489263, 1), (4608949, 1), (1558145113619, 1)], hprime := hprime_10609, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589385025243, Q := 2398288838400, lo := 578162, hi := 1156322, k := 15138737720015, N0 := 76608599920768828806499517060559303985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1117, 1), (84017, 1), (94292134563234944269489, 1)], hprime := hprime_10610, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845395862421, Q := 1709203292160, lo := 5781735, hi := 11563466, k := 1078880285665, N0 := 38910128961584496873482890340780821535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1613523904689384071054650231838309, 1)], hprime := hprime_10611, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589305041459, Q := 2398214757120, lo := 578202, hi := 1156402, k := 15137226191815, N0 := 76603867242667770721225750773750729785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (852985249, 1), (250213030957, 1), (14883736890863, 1)], hprime := hprime_10612, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589245053621, Q := 2398159196160, lo := 578232, hi := 1156461, k := 15136092545665, N0 := 76600317830029641979780277681308081535, pe := [(5, 1), (7, 1), (13, 3), (29, 1), (53, 1), (397, 1), (3438356782451, 1), (474807047655047, 1)], hprime := hprime_10613, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589185065783, Q := 2398103635200, lo := 578262, hi := 1156521, k := 15134958899515, N0 := 76596768499623797371914677408291532485, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (2753, 1), (31021777181, 1), (279639588935258231, 1)], hprime := hprime_10614, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589145073891, Q := 2398066594560, lo := 578282, hi := 1156561, k := 15134203135415, N0 := 76594402325037836596437539903739443785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5095613557277, 1), (9303331116673248101, 1)], hprime := hprime_10615, heq := rfl },
  { C := 3380195, D := 1824768, P := 2589065090107, Q := 2397992513280, lo := 578322, hi := 1156641, k := 15132691607215, N0 := 76589670085508960556923095320536731985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40123, 1), (92503, 1), (855724008707833388207831, 1)], hprime := hprime_10616, heq := rfl },
  { C := 3380195, D := 1824768, P := 2588965110377, Q := 2397899911680, lo := 578372, hi := 1156741, k := 15130802196965, N0 := 76583754991678575841479721640098590235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1045691, 1), (12556056229, 1), (241875994584375551, 1)], hprime := hprime_10617, heq := rfl },
  { C := 3380195, D := 1824768, P := 2588665171187, Q := 2397622106880, lo := 578522, hi := 1157040, k := 15125133966215, N0 := 76566011080725490588147480922552484985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109484025653979123865025318227391, 1)], hprime := hprime_10618, heq := rfl },
  { C := 3380195, D := 1824768, P := 2588645175241, Q := 2397603586560, lo := 578532, hi := 1157060, k := 15124756084165, N0 := 76564828226423981912218551825317055035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61981, 1), (918353, 1), (537071273, 1), (3350273029451, 1)], hprime := hprime_10619, heq := rfl },
  { C := 3380195, D := 1824768, P := 2588345236051, Q := 2397325781760, lo := 578681, hi := 1157360, k := 15119087853415, N0 := 76547086508331806887682919625800261785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (15636709263255563578804541789353, 1)], hprime := hprime_10620, heq := rfl },
  { C := 3380195, D := 1824768, P := 2588185268483, Q := 2397177619200, lo := 578761, hi := 1157520, k := 15116064797015, N0 := 76537625099279329128969282384635874985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (63277, 1), (304890925217, 1), (164511907126217471, 1)], hprime := hprime_10621, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845335874583, Q := 1709147731200, lo := 5787628, hi := 11575253, k := 1077746639515, N0 := 38907599311501908656040250951394352485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (664253, 1), (537974917, 1), (723337687, 1), (6241809697, 1)], hprime := hprime_10622, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587945317131, Q := 2396955375360, lo := 578881, hi := 1157760, k := 15111530212415, N0 := 76523434082131067605297130781903950785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (244097781725804454952382432835943, 1)], hprime := hprime_10623, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587745357671, Q := 2396770172160, lo := 578981, hi := 1157960, k := 15107751391915, N0 := 76511609239568766857102116683724115285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2438876269, 1), (1300919136651033281987411, 1)], hprime := hprime_10624, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587565394157, Q := 2396603489280, lo := 579071, hi := 1158140, k := 15104350453465, N0 := 76500967662469395452735395779910205735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6179507, 1), (1966645682597, 1), (15355034246323, 1)], hprime := hprime_10625, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587505406319, Q := 2396547928320, lo := 579101, hi := 1158200, k := 15103216807315, N0 := 76497420634567506585106234450824434285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (167, 1), (719, 1), (212215433, 1), (19782422279008307, 1)], hprime := hprime_10626, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845295882691, Q := 1709110690560, lo := 5791564, hi := 11583125, k := 1076990875415, N0 := 38905912923798118807511754035928983785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3257, 1), (22446661, 1), (1161462619365644732693, 1)], hprime := hprime_10627, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587345438751, Q := 2396399765760, lo := 579182, hi := 1158360, k := 15100193750915, N0 := 76487962295520303146707849134901084285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (77239, 1), (494756023214200558122733907, 1)], hprime := hprime_10628, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587265454967, Q := 2396325684480, lo := 579222, hi := 1158440, k := 15098682222715, N0 := 76483233345282792450388317328742340485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (51993510158144405359828633514099, 1)], hprime := hprime_10629, heq := rfl },
  { C := 3380195, D := 1824768, P := 2587105487399, Q := 2396177521920, lo := 579302, hi := 1158601, k := 15095659166315, N0 := 76473775883379953103508575420030715285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1297, 1), (950706854759, 1), (2571808730926455233, 1)], hprime := hprime_10630, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586905527939, Q := 2395992318720, lo := 579402, hi := 1158801, k := 15091880345815, N0 := 76461954878324245255707626228402175785, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (83, 1), (14489, 1), (28411, 1), (746069, 1), (503592389102809, 1)], hprime := hprime_10631, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586845540101, Q := 2395936757760, lo := 579432, hi := 1158861, k := 15090746699665, N0 := 76458408754977481857457065913003495535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1187383, 1), (1094774651, 1), (2439059693192587273, 1)], hprime := hprime_10632, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586805548209, Q := 2395899717120, lo := 579452, hi := 1158902, k := 15089990935565, N0 := 76456044718430908555056621713529986035, pe := [(5, 1), (7, 3), (13, 1), (53, 2), (177907, 1), (236153, 1), (9884843, 1), (2939654780549, 1)], hprime := hprime_10633, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586685572533, Q := 2395788595200, lo := 579512, hi := 1159022, k := 15087723643265, N0 := 76448952828077279670734949966912388735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1117477, 1), (6311807, 1), (82012439, 1), (5480399815609, 1)], hprime := hprime_10634, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586545600911, Q := 2395658952960, lo := 579583, hi := 1159162, k := 15085078468915, N0 := 76440679371727926869902356627401582285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (50111, 1), (3720962396325368832167809457, 1)], hprime := hprime_10635, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586505609019, Q := 2395621912320, lo := 579603, hi := 1159203, k := 15084322704815, N0 := 76438315609288967346101488492681736785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (55849, 1), (182493773691105619001628581, 1)], hprime := hprime_10636, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586445621181, Q := 2395566351360, lo := 579633, hi := 1159263, k := 15083189058665, N0 := 76434770034157431505050080306790384535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3169594444708995708274935944714509, 1)], hprime := hprime_10637, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586385633343, Q := 2395510790400, lo := 579663, hi := 1159323, k := 15082055412515, N0 := 76431224541258179797578544940325131485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (151, 1), (257, 1), (281, 1), (3193932757215170742832387, 1)], hprime := hprime_10638, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586245661721, Q := 2395381148160, lo := 579733, hi := 1159464, k := 15079410238165, N0 := 76422952044285475221844467827452149035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229819, 1), (3492542609, 1), (564041240943549997, 1)], hprime := hprime_10639, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586205669829, Q := 2395344107520, lo := 579753, hi := 1159504, k := 15078654474065, N0 := 76420588555954129476643175757485967535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61156477, 1), (5945715229, 1), (512657867137469, 1)], hprime := hprime_10640, heq := rfl },
  { C := 3380195, D := 1824768, P := 2586065698207, Q := 2395214465280, lo := 579824, hi := 1159645, k := 15076009299715, N0 := 76412316634607413835968208380595679485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (59887, 1), (2300465403974554221310180039, 1)], hprime := hprime_10641, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585845742801, Q := 2395010741760, lo := 579934, hi := 1159866, k := 15071852597165, N0 := 76399318805617700441429003516312318035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (1307627, 1), (1502048560142812119883759, 1)], hprime := hprime_10642, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845215898907, Q := 1709036609280, lo := 5799452, hi := 11598902, k := 1075479347215, N0 := 38902540258033584621894590630899711985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (4567, 1), (511189159692014120194003487, 1)], hprime := hprime_10643, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585785754963, Q := 2394955180800, lo := 579965, hi := 1159926, k := 15070718951015, N0 := 76395774135041290069756196344108056985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (12243246359, 1), (3861985853563924418663, 1)], hprime := hprime_10644, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585705771179, Q := 2394881099520, lo := 580005, hi := 1160007, k := 15069207422815, N0 := 76391048035522962670872255611387418785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1896786217, 1), (289948126579, 1), (5759920773713, 1)], hprime := hprime_10645, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585645783341, Q := 2394825538560, lo := 580035, hi := 1160067, k := 15068073776665, N0 := 76387503556821881944219151684510722535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (102181754839809089435994397389539, 1)], hprime := hprime_10646, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585605791449, Q := 2394788497920, lo := 580055, hi := 1160107, k := 15067318012565, N0 := 76385140616705763756217011744051869035, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (157, 1), (1663, 1), (40574999789136620765235401, 1)], hprime := hprime_10647, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585585795503, Q := 2394769977600, lo := 580065, hi := 1160127, k := 15066940130515, N0 := 76383959160353085351145920577060125485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1643077, 1), (1927777834588297702076927507, 1)], hprime := hprime_10648, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585545803611, Q := 2394732936960, lo := 580085, hi := 1160168, k := 15066184366415, N0 := 76381596275058489918863695849552004785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (5227, 1), (2792474590966249382751251401, 1)], hprime := hprime_10649, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585285856313, Q := 2394492172800, lo := 580216, hi := 1160429, k := 15061271899765, N0 := 76366238411493364389477857331198628235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (901213, 1), (3513878048486532164687500253, 1)], hprime := hprime_10650, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585165880637, Q := 2394381050880, lo := 580277, hi := 1160550, k := 15059004607465, N0 := 76359150687575464939869741768836723735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3166458664216274722781245771048589, 1)], hprime := hprime_10651, heq := rfl },
  { C := 3380195, D := 1824768, P := 2585105892799, Q := 2394325489920, lo := 580307, hi := 1160611, k := 15057870961315, N0 := 76355606948964941415435493216794920285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5325139, 1), (8958041, 1), (66375785425500814141, 1)], hprime := hprime_10652, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584985917123, Q := 2394214368000, lo := 580367, hi := 1160731, k := 15055603669015, N0 := 76348519718440746767306614570989610985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1543, 1), (293122657119682330913971725539, 1)], hprime := hprime_10653, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584865941447, Q := 2394103246080, lo := 580428, hi := 1160852, k := 15053336376715, N0 := 76341432816845688653497227202888698485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (277, 1), (394089871798247988262894242583, 1)], hprime := hprime_10654, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584745965771, Q := 2393992124160, lo := 580488, hi := 1160973, k := 15051069084415, N0 := 76334346244179767074007331112492182785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (475435061, 1), (69867766817, 1), (135939803707, 1)], hprime := hprime_10655, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584685977933, Q := 2393936563200, lo := 580518, hi := 1161034, k := 15049935438265, N0 := 76330803081195232484632192296433073735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (2596622761803792991663108403231, 1)], hprime := hprime_10656, heq := rfl },
  { C := 3380195, D := 1824768, P := 1845155911069, Q := 1708981048320, lo := 5805383, hi := 11610763, k := 1074345701065, N0 := 38900010854647848805191569699791540535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (227, 1), (6325903, 1), (2873011162838450569879, 1)], hprime := hprime_10657, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584466022527, Q := 2393732839680, lo := 580629, hi := 1161256, k := 15045778735715, N0 := 76317812187128147688662261870417411485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32599207, 1), (128526449347, 1), (755334114627091, 1)], hprime := hprime_10658, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584386038743, Q := 2393658758400, lo := 580670, hi := 1161337, k := 15044267207515, N0 := 76313088499756821541454590507529016485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5039, 1), (286063, 1), (2195359848168049791388327, 1)], hprime := hprime_10659, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584346046851, Q := 2393621717760, lo := 580690, hi := 1161377, k := 15043511443415, N0 := 76310726710892681223570670039035551785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (730778819, 1), (4330244032972976709649361, 1)], hprime := hprime_10660, heq := rfl },
  { C := 3380195, D := 1824768, P := 2584166083337, Q := 2393455034880, lo := 580781, hi := 1161559, k := 15040110504965, N0 := 76300099113281612527782328437658506235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (1114480421113572090288313788751, 1)], hprime := hprime_10661, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583966123877, Q := 2393269831680, lo := 580882, hi := 1161761, k := 15036331684465, N0 := 76288291539498979831360606418959502735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (53826109, 1), (168403924969079757834029, 1)], hprime := hprime_10662, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583906136039, Q := 2393214270720, lo := 580912, hi := 1161821, k := 15035198038315, N0 := 76284749445534138978523814255439683285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46861, 1), (67505460746489083061756898419, 1)], hprime := hprime_10663, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583846148201, Q := 2393158709760, lo := 580942, hi := 1161882, k := 15034064392165, N0 := 76281207433801582259266894911345963035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (659, 1), (3178592510557, 1), (1510115002413510943, 1)], hprime := hprime_10664, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583686180633, Q := 2393010547200, lo := 581023, hi := 1162044, k := 15031041335765, N0 := 76271762471205931216527821555401416235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (9967, 1), (98079824819, 1), (104368798111455203, 1)], hprime := hprime_10665, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583606196849, Q := 2392936465920, lo := 581064, hi := 1162125, k := 15029529807565, N0 := 76267040209194196718037945729232074035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (51846541475915743019641503131669, 1)], hprime := hprime_10666, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583546209011, Q := 2392880904960, lo := 581094, hi := 1162185, k := 15028396161415, N0 := 76263498608623060666680390482268849785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (91775977, 1), (142982668952393293079387, 1)], hprime := hprime_10667, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583506217119, Q := 2392843864320, lo := 581114, hi := 1162226, k := 15027640397315, N0 := 76261137587260238928875282995085644285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (391370542891, 1), (8080307314252742917549, 1)], hprime := hprime_10668, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583366245497, Q := 2392714222080, lo := 581185, hi := 1162367, k := 15024995222965, N0 := 76252874300303357314086961657935772235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (20940739063593832893458074556639, 1)], hprime := hprime_10669, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583206277929, Q := 2392566059520, lo := 581266, hi := 1162529, k := 15021972166565, N0 := 76243431091996434454385175116414675035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (10627203363701, 1), (637058469503539927, 1)], hprime := hprime_10670, heq := rfl },
  { C := 3380195, D := 1824768, P := 2583006318469, Q := 2392380856320, lo := 581367, hi := 1162732, k := 15018193346065, N0 := 76231627903935622215556670133774295535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (251912599483, 1), (965283063145470588971, 1)], hprime := hprime_10671, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582846350901, Q := 2392232693760, lo := 581448, hi := 1162894, k := 15015170289665, N0 := 76222186011345245493132848703070785535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (349, 1), (14177, 1), (95233, 1), (291654757985124495487, 1)], hprime := hprime_10672, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582786363063, Q := 2392177132800, lo := 581479, hi := 1162955, k := 15014036643515, N0 := 76218645452383041800453682502171484485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (408207484913, 1), (7742710054850252129303, 1)], hprime := hprime_10673, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582766367117, Q := 2392158612480, lo := 581489, hi := 1162975, k := 15013658761465, N0 := 76217465284336148154800598839521961735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18313, 1), (172586864999321751267858998453, 1)], hprime := hprime_10674, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582666387387, Q := 2392066010880, lo := 581540, hi := 1163076, k := 15011769351215, N0 := 76211564581155486815834968558651179985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (164387, 1), (213882026909, 1), (470607108684563, 1)], hprime := hprime_10675, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582646391441, Q := 2392047490560, lo := 581550, hi := 1163096, k := 15011391469165, N0 := 76210384467930115925901800108952390035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (132242701, 1), (23897648851550816938775909, 1)], hprime := hprime_10676, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582466427927, Q := 2391880807680, lo := 581641, hi := 1163279, k := 15007990530715, N0 := 76199763860063198584402648158793776485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (107, 1), (157, 1), (1621, 1), (4583, 1), (212766424616593544533, 1)], hprime := hprime_10677, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582306460359, Q := 2391732645120, lo := 581722, hi := 1163441, k := 15004967474315, N0 := 76190323941047641067895774394316647285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54121657, 1), (1813572521, 1), (32188930148812247, 1)], hprime := hprime_10678, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582246472521, Q := 2391677084160, lo := 581753, hi := 1163502, k := 15003833828165, N0 := 76186784122175994577435463568252239035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (3100403310444942101621562836411, 1)], hprime := hprime_10679, heq := rfl },
  { C := 3380195, D := 1824768, P := 2582006521169, Q := 2391454840320, lo := 581874, hi := 1163746, k := 14999299243565, N0 := 76172625669012249951392948458255598035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2579, 1), (1224786293559147765789007619771, 1)], hprime := hprime_10680, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581886545493, Q := 2391343718400, lo := 581935, hi := 1163868, k := 14997031951265, N0 := 76165546935824082439850927819813872735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (34421004391, 1), (400693481841525283351, 1)], hprime := hprime_10681, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581806561709, Q := 2391269637120, lo := 581976, hi := 1163949, k := 14995520423065, N0 := 76160827963103713284555964770688498535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2749, 1), (5039, 1), (1157334943763727605503427, 1)], hprime := hprime_10682, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581586606303, Q := 2391065913600, lo := 582088, hi := 1164172, k := 14991363720515, N0 := 76147851541918635998643650563666295485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (138239, 1), (1694536915157, 1), (709471851698047, 1)], hprime := hprime_10683, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581446634681, Q := 2390936271360, lo := 582159, hi := 1164315, k := 14988718546165, N0 := 76139594394972303024485833076998497035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (3793, 1), (20563, 1), (183173102257919435121631, 1)], hprime := hprime_10684, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581206683329, Q := 2390714027520, lo := 582281, hi := 1164559, k := 14984183961565, N0 := 76125440327530378856036535003060480035, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (43, 1), (53, 1), (17805770075712252700299942281, 1)], hprime := hprime_10685, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581086707653, Q := 2390602905600, lo := 582342, hi := 1164681, k := 14981916669265, N0 := 76118363787203121573291122882648066735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (7323604921622477135928925530619, 1)], hprime := hprime_10686, heq := rfl },
  { C := 3380195, D := 1824768, P := 2581046715761, Q := 2390565864960, lo := 582362, hi := 1164722, k := 14981160905165, N0 := 76116005013522732820002539126444906035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1470941, 1), (211509161543, 1), (10145285726873443, 1)], hprime := hprime_10687, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580906744139, Q := 2390436222720, lo := 582434, hi := 1164864, k := 14978515730815, N0 := 76107749593454366651022050847725190785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (71287, 1), (7007831, 1), (14380423, 1), (439314962425789, 1)], hprime := hprime_10688, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580786768463, Q := 2390325100800, lo := 582495, hi := 1164986, k := 14976248438515, N0 := 76100673875449950704075366921573769485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5517860402474419, 1), (81701962261238483, 1)], hprime := hprime_10689, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580746776571, Q := 2390288060160, lo := 582515, hi := 1165027, k := 14975492674415, N0 := 76098315375877175729386359230124272785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (133925963, 1), (462619799, 1), (50932944378000007, 1)], hprime := hprime_10690, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580666792787, Q := 2390213978880, lo := 582556, hi := 1165109, k := 14973981146215, N0 := 76093598486374671291448174273126744985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (6635903, 1), (36577791059966299693604401, 1)], hprime := hprime_10691, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580606804949, Q := 2390158417920, lo := 582586, hi := 1165170, k := 14972847500065, N0 := 76090060915185457785504387178042381535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (149759, 1), (146661919, 1), (951378699101973379, 1)], hprime := hprime_10692, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580566813057, Q := 2390121377280, lo := 582607, hi := 1165210, k := 14972091735965, N0 := 76087702580077251077975125125445083235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14251, 1), (34543, 1), (6409465468991543510200573, 1)], hprime := hprime_10693, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580546817111, Q := 2390102856960, lo := 582617, hi := 1165231, k := 14971713853915, N0 := 76086523426228528413140472902384117285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (61, 1), (27381287, 1), (2832115416303150366511, 1)], hprime := hprime_10694, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580486829273, Q := 2390047296000, lo := 582648, hi := 1165292, k := 14970580207765, N0 := 76082986019503883174356431446151952235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (54517, 1), (13455449118053, 1), (18947166784907, 1)], hprime := hprime_10695, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580146898191, Q := 2389732450560, lo := 582821, hi := 1165639, k := 14964156212915, N0 := 76062942268007371566644460894440446285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1439, 1), (2237, 1), (4421, 1), (1977821, 1), (3163577, 1), (2724769793, 1)], hprime := hprime_10696, heq := rfl },
  { C := 3380195, D := 1824768, P := 2580086910353, Q := 2389676889600, lo := 582851, hi := 1165700, k := 14963022566765, N0 := 76059405409497953885059571567715609235, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (23, 1), (53, 1), (149, 1), (10327651, 1), (748864150211490411503, 1)], hprime := hprime_10697, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579786971163, Q := 2389399084800, lo := 583005, hi := 1166006, k := 14957354336015, N0 := 76041722350435127480833217225482911985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3153295556725487351475563641944139, 1)], hprime := hprime_10698, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579706987379, Q := 2389325003520, lo := 583045, hi := 1166088, k := 14955842807815, N0 := 76037007215221351225932319082908833785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3153100029658774672441730005511459, 1)], hprime := hprime_10699, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579666995487, Q := 2389287962880, lo := 583066, hi := 1166129, k := 14955087043715, N0 := 76034649702435985854201785224572527485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (450428895485536482060376086161977, 1)], hprime := hprime_10700, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579407048189, Q := 2389047198720, lo := 583199, hi := 1166394, k := 14950174577065, N0 := 76019326760180855718401937355835944535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2971, 1), (168109, 1), (3097319, 1), (119869385306726597, 1)], hprime := hprime_10701, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579367056297, Q := 2389010158080, lo := 583219, hi := 1166435, k := 14949418812965, N0 := 76016969521503104125270979562253302235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (50384264221, 1), (4812658133820780528193, 1)], hprime := hprime_10702, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579347060351, Q := 2388991637760, lo := 583229, hi := 1166456, k := 14949040930915, N0 := 76015790915869609017635479468699664285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (277, 1), (383, 1), (958465125611485084234599379, 1)], hprime := hprime_10703, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579287072513, Q := 2388936076800, lo := 583260, hi := 1166517, k := 14947907284765, N0 := 76012255153790646450448894400989483235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (422750039, 1), (2716579601, 1), (11985461945819, 1)], hprime := hprime_10704, heq := rfl },
  { C := 3380195, D := 1824768, P := 2579007129269, Q := 2388676792320, lo := 583403, hi := 1166803, k := 14942616936065, N0 := 75995756018049022458689815808531505535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21929, 1), (153271793833, 1), (937607355536179637, 1)], hprime := hprime_10705, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578947141431, Q := 2388621231360, lo := 583434, hi := 1166865, k := 14941483289915, N0 := 75992220721953003315122510050902553285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (416693087731, 1), (7562503237186272001789, 1)], hprime := hprime_10706, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844855971879, Q := 1708703243520, lo := 5835226, hi := 11670449, k := 1068677470315, N0 := 38887365071203431725374557335642171285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (14270618871301940636725776500743, 1)], hprime := hprime_10707, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578687194133, Q := 2388380467200, lo := 583567, hi := 1167131, k := 14936570823265, N0 := 75976902055776648125476048792323128735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7649, 1), (3566353187, 1), (16499366271794094929, 1)], hprime := hprime_10708, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578507230619, Q := 2388213784320, lo := 583659, hi := 1167315, k := 14933169884815, N0 := 75966297729901989232791715088532156785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3150167851125937766236438527411659, 1)], hprime := hprime_10709, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578407250889, Q := 2388121182720, lo := 583710, hi := 1167418, k := 14931280474565, N0 := 75960406757541617034111035106416447035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (639361, 1), (3515764303, 1), (200187096969421489, 1)], hprime := hprime_10710, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578267279267, Q := 2387991540480, lo := 583782, hi := 1167561, k := 14928635300215, N0 := 75952159779987755245997489622109582985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1695319, 1), (265401511801414649298482483, 1)], hprime := hprime_10711, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578167299537, Q := 2387898938880, lo := 583833, hi := 1167664, k := 14926745889965, N0 := 75946269355842610604515961769501201235, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (953, 1), (9154172172993529456569788033, 1)], hprime := hprime_10712, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578147303591, Q := 2387880418560, lo := 583844, hi := 1167684, k := 14926368007915, N0 := 75945091298424343054079613805454891285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (15281346823, 1), (194238549322426111453, 1)], hprime := hprime_10713, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578107311699, Q := 2387843377920, lo := 583864, hi := 1167725, k := 14925612243815, N0 := 75942735210998569331066875483837637785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (1665357356633138197008953012449, 1)], hprime := hprime_10714, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578087315753, Q := 2387824857600, lo := 583874, hi := 1167746, k := 14925234361765, N0 := 75941557180991063158490485126266694235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1783, 1), (1186181, 1), (249698959, 1), (5963115119278477, 1)], hprime := hprime_10715, heq := rfl },
  { C := 3380195, D := 1824768, P := 2578047323861, Q := 2387787816960, lo := 583895, hi := 1167787, k := 14924478597665, N0 := 75939201148386812191197662017600173535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2753, 1), (21815622141139, 1), (3084295799549431, 1)], hprime := hprime_10716, heq := rfl },
  { C := 3380195, D := 1824768, P := 2577847364401, Q := 2387602613760, lo := 583997, hi := 1167992, k := 14920699777165, N0 := 75927421533580784911932698603774898035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (449793676334117975841549116458487, 1)], hprime := hprime_10717, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844795984041, Q := 1708647682560, lo := 5841233, hi := 11682462, k := 1067543824165, N0 := 38884836161211400710150773321090595035, pe := [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (331, 1), (503, 1), (743, 1), (79613, 1), (170373026187910087, 1)], hprime := hprime_10718, heq := rfl },
  { C := 3380195, D := 1824768, P := 2577447445481, Q := 2387232207360, lo := 584203, hi := 1168402, k := 14913142136165, N0 := 75903865045044868139398532423660987035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3147578894673226959958471176598009, 1)], hprime := hprime_10719, heq := rfl },
  { C := 3380195, D := 1824768, P := 2577387457643, Q := 2387176646400, lo := 584233, hi := 1168464, k := 14912008490015, N0 := 75900331886988236468907919971110613985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (4139, 1), (9161843940521909191531267147, 1)], hprime := hprime_10720, heq := rfl },
  { C := 3380195, D := 1824768, P := 2577307473859, Q := 2387102565120, lo := 584275, hi := 1168546, k := 14910496961815, N0 := 75895621137496280671600238864595159785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (480864421, 1), (28580598964516346819051, 1)], hprime := hprime_10721, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576787579263, Q := 2386621036800, lo := 584542, hi := 1169081, k := 14900672028515, N0 := 75865004829197547110894800514042339485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (9343, 1), (345011, 1), (4049653732006115583323, 1)], hprime := hprime_10722, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576647607641, Q := 2386491394560, lo := 584614, hi := 1169225, k := 14898026854165, N0 := 75856763032277585738313242653579725035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (311, 1), (449, 1), (1185623255608894332286753349, 1)], hprime := hprime_10723, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576607615749, Q := 2386454353920, lo := 584634, hi := 1169266, k := 14897271090065, N0 := 75854408315389880908298384655730791535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (73529, 1), (42779420700534582763634781821, 1)], hprime := hprime_10724, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576587619803, Q := 2386435833600, lo := 584645, hi := 1169287, k := 14896893208015, N0 := 75853230970651409182220934460044007985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (2591, 1), (1591090442922459438729892783, 1)], hprime := hprime_10725, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576547627911, Q := 2386398792960, lo := 584665, hi := 1169328, k := 14896137443915, N0 := 75850876308585227107925991675145807285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (139721, 1), (1003137481, 1), (22441464420499145159, 1)], hprime := hprime_10726, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844735996203, Q := 1708592121600, lo := 5847252, hi := 11694501, k := 1066410178015, N0 := 38882307333451653828506862125965117985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8039, 1), (200568503341212902817749899501, 1)], hprime := hprime_10727, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576367664397, Q := 2386232110080, lo := 584758, hi := 1169513, k := 14892736505465, N0 := 75840280781564970508288049649947449735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (4645409430719859419815259271257, 1)], hprime := hprime_10728, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576347668451, Q := 2386213589760, lo := 584768, hi := 1169534, k := 14892358623415, N0 := 75839103546469544293650429880162131785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (521, 1), (3989, 1), (10453, 1), (274696166892198285181, 1)], hprime := hprime_10729, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576187700883, Q := 2386065427200, lo := 584851, hi := 1169699, k := 14889335567015, N0 := 75829685994635271110868962999583984985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (28627, 1), (20505491803831, 1), (34119786979171, 1)], hprime := hprime_10730, heq := rfl },
  { C := 3380195, D := 1824768, P := 2576047729261, Q := 2385935784960, lo := 584923, hi := 1169843, k := 14886690392665, N0 := 75821446116468606188484437592397018535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (107, 1), (109, 1), (281, 1), (18436314431, 1), (1210167929451391, 1)], hprime := hprime_10731, heq := rfl },
  { C := 3380195, D := 1824768, P := 2575867765747, Q := 2385769102080, lo := 585016, hi := 1170028, k := 14883289454215, N0 := 75810852645255452928343316052851140985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (19663121, 1), (458106270350511794834191, 1)], hprime := hprime_10732, heq := rfl },
  { C := 3380195, D := 1824768, P := 2575747790071, Q := 2385657980160, lo := 585078, hi := 1170152, k := 14881022161915, N0 := 75803790742274771422815265790284385285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (1267012577, 1), (5289929561194328774443, 1)], hprime := hprime_10733, heq := rfl },
  { C := 3380195, D := 1824768, P := 2575587822503, Q := 2385509817600, lo := 585160, hi := 1170317, k := 14877999105515, N0 := 75794375383301408468830407427735550485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (108380640727693320753044545786691, 1)], hprime := hprime_10734, heq := rfl },
  { C := 3380195, D := 1824768, P := 2575387863043, Q := 2385324614400, lo := 585263, hi := 1170524, k := 14874220285015, N0 := 75782607006907546112148062668810498985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (68111, 1), (46138664392990476369156235549, 1)], hprime := hprime_10735, heq := rfl },
  { C := 3380195, D := 1824768, P := 2575087923853, Q := 2385046809600, lo := 585418, hi := 1170833, k := 14868552054265, N0 := 75764956155489338693371895935133321735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (33161, 1), (496182607, 1), (2145467539444032563, 1)], hprime := hprime_10736, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574867968447, Q := 2384843086080, lo := 585532, hi := 1171061, k := 14864395351715, N0 := 75752013504362278930927352905762523485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (7912548917248666150067800950187, 1)], hprime := hprime_10737, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574668008987, Q := 2384657882880, lo := 585635, hi := 1171268, k := 14860616531215, N0 := 75740248417259781917439920923881439985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (917783, 1), (3422153216954128574605751533, 1)], hprime := hprime_10738, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574508041419, Q := 2384509720320, lo := 585718, hi := 1171433, k := 14857593474815, N0 := 75730837005436057375288957893785366785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16349, 1), (192085373650396226238277707191, 1)], hprime := hprime_10739, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574488045473, Q := 2384491200000, lo := 585728, hi := 1171454, k := 14857215592765, N0 := 75729660620074233874310023924736407235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (347, 1), (52727, 1), (268637, 1), (468752821, 1), (6281259709, 1)], hprime := hprime_10740, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574448053581, Q := 2384454159360, lo := 585749, hi := 1171495, k := 14856459828665, N0 := 75727307876761348250212113593113854535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (11701, 1), (31651051, 1), (139003040997413288119, 1)], hprime := hprime_10741, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574368069797, Q := 2384380078080, lo := 585791, hi := 1171578, k := 14854948300465, N0 := 75722602499778622513456123355770214735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (39093569, 1), (4227458412337696122171799, 1)], hprime := hprime_10742, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574208102229, Q := 2384231915520, lo := 585873, hi := 1171744, k := 14851925244065, N0 := 75713192184385353085703464584688797535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (557, 1), (91813, 1), (8770550982161657666555507, 1)], hprime := hprime_10743, heq := rfl },
  { C := 3380195, D := 1824768, P := 2574068130607, Q := 2384102273280, lo := 585946, hi := 1171889, k := 14849280069715, N0 := 75704958638104566448969146273311469485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (83, 1), (311, 1), (738174081833, 1), (3362356096445659, 1)], hprime := hprime_10744, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573948154931, Q := 2383991151360, lo := 586008, hi := 1172013, k := 14847012777415, N0 := 75697901669060932958233465176310665785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (463579, 1), (6771311928282878643605888921, 1)], hprime := hprime_10745, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573908163039, Q := 2383954110720, lo := 586029, hi := 1172055, k := 14846257013315, N0 := 75695549419141752135614791761244708285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (241, 1), (1049, 1), (74933, 1), (119121539712671223317, 1)], hprime := hprime_10746, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573848175201, Q := 2383898549760, lo := 586060, hi := 1172117, k := 14845123367165, N0 := 75692021112789884346336675654834188035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (863, 1), (2243, 1), (393611, 1), (1365563, 1), (1705359580853, 1)], hprime := hprime_10747, heq := rfl },
  { C := 3380195, D := 1824768, P := 135304226087, Q := 125318793600, lo := 586187, hi := 1172371, k := 780221622635, N0 := 209173649635051479150458381517641365, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (269, 1), (28816084769, 1), (2578579277975807401, 1)], hprime := hprime_10748, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573548236011, Q := 2383620744960, lo := 586215, hi := 1172428, k := 14839455136415, N0 := 75674380814514807403644187414173074785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6521, 1), (3045181099, 1), (158028087488753447321, 1)], hprime := hprime_10749, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573488248173, Q := 2383565184000, lo := 586247, hi := 1172490, k := 14838321490265, N0 := 75670853001556644415845308224319149735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1332202919, 1), (2355434231845528935809531, 1)], hprime := hprime_10750, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573468252227, Q := 2383546663680, lo := 586257, hi := 1172511, k := 14837943608215, N0 := 75669677082177764338485653565351418985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (43, 1), (53, 1), (89, 1), (7537, 1), (2653345351667621820161321, 1)], hprime := hprime_10751, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573288288713, Q := 2383379980800, lo := 586350, hi := 1172698, k := 14834542669765, N0 := 75659094218929264310148125731772338235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2287, 1), (105397, 1), (3898771, 1), (196382511134500393, 1)], hprime := hprime_10752, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573188308983, Q := 2383287379200, lo := 586402, hi := 1172801, k := 14832653259515, N0 := 75653215170250091480549004566441012485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8641, 1), (15785134340269938358258412273, 1)], hprime := hprime_10753, heq := rfl },
  { C := 3380195, D := 1824768, P := 2573008345469, Q := 2383120696320, lo := 586496, hi := 1172988, k := 14829252321065, N0 := 75642633458253569322329696204827320535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (491, 1), (343596789723349, 1), (641136919778119, 1)], hprime := hprime_10754, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572988349523, Q := 2383102176000, lo := 586506, hi := 1173009, k := 14828874439015, N0 := 75641457758160780267849702397662520985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1428084703, 1), (2196436522031385902213213, 1)], hprime := hprime_10755, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572868373847, Q := 2382991054080, lo := 586568, hi := 1173134, k := 14826607146715, N0 := 75634403749479375585989442800001288485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (9626659367439197, 1), (25061852181036799, 1)], hprime := hprime_10756, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572688410333, Q := 2382824371200, lo := 586662, hi := 1173321, k := 14823206208265, N0 := 75623823353199399565048099549205183735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (209147, 1), (1750999, 1), (3544325989, 1), (83310965873, 1)], hprime := hprime_10757, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572588430603, Q := 2382731769600, lo := 586714, hi := 1173425, k := 14821316798015, N0 := 75617945675058295628446858707642177985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (6284012825573044960204203447961, 1)], hprime := hprime_10758, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572448458981, Q := 2382602127360, lo := 586787, hi := 1173570, k := 14818671623665, N0 := 75609717309411409407244528020109099535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (13859249, 1), (180222369527, 1), (407163117001, 1)], hprime := hprime_10759, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572408467089, Q := 2382565086720, lo := 586808, hi := 1173612, k := 14817915859565, N0 := 75607366430030297477623734928811462035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 2), (455114486890384993722612745081, 1)], hprime := hprime_10760, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572348479251, Q := 2382509525760, lo := 586839, hi := 1173674, k := 14816782213415, N0 := 75603840179485533027842439308053421785, pe := [(5, 1), (7, 1), (13, 4), (53, 1), (797, 1), (1790474791249032762511746851, 1)], hprime := hprime_10761, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572288491413, Q := 2382453964800, lo := 586870, hi := 1173737, k := 14815648567265, N0 := 75600314011173052711641016506721480735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (153649, 1), (222504809, 1), (91699547629575229229, 1)], hprime := hprime_10762, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572208507629, Q := 2382379883520, lo := 586912, hi := 1173820, k := 14814137039065, N0 := 75595612581339965386718921601830602535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13309597321533547, 1), (235529010852813047, 1)], hprime := hprime_10763, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844516040797, Q := 1708388398080, lo := 5869433, hi := 11738863, k := 1062253475465, N0 := 38873035668542123960884766310039439735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24109, 1), (1094514947, 1), (61088617516985036843, 1)], hprime := hprime_10764, heq := rfl },
  { C := 3380195, D := 1824768, P := 2572108527899, Q := 2382287281920, lo := 586964, hi := 1173924, k := 14812247628815, N0 := 75589735999629316564515985019282252785, pe := [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (14560231223, 1), (151500202225582870273, 1)], hprime := hprime_10765, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571968556277, Q := 2382157639680, lo := 587037, hi := 1174070, k := 14809602454465, N0 := 75581509168985067503471280294369692735, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (83, 1), (241, 1), (5839, 1), (72330384429575421780227, 1)], hprime := hprime_10766, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571868576547, Q := 2382065038080, lo := 587089, hi := 1174174, k := 14807713044215, N0 := 75575633135489646238467495841328670985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2087, 1), (848227, 1), (188638421, 1), (9384903987781291, 1)], hprime := hprime_10767, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844496044851, Q := 1708369877760, lo := 5871458, hi := 11742913, k := 1061875593415, N0 := 38872192844735507637729945539724201785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1543, 1), (261563, 1), (307231814716121309754427, 1)], hprime := hprime_10768, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571688613033, Q := 2381898355200, lo := 587182, hi := 1174362, k := 14804312105765, N0 := 75565056850823876896519793561837526235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (109, 1), (383, 1), (3559, 1), (3767, 1), (12893, 1), (13458283, 1), (51790867, 1)], hprime := hprime_10769, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571668617087, Q := 2381879834880, lo := 587193, hi := 1174383, k := 14803934223715, N0 := 75563881753767838154958867097130787485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6089957, 1), (2752417458547, 1), (186938375097841, 1)], hprime := hprime_10770, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571368677897, Q := 2381602030080, lo := 587349, hi := 1174695, k := 14798265992965, N0 := 75546256394357712145943274385544362235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16587041, 1), (188867296542316422554702329, 1)], hprime := hprime_10771, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571248702221, Q := 2381490908160, lo := 587412, hi := 1174821, k := 14795998700665, N0 := 75539206826219650677396147036892486535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16563731, 1), (55097981, 1), (201902817274791307, 1)], hprime := hprime_10772, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571188714383, Q := 2381435347200, lo := 587443, hi := 1174883, k := 14794865054515, N0 := 75535682165499046143492392591705697485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8221, 1), (381013392475831750340813830859, 1)], hprime := hprime_10773, heq := rfl },
  { C := 3380195, D := 1824768, P := 2571088734653, Q := 2381342745600, lo := 587495, hi := 1174988, k := 14792975644265, N0 := 75529807913703114439385852559563491735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (746574473849, 1), (4195251265587160363061, 1)], hprime := hprime_10774, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570888775193, Q := 2381157542400, lo := 587600, hi := 1175196, k := 14789196823765, N0 := 75518060095380285477671712657163240235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (3166410867683866738044331002301, 1)], hprime := hprime_10775, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570708811679, Q := 2380990859520, lo := 587694, hi := 1175384, k := 14785795885315, N0 := 75507487840096438681137778529550956285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (70382537317, 1), (6355354726118654859461, 1)], hprime := hprime_10776, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570548844111, Q := 2380842696960, lo := 587777, hi := 1175552, k := 14782772828915, N0 := 75498090901154721649044431718448342285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49052483, 1), (63824542098556471730850773, 1)], hprime := hprime_10777, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570468860327, Q := 2380768615680, lo := 587819, hi := 1175635, k := 14781261300715, N0 := 75493392650969954155877419164699966485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8243, 1), (77319621917339, 1), (4911867636492407, 1)], hprime := hprime_10778, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570408872489, Q := 2380713054720, lo := 587850, hi := 1175698, k := 14780127654565, N0 := 75489869059269043358512011372052467035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (227, 1), (161627, 1), (433107206953422239531893, 1)], hprime := hprime_10779, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570248904921, Q := 2380564892160, lo := 587934, hi := 1175865, k := 14777104598165, N0 := 75480473216757781440816968819964509035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (65479, 1), (47801916595163645723317464271, 1)], hprime := hprime_10780, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570168921137, Q := 2380490810880, lo := 587976, hi := 1175949, k := 14775593069965, N0 := 75475775514788241504849108395723461235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (131, 1), (17906509, 1), (11807546195392532656007, 1)], hprime := hprime_10781, heq := rfl },
  { C := 3380195, D := 1824768, P := 57554593001, Q := 53307072000, lo := 588056, hi := 1176109, k := 330829576805, N0 := 37848112227546973053675208175863195, pe := [(5, 1), (7, 1), (13, 1), (1039, 1), (2902951, 1), (27578940211460939127461, 1)], hprime := hprime_10782, heq := rfl },
  { C := 3380195, D := 1824768, P := 2570008953569, Q := 2380342648320, lo := 588060, hi := 1176116, k := 14772570013565, N0 := 75466380549421343678672709250847228035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (349, 1), (11344362800279, 1), (8685990071834969, 1)], hprime := hprime_10783, heq := rfl },
  { C := 3380195, D := 1824768, P := 1844396065121, Q := 1708277276160, lo := 5881605, hi := 11763207, k := 1059986183165, N0 := 38867978862756232911255629720524844035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (947, 1), (126831011, 1), (1917040192140803477311, 1)], hprime := hprime_10784, heq := rfl },
  { C := 3380195, D := 1824768, P := 2569649026541, Q := 2380009282560, lo := 588248, hi := 1176493, k := 14765768136665, N0 := 75445244015385211042852504479954282535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (750234371, 1), (4170111280345654725036479, 1)], hprime := hprime_10785, heq := rfl },
  { C := 3380195, D := 1824768, P := 2569509054919, Q := 2379879640320, lo := 588322, hi := 1176640, k := 14763122962315, N0 := 75437025051629477427615632813471879285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (109, 1), (4582045229, 1), (272322534989555256953, 1)], hprime := hprime_10786, heq := rfl },
  { C := 3380195, D := 1824768, P := 2569289099513, Q := 2379675916800, lo := 588437, hi := 1176871, k := 14758966259765, N0 := 75424110441711307215907721208400908235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15497, 1), (185567189953961, 1), (1087612289352217, 1)], hprime := hprime_10787, heq := rfl },
  { C := 3380195, D := 1824768, P := 2569149127891, Q := 2379546274560, lo := 588510, hi := 1177018, k := 14756321085415, N0 := 75415892629207551470789069013883893785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (184234394660593, 1), (150219549178462051, 1)], hprime := hprime_10788, heq := rfl },
  { C := 3380195, D := 1824768, P := 2569049148161, Q := 2379453672960, lo := 588563, hi := 1177123, k := 14754431675165, N0 := 75410023037241054002875322082553976035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (67, 1), (10903, 1), (96847, 1), (101147087798999072231, 1)], hprime := hprime_10789, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568869184647, Q := 2379286990080, lo := 588657, hi := 1177311, k := 14751030736715, N0 := 75399458347327347495689687342142818485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (183921304404940414181287427503367, 1)], hprime := hprime_10790, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568789200863, Q := 2379212908800, lo := 588699, hi := 1177395, k := 14749519208515, N0 := 75394763167147854322837926713635479485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (3409569355143643, 1), (17301291224765641, 1)], hprime := hprime_10791, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568509257619, Q := 2378953624320, lo := 588846, hi := 1177690, k := 14744228859815, N0 := 75378331187771606087974983985825181785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2194903, 1), (1424111258925762017871425653, 1)], hprime := hprime_10792, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568489261673, Q := 2378935104000, lo := 588857, hi := 1177711, k := 14743850977765, N0 := 75377157543485920372991810664312862235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15199, 1), (4284682203811, 1), (47997526748905901, 1)], hprime := hprime_10793, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568369285997, Q := 2378823982080, lo := 588920, hi := 1177837, k := 14741583685465, N0 := 75370115869647135728112473980566509735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (15080152229, 1), (106667812896686355887, 1)], hprime := hprime_10794, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568249310321, Q := 2378712860160, lo := 588983, hi := 1177963, k := 14739316393165, N0 := 75363074524737487617552628574524554035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (521, 1), (34349110811, 1), (630432146188942607, 1)], hprime := hprime_10795, heq := rfl },
  { C := 3380195, D := 1824768, P := 2568209318429, Q := 2378675819520, lo := 589004, hi := 1178005, k := 14738560629065, N0 := 75360727482862968588325900389778212535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (705259, 1), (575074807, 1), (7705216333466228593, 1)], hprime := hprime_10796, heq := rfl },
  { C := 3380195, D := 1824768, P := 2567789403563, Q := 2378286892800, lo := 589225, hi := 1178447, k := 14730625106015, N0 := 75336085749746809699171841771208621985, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (3714666161905377088488834923779, 1)], hprime := hprime_10797, heq := rfl },
  { C := 3380195, D := 1824768, P := 2567609440049, Q := 2378120209920, lo := 589320, hi := 1178636, k := 14727224167565, N0 := 75325526240467003607518194654641714035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (408251, 1), (29771075742044115906219187, 1)], hprime := hprime_10798, heq := rfl },
  { C := 3380195, D := 1824768, P := 2567489464373, Q := 2378009088000, lo := 589383, hi := 1178763, k := 14724956875265, N0 := 75318486978775220214315127340727604735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (208627, 1), (19987661698139383541193443, 1)], hprime := hprime_10799, heq := rfl }]
