-- fac_part_07.lean (t387): gap-table entries 2800..3199 (400 entries).
-- hprime_2800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_2800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3209, 1), (571670329, 1), (92132452403, 1), (3551645727463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3209
  · exact FacP11.primeP571670329
  · exact FacP14.primeP92132452403
  · exact FacP16.primeP3551645727463

private theorem hprime_2801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (409, 1), (2179, 1), (910906831, 1), (2682199870248239887241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP409
  · exact FacP0.primeP2179
  · exact FacP11.primeP910906831
  · exact FacP23.primeP2682199870248239887241

private theorem hprime_2802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3390143597, 1), (2577177254859595439867747077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP3390143597
  · exact FacP27.primeP2577177254859595439867747077

private theorem hprime_2803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (30588250049016446873581404371068091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP30.primeP30588250049016446873581404371068091

private theorem hprime_2804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (397, 1), (39945593, 1), (550857408973917584226342727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP397
  · exact FacP9.primeP39945593
  · exact FacP27.primeP550857408973917584226342727

private theorem hprime_2805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (656683815797, 1), (1350428387217029533818269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP656683815797
  · exact FacP25.primeP1350428387217029533818269

private theorem hprime_2806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (61, 1), (20129, 1), (302723, 1), (392540849, 1), (4605007788792221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP61
  · exact FacP1.primeP20129
  · exact FacP4.primeP302723
  · exact FacP10.primeP392540849
  · exact FacP19.primeP4605007788792221

private theorem hprime_2807 : ∀ q e, (q, e) ∈ [(7, 1), (17, 2), (23, 1), (3257, 1), (38183, 1), (17759011, 1), (27144505887310631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP3257
  · exact FacP2.primeP38183
  · exact FacP8.primeP17759011
  · exact FacP20.primeP27144505887310631

private theorem hprime_2808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (867037, 1), (24842229773, 1), (957361055971201459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP5.primeP867037
  · exact FacP13.primeP24842229773
  · exact FacP21.primeP957361055971201459

private theorem hprime_2809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (1439, 1), (256805068853, 1), (2627671354698680639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP1439
  · exact FacP15.primeP256805068853
  · exact FacP21.primeP2627671354698680639

private theorem hprime_2810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (114089, 1), (246607, 1), (470349529142843360237369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP3.primeP114089
  · exact FacP4.primeP246607
  · exact FacP25.primeP470349529142843360237369

private theorem hprime_2811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (727, 1), (2441, 1), (21522920211761, 1), (1130277279753343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP727
  · exact FacP0.primeP2441
  · exact FacP17.primeP21522920211761
  · exact FacP19.primeP1130277279753343

private theorem hprime_2812 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (73, 1), (193, 1), (92717, 1), (2491961, 1), (64532581, 1), (142922187437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP0.primeP193
  · exact FacP3.primeP92717
  · exact FacP6.primeP2491961
  · exact FacP9.primeP64532581
  · exact FacP14.primeP142922187437

private theorem hprime_2813 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (2927, 1), (1389277, 1), (2294702170039819704633277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP2927
  · exact FacP6.primeP1389277
  · exact FacP25.primeP2294702170039819704633277

private theorem hprime_2814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (1361, 1), (2113, 1), (70627, 1), (926089, 1), (362420070601108997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1361
  · exact FacP0.primeP2113
  · exact FacP3.primeP70627
  · exact FacP5.primeP926089
  · exact FacP21.primeP362420070601108997

private theorem hprime_2815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49783, 1), (133859423, 1), (590791297, 1), (2217688093088141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP49783
  · exact FacP10.primeP133859423
  · exact FacP11.primeP590791297
  · exact FacP19.primeP2217688093088141

private theorem hprime_2816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (882722167, 1), (961751423, 1), (1043744878638023323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP882722167
  · exact FacP11.primeP961751423
  · exact FacP21.primeP1043744878638023323

private theorem hprime_2817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11821, 1), (19250833395379, 1), (38365382936920266701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11821
  · exact FacP17.primeP19250833395379
  · exact FacP22.primeP38365382936920266701

private theorem hprime_2818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (17, 1), (993407064763444306362164451180043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP993407064763444306362164451180043

private theorem hprime_2819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (3677, 1), (22916596357, 1), (73433057203568485499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP3677
  · exact FacP13.primeP22916596357
  · exact FacP22.primeP73433057203568485499

private theorem hprime_2820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (97, 1), (311, 1), (331, 1), (2017, 1), (234654701, 1), (14418423430916801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP311
  · exact FacP0.primeP331
  · exact FacP0.primeP2017
  · exact FacP10.primeP234654701
  · exact FacP19.primeP14418423430916801

private theorem hprime_2821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30024571, 1), (211337617103, 1), (1375571858619722453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP30024571
  · exact FacP14.primeP211337617103
  · exact FacP21.primeP1375571858619722453

private theorem hprime_2822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (53, 1), (163, 1), (793769, 1), (26010752807571586395561053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP163
  · exact FacP5.primeP793769
  · exact FacP26.primeP26010752807571586395561053

private theorem hprime_2823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (72105029, 1), (46049040743, 1), (266739314983939739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP72105029
  · exact FacP14.primeP46049040743
  · exact FacP21.primeP266739314983939739

private theorem hprime_2824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (449, 1), (1657, 1), (5701, 1), (19009, 1), (136063033237, 1), (350078493733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP449
  · exact FacP0.primeP1657
  · exact FacP0.primeP5701
  · exact FacP1.primeP19009
  · exact FacP14.primeP136063033237
  · exact FacP15.primeP350078493733

private theorem hprime_2825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6932137, 1), (127742872002538016088217787299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP6932137
  · exact FacP28.primeP127742872002538016088217787299

private theorem hprime_2826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (577, 1), (1699, 1), (82567, 1), (579270016067, 1), (18885704650627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP577
  · exact FacP0.primeP1699
  · exact FacP3.primeP82567
  · exact FacP15.primeP579270016067
  · exact FacP17.primeP18885704650627

private theorem hprime_2827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (213491, 1), (1395659, 1), (623153484434692606171471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP4.primeP213491
  · exact FacP6.primeP1395659
  · exact FacP25.primeP623153484434692606171471

private theorem hprime_2828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (491, 1), (26813, 1), (32255539, 1), (108721561657479575813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP491
  · exact FacP1.primeP26813
  · exact FacP9.primeP32255539
  · exact FacP23.primeP108721561657479575813

private theorem hprime_2829 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (47, 1), (139721, 1), (5392710980950886136042910919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP3.primeP139721
  · exact FacP27.primeP5392710980950886136042910919

private theorem hprime_2830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (370813, 1), (155062392811577, 1), (290487714909191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP370813
  · exact FacP18.primeP155062392811577
  · exact FacP18.primeP290487714909191

private theorem hprime_2831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5347, 1), (6101, 1), (117700061934070888837194361813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5347
  · exact FacP0.primeP6101
  · exact FacP28.primeP117700061934070888837194361813

private theorem hprime_2832 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (122527, 1), (7230043, 1), (198815851133, 1), (1005179517127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP122527
  · exact FacP7.primeP7230043
  · exact FacP14.primeP198815851133
  · exact FacP15.primeP1005179517127

private theorem hprime_2833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (743, 1), (103914967559034164773229441567737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP743
  · exact FacP29.primeP103914967559034164773229441567737

private theorem hprime_2834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (884993716212241662567178772636946497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP884993716212241662567178772636946497

private theorem hprime_2835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1261366123, 1), (3086512225613, 1), (13830394610701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1261366123
  · exact FacP16.primeP3086512225613
  · exact FacP17.primeP13830394610701

private theorem hprime_2836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7333, 1), (117763, 1), (2348318633, 1), (4301427953847708721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7333
  · exact FacP3.primeP117763
  · exact FacP12.primeP2348318633
  · exact FacP22.primeP4301427953847708721

private theorem hprime_2837 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (571, 1), (21079599859, 1), (9972132953194989970973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP13.primeP21079599859
  · exact FacP24.primeP9972132953194989970973

private theorem hprime_2838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1998723383, 1), (442538999799100507605836213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP1998723383
  · exact FacP27.primeP442538999799100507605836213

private theorem hprime_2839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (523, 1), (50857285003993395678129360312041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP523
  · exact FacP29.primeP50857285003993395678129360312041

private theorem hprime_2840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (20721433, 1), (422578656484661062128242791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP8.primeP20721433
  · exact FacP27.primeP422578656484661062128242791

private theorem hprime_2841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (18697961, 1), (1653935134829, 1), (32479262731453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP8.primeP18697961
  · exact FacP15.primeP1653935134829
  · exact FacP17.primeP32479262731453

private theorem hprime_2842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (101, 1), (293, 1), (2099, 1), (26340400063, 1), (12568604221214291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP101
  · exact FacP0.primeP293
  · exact FacP0.primeP2099
  · exact FacP13.primeP26340400063
  · exact FacP19.primeP12568604221214291

private theorem hprime_2843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (5939, 1), (31219, 1), (46727, 1), (404849, 1), (5328533447512861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP5939
  · exact FacP2.primeP31219
  · exact FacP2.primeP46727
  · exact FacP5.primeP404849
  · exact FacP19.primeP5328533447512861

private theorem hprime_2844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (3522267072265999341188305968464819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP30.primeP3522267072265999341188305968464819

private theorem hprime_2845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5659, 1), (52277133869, 1), (181952570451849014911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5659
  · exact FacP14.primeP52277133869
  · exact FacP23.primeP181952570451849014911

private theorem hprime_2846 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (6361, 1), (282236965841, 1), (98485620472558970639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6361
  · exact FacP15.primeP282236965841
  · exact FacP23.primeP98485620472558970639

private theorem hprime_2847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (47, 1), (1446815458277328302928248597549837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP1446815458277328302928248597549837

private theorem hprime_2848 : ∀ q e, (q, e) ∈ [(5, 5), (7, 1), (23, 1), (15415006129, 1), (91746388063189437815533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP15415006129
  · exact FacP24.primeP91746388063189437815533

private theorem hprime_2849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41729, 1), (567949, 1), (591324517079, 1), (20183822949803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP41729
  · exact FacP5.primeP567949
  · exact FacP15.primeP591324517079
  · exact FacP17.primeP20183822949803

private theorem hprime_2850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (167, 1), (211674929, 1), (1087069490331040797490307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP10.primeP211674929
  · exact FacP25.primeP1087069490331040797490307

private theorem hprime_2851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (227, 1), (16091, 1), (41861513, 1), (14223421867000198904221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP227
  · exact FacP1.primeP16091
  · exact FacP9.primeP41861513
  · exact FacP24.primeP14223421867000198904221

private theorem hprime_2852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (883721640603164076035000699518480667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP883721640603164076035000699518480667

private theorem hprime_2853 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (556704419021427198613794235026523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP556704419021427198613794235026523

private theorem hprime_2854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (6068346953, 1), (13451306360136953600730679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP12.primeP6068346953
  · exact FacP26.primeP13451306360136953600730679

private theorem hprime_2855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2617, 1), (39509, 1), (165214531129, 1), (510111477416342209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2617
  · exact FacP2.primeP39509
  · exact FacP14.primeP165214531129
  · exact FacP21.primeP510111477416342209

private theorem hprime_2856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (34564574062717, 1), (543723483376953915043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP17.primeP34564574062717
  · exact FacP23.primeP543723483376953915043

private theorem hprime_2857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (3951083120929123, 1), (13048071650001823013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP19.primeP3951083120929123
  · exact FacP22.primeP13048071650001823013

private theorem hprime_2858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71762759, 1), (4253929613009, 1), (176273136802073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP71762759
  · exact FacP16.primeP4253929613009
  · exact FacP18.primeP176273136802073

private theorem hprime_2859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (7399969810631, 1), (7020351115366174672981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP16.primeP7399969810631
  · exact FacP24.primeP7020351115366174672981

private theorem hprime_2860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (211, 1), (1610443, 1), (133697141791, 1), (268947269303957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP211
  · exact FacP6.primeP1610443
  · exact FacP14.primeP133697141791
  · exact FacP18.primeP268947269303957

private theorem hprime_2861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (311, 1), (401, 1), (107269, 1), (215772468493, 1), (244724769139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP311
  · exact FacP0.primeP401
  · exact FacP3.primeP107269
  · exact FacP14.primeP215772468493
  · exact FacP14.primeP244724769139

private theorem hprime_2862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (311, 1), (71987, 1), (305331269, 1), (2294563486991773117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP311
  · exact FacP3.primeP71987
  · exact FacP10.primeP305331269
  · exact FacP21.primeP2294563486991773117

private theorem hprime_2863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4421, 1), (60779, 1), (2233135424493472205617504271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4421
  · exact FacP2.primeP60779
  · exact FacP27.primeP2233135424493472205617504271

private theorem hprime_2864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (34151681, 1), (255053106960922820471735516981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP34151681
  · exact FacP28.primeP255053106960922820471735516981

private theorem hprime_2865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (570403, 1), (180657403, 1), (37219108881245855205209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP570403
  · exact FacP10.primeP180657403
  · exact FacP24.primeP37219108881245855205209

private theorem hprime_2866 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (619, 1), (81364999, 1), (36886120055341913383987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP619
  · exact FacP9.primeP81364999
  · exact FacP24.primeP36886120055341913383987

private theorem hprime_2867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (134285313573289, 1), (435317990635564917607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP18.primeP134285313573289
  · exact FacP23.primeP435317990635564917607

private theorem hprime_2868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (599, 1), (78274303, 1), (14190056921, 1), (1326908018926747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP599
  · exact FacP9.primeP78274303
  · exact FacP13.primeP14190056921
  · exact FacP19.primeP1326908018926747

private theorem hprime_2869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (2127269, 1), (25119793, 1), (400608823, 1), (2009587821623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP6.primeP2127269
  · exact FacP8.primeP25119793
  · exact FacP10.primeP400608823
  · exact FacP16.primeP2009587821623

private theorem hprime_2870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (943724298931787327, 1), (9228554041842624617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP943724298931787327
  · exact FacP22.primeP9228554041842624617

private theorem hprime_2871 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (307, 1), (107924585569987, 1), (5327934151829380211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP18.primeP107924585569987
  · exact FacP22.primeP5327934151829380211

private theorem hprime_2872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (239, 1), (2522699, 1), (1000268680611135683569777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP239
  · exact FacP6.primeP2522699
  · exact FacP25.primeP1000268680611135683569777

private theorem hprime_2873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (647, 1), (460525585987, 1), (72607590227902793303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP647
  · exact FacP15.primeP460525585987
  · exact FacP22.primeP72607590227902793303

private theorem hprime_2874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (119953, 1), (159721, 1), (2628359, 1), (17523970966488066811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP119953
  · exact FacP3.primeP159721
  · exact FacP6.primeP2628359
  · exact FacP22.primeP17523970966488066811

private theorem hprime_2875 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (83, 1), (89, 1), (313, 1), (18675599, 1), (17760273438448941779279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP89
  · exact FacP0.primeP313
  · exact FacP8.primeP18675599
  · exact FacP24.primeP17760273438448941779279

private theorem hprime_2876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (8887, 1), (57626940439860153420544195968199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP8887
  · exact FacP29.primeP57626940439860153420544195968199

private theorem hprime_2877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5413, 1), (14639, 1), (532512089, 1), (20908748914195635611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5413
  · exact FacP1.primeP14639
  · exact FacP11.primeP532512089
  · exact FacP22.primeP20908748914195635611

private theorem hprime_2878 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (357118529, 1), (13353498036681278738304109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP10.primeP357118529
  · exact FacP26.primeP13353498036681278738304109

private theorem hprime_2879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4093, 1), (4253, 1), (124862433934044460512244786849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4093
  · exact FacP0.primeP4253
  · exact FacP28.primeP124862433934044460512244786849

private theorem hprime_2880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (13209463, 1), (458658879293, 1), (5020702583387653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP8.primeP13209463
  · exact FacP15.primeP458658879293
  · exact FacP19.primeP5020702583387653

private theorem hprime_2881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (362604988382239, 1), (1510463394957420542827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP362604988382239
  · exact FacP23.primeP1510463394957420542827

private theorem hprime_2882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8623, 1), (9187, 1), (12041, 1), (775681, 1), (1192190753827488409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8623
  · exact FacP0.primeP9187
  · exact FacP1.primeP12041
  · exact FacP5.primeP775681
  · exact FacP21.primeP1192190753827488409

private theorem hprime_2883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (167, 1), (397903697734730308793027524392647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP0.primeP167
  · exact FacP29.primeP397903697734730308793027524392647

private theorem hprime_2884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (251, 1), (269, 1), (1579, 1), (32638608851, 1), (58509291656273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP269
  · exact FacP0.primeP1579
  · exact FacP13.primeP32638608851
  · exact FacP17.primeP58509291656273

private theorem hprime_2885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (2153, 1), (149294967619331907475462157683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP2153
  · exact FacP28.primeP149294967619331907475462157683

private theorem hprime_2886 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (1542727, 1), (1959331417, 1), (956403215068917157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1542727
  · exact FacP12.primeP1959331417
  · exact FacP21.primeP956403215068917157

private theorem hprime_2887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (67217, 1), (4464595029723438120603548533093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP3.primeP67217
  · exact FacP29.primeP4464595029723438120603548533093

private theorem hprime_2888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (337039, 1), (4312907410714245595562049331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP4.primeP337039
  · exact FacP27.primeP4312907410714245595562049331

private theorem hprime_2889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (89, 1), (582760375726238383046584277056321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP30.primeP582760375726238383046584277056321

private theorem hprime_2890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (26723, 1), (101486027, 1), (11959590630975978995383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP1.primeP26723
  · exact FacP9.primeP101486027
  · exact FacP24.primeP11959590630975978995383

private theorem hprime_2891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (149, 1), (158771, 1), (2939191, 1), (8318243, 1), (218886427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP149
  · exact FacP3.primeP158771
  · exact FacP7.primeP2939191
  · exact FacP7.primeP8318243
  · exact FacP10.primeP218886427

private theorem hprime_2892 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (53, 1), (257399, 1), (2385535766979231881092818361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP257399
  · exact FacP27.primeP2385535766979231881092818361

private theorem hprime_2893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (148353052747, 1), (1430518910537978053068019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP14.primeP148353052747
  · exact FacP25.primeP1430518910537978053068019

private theorem hprime_2894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4564207, 1), (4992761814211, 1), (39526129350535027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4564207
  · exact FacP16.primeP4992761814211
  · exact FacP20.primeP39526129350535027

private theorem hprime_2895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (463, 1), (1433546202233, 1), (5289809841670961261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP463
  · exact FacP15.primeP1433546202233
  · exact FacP22.primeP5289809841670961261

private theorem hprime_2896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (107, 1), (439, 1), (563, 1), (71995239975953181004366219489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP0.primeP439
  · exact FacP0.primeP563
  · exact FacP28.primeP71995239975953181004366219489

private theorem hprime_2897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (79, 1), (16163953219441, 1), (9718604463798264971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP79
  · exact FacP17.primeP16163953219441
  · exact FacP22.primeP9718604463798264971

private theorem hprime_2898 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (23, 1), (1854938070574772478821057920881551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP1854938070574772478821057920881551

private theorem hprime_2899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (2232941, 1), (47264593, 1), (5186861324359534134787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2232941
  · exact FacP9.primeP47264593
  · exact FacP24.primeP5186861324359534134787

private theorem hprime_2900 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (67, 1), (122992570352723, 1), (362391319310394449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP67
  · exact FacP18.primeP122992570352723
  · exact FacP21.primeP362391319310394449

private theorem hprime_2901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (1136897, 1), (6679695195985578251696428013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP6.primeP1136897
  · exact FacP27.primeP6679695195985578251696428013

private theorem hprime_2902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (4493, 1), (44003737, 1), (536255857, 1), (174457895100199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP4493
  · exact FacP9.primeP44003737
  · exact FacP11.primeP536255857
  · exact FacP18.primeP174457895100199

private theorem hprime_2903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (47, 1), (107, 1), (1543, 1), (9719, 1), (3891383, 1), (151071953926862341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP107
  · exact FacP0.primeP1543
  · exact FacP1.primeP9719
  · exact FacP7.primeP3891383
  · exact FacP20.primeP151071953926862341

private theorem hprime_2904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (881, 1), (12717163, 1), (1242343351, 1), (8840452309589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP881
  · exact FacP8.primeP12717163
  · exact FacP11.primeP1242343351
  · exact FacP16.primeP8840452309589

private theorem hprime_2905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (101, 1), (122897999097852981015679055533987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP101
  · exact FacP29.primeP122897999097852981015679055533987

private theorem hprime_2906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1153, 1), (951341, 1), (66313803383, 1), (391931042741053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1153
  · exact FacP5.primeP951341
  · exact FacP14.primeP66313803383
  · exact FacP18.primeP391931042741053

private theorem hprime_2907 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (47, 1), (59, 1), (1881223055041706027095960370411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP28.primeP1881223055041706027095960370411

private theorem hprime_2908 : ∀ q e, (q, e) ∈ [(5, 1), (9467, 1), (37853, 1), (20965246849, 1), (1698360498680323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP1.primeP9467
  · exact FacP2.primeP37853
  · exact FacP13.primeP20965246849
  · exact FacP19.primeP1698360498680323

private theorem hprime_2909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (6449, 1), (20549, 1), (41765432003, 1), (7992260496967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP6449
  · exact FacP1.primeP20549
  · exact FacP13.primeP41765432003
  · exact FacP16.primeP7992260496967

private theorem hprime_2910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (283, 1), (7043, 1), (33975038349831404721593878471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP7043
  · exact FacP28.primeP33975038349831404721593878471

private theorem hprime_2911 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1355243, 1), (1491079, 1), (87119998336631511657713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1355243
  · exact FacP6.primeP1491079
  · exact FacP24.primeP87119998336631511657713

private theorem hprime_2912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (24509, 1), (619023437, 1), (11325101989, 1), (36493242391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP1.primeP24509
  · exact FacP11.primeP619023437
  · exact FacP13.primeP11325101989
  · exact FacP13.primeP36493242391

private theorem hprime_2913 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (32533094604921827830642203969402119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP32533094604921827830642203969402119

private theorem hprime_2914 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (179, 1), (52951441587010416681069724779767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP179
  · exact FacP29.primeP52951441587010416681069724779767

private theorem hprime_2915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (4005636125522113, 1), (33136559511917107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP19.primeP4005636125522113
  · exact FacP20.primeP33136559511917107

private theorem hprime_2916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53750646034115560566797315397326797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP53750646034115560566797315397326797

private theorem hprime_2917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9241213, 1), (36063303907, 1), (26078891146497892741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP9241213
  · exact FacP13.primeP36063303907
  · exact FacP22.primeP26078891146497892741

private theorem hprime_2918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (40200852158119631436338417056090327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP30.primeP40200852158119631436338417056090327

private theorem hprime_2919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3259, 1), (10072553, 1), (26804936172494461431164851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3259
  · exact FacP8.primeP10072553
  · exact FacP26.primeP26804936172494461431164851

private theorem hprime_2920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2359901, 1), (372835347597241746251848436369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2359901
  · exact FacP28.primeP372835347597241746251848436369

private theorem hprime_2921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (147288088195932640788779846646355631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP30.primeP147288088195932640788779846646355631

private theorem hprime_2922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (61, 1), (139, 1), (27997, 1), (3844610956442762155701091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP0.primeP139
  · exact FacP1.primeP27997
  · exact FacP25.primeP3844610956442762155701091

private theorem hprime_2923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (6863, 1), (578402171, 1), (756240867750574427161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP0.primeP6863
  · exact FacP11.primeP578402171
  · exact FacP23.primeP756240867750574427161

private theorem hprime_2924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (5417, 1), (5581, 1), (8988568991, 1), (170339316802253399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP5417
  · exact FacP0.primeP5581
  · exact FacP13.primeP8988568991
  · exact FacP20.primeP170339316802253399

private theorem hprime_2925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (557, 1), (12107, 1), (143886858361, 1), (906248796763488823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP1.primeP12107
  · exact FacP14.primeP143886858361
  · exact FacP21.primeP906248796763488823

private theorem hprime_2926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (1100524232488581979233119931709517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP1100524232488581979233119931709517

private theorem hprime_2927 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (617, 1), (2087, 1), (1538075281, 1), (1675280237412384529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP617
  · exact FacP0.primeP2087
  · exact FacP11.primeP1538075281
  · exact FacP21.primeP1675280237412384529

private theorem hprime_2928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (123934477, 1), (719218811, 1), (9863330842578711779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP123934477
  · exact FacP11.primeP719218811
  · exact FacP22.primeP9863330842578711779

private theorem hprime_2929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6869, 1), (6642917, 1), (190359841659779325153228451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP6869
  · exact FacP7.primeP6642917
  · exact FacP26.primeP190359841659779325153228451

private theorem hprime_2930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (93977141, 1), (23564059919325168278933647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP9.primeP93977141
  · exact FacP26.primeP23564059919325168278933647

private theorem hprime_2931 : ∀ q e, (q, e) ∈ [(13, 1), (17, 1), (193, 1), (223, 1), (26539, 1), (249534191, 1), (1363979411363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP193
  · exact FacP0.primeP223
  · exact FacP1.primeP26539
  · exact FacP10.primeP249534191
  · exact FacP15.primeP1363979411363

private theorem hprime_2932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5507, 1), (9757406915707152979627453130297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5507
  · exact FacP29.primeP9757406915707152979627453130297

private theorem hprime_2933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1307, 1), (1211983, 1), (554908170200395609974901829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1307
  · exact FacP6.primeP1211983
  · exact FacP27.primeP554908170200395609974901829

private theorem hprime_2934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (127, 1), (615125209405250242780787903455123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP30.primeP615125209405250242780787903455123

private theorem hprime_2935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (5261, 1), (725057, 1), (4347455445237603489724127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP5261
  · exact FacP5.primeP725057
  · exact FacP26.primeP4347455445237603489724127

private theorem hprime_2936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (202882159789, 1), (209423449091, 1), (20681632329691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP202882159789
  · exact FacP14.primeP209423449091
  · exact FacP17.primeP20681632329691

private theorem hprime_2937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (353, 1), (619, 1), (1021429, 1), (1691353168413388131288193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP353
  · exact FacP0.primeP619
  · exact FacP6.primeP1021429
  · exact FacP25.primeP1691353168413388131288193

private theorem hprime_2938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (61, 1), (1301, 1), (682671599013091092231346989017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP0.primeP1301
  · exact FacP28.primeP682671599013091092231346989017

private theorem hprime_2939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1783, 1), (1626652636441907, 1), (302888279234966323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1783
  · exact FacP19.primeP1626652636441907
  · exact FacP21.primeP302888279234966323

private theorem hprime_2940 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (859, 1), (1721, 1), (6254651773948315432184627119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP859
  · exact FacP0.primeP1721
  · exact FacP27.primeP6254651773948315432184627119

private theorem hprime_2941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (267049801, 1), (8127782553665309340696714661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP267049801
  · exact FacP27.primeP8127782553665309340696714661

private theorem hprime_2942 : ∀ q e, (q, e) ∈ [(5, 1), (17, 2), (23, 1), (17389, 1), (394926971, 1), (15125009015569352117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP17389
  · exact FacP10.primeP394926971
  · exact FacP22.primeP15125009015569352117

private theorem hprime_2943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1613, 1), (4880430701836275515053899568919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1613
  · exact FacP29.primeP4880430701836275515053899568919

private theorem hprime_2944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (73, 1), (131, 1), (20287, 1), (922325202642725820748079423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP73
  · exact FacP0.primeP131
  · exact FacP1.primeP20287
  · exact FacP27.primeP922325202642725820748079423

private theorem hprime_2945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (173, 1), (425237, 1), (10086643562651, 1), (476130254144189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP173
  · exact FacP5.primeP425237
  · exact FacP16.primeP10086643562651
  · exact FacP18.primeP476130254144189

private theorem hprime_2946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (310313, 1), (826019, 1), (3426204328164986473939571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP310313
  · exact FacP5.primeP826019
  · exact FacP25.primeP3426204328164986473939571

private theorem hprime_2947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (902481029, 1), (9617663314245174628537273697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP902481029
  · exact FacP27.primeP9617663314245174628537273697

private theorem hprime_2948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (878163545745017496362464424242843429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP878163545745017496362464424242843429

private theorem hprime_2949 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (31, 1), (2241721, 1), (8864222489897, 1), (10023373278649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP6.primeP2241721
  · exact FacP16.primeP8864222489897
  · exact FacP16.primeP10023373278649

private theorem hprime_2950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (48605037137, 1), (137905324876017078480361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP14.primeP48605037137
  · exact FacP25.primeP137905324876017078480361

private theorem hprime_2951 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (211, 1), (99721, 1), (48330948885669211618969087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP211
  · exact FacP3.primeP99721
  · exact FacP26.primeP48330948885669211618969087

private theorem hprime_2952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50177109179, 1), (76254184402010761448465963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP50177109179
  · exact FacP26.primeP76254184402010761448465963

private theorem hprime_2953 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (71935402382593951, 1), (93641967251423159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP71935402382593951
  · exact FacP20.primeP93641967251423159

private theorem hprime_2954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (37, 1), (2459, 1), (9526708250053, 1), (345240053028211787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP0.primeP2459
  · exact FacP16.primeP9526708250053
  · exact FacP21.primeP345240053028211787

private theorem hprime_2955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (71, 1), (38280289389074323559099687482133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP29.primeP38280289389074323559099687482133

private theorem hprime_2956 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (163, 1), (475379, 1), (17482200017, 1), (6207288053416981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP163
  · exact FacP5.primeP475379
  · exact FacP13.primeP17482200017
  · exact FacP19.primeP6207288053416981

private theorem hprime_2957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (3249477970580059, 1), (1617574210917875659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP19.primeP3249477970580059
  · exact FacP21.primeP1617574210917875659

private theorem hprime_2958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (310385363, 1), (2827907380765648274016376913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP310385363
  · exact FacP27.primeP2827907380765648274016376913

private theorem hprime_2959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (227, 1), (1257307, 1), (65406393044453509872555299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP227
  · exact FacP6.primeP1257307
  · exact FacP26.primeP65406393044453509872555299

private theorem hprime_2960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (239, 1), (541, 1), (415322897184110035247859102557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP239
  · exact FacP0.primeP541
  · exact FacP28.primeP415322897184110035247859102557

private theorem hprime_2961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (197, 1), (11409786684258680994678133570957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP197
  · exact FacP29.primeP11409786684258680994678133570957

private theorem hprime_2962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (3821, 1), (4166257, 1), (35462445721, 1), (53582846764039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP3821
  · exact FacP7.primeP4166257
  · exact FacP13.primeP35462445721
  · exact FacP17.primeP53582846764039

private theorem hprime_2963 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (20958088727077, 1), (1551268836431608966099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP17.primeP20958088727077
  · exact FacP23.primeP1551268836431608966099

private theorem hprime_2964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (113, 1), (2475616259079757860331119581115167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP113
  · exact FacP30.primeP2475616259079757860331119581115167

private theorem hprime_2965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (118297, 1), (1174487, 1), (62413734580303396613420953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP118297
  · exact FacP6.primeP1174487
  · exact FacP26.primeP62413734580303396613420953

private theorem hprime_2966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (547, 1), (103258301, 1), (263104455857115707898851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP547
  · exact FacP9.primeP103258301
  · exact FacP25.primeP263104455857115707898851

private theorem hprime_2967 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (86669950427, 1), (279257440548936742733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP14.primeP86669950427
  · exact FacP23.primeP279257440548936742733

private theorem hprime_2968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1277, 1), (63901289, 1), (7349127447693033562679243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1277
  · exact FacP9.primeP63901289
  · exact FacP26.primeP7349127447693033562679243

private theorem hprime_2969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (163, 1), (193, 1), (317, 1), (45752648044656211466603982559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP163
  · exact FacP0.primeP193
  · exact FacP0.primeP317
  · exact FacP28.primeP45752648044656211466603982559

private theorem hprime_2970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (1523, 1), (86566123605929341727631423287771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1523
  · exact FacP29.primeP86566123605929341727631423287771

private theorem hprime_2971 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (727, 1), (4324561, 1), (2064058181, 1), (1588941460760257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP7.primeP4324561
  · exact FacP12.primeP2064058181
  · exact FacP19.primeP1588941460760257

private theorem hprime_2972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (1957469, 1), (18383591, 1), (7770035745681244711289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP6.primeP1957469
  · exact FacP8.primeP18383591
  · exact FacP24.primeP7770035745681244711289

private theorem hprime_2973 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (40659839685893123065844523275119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP40659839685893123065844523275119

private theorem hprime_2974 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (778847, 1), (17309716780388758104077543479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP5.primeP778847
  · exact FacP27.primeP17309716780388758104077543479

private theorem hprime_2975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (619, 1), (663857, 1), (12205934189831, 1), (174693770954491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP619
  · exact FacP5.primeP663857
  · exact FacP16.primeP12205934189831
  · exact FacP18.primeP174693770954491

private theorem hprime_2976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (552319717, 1), (3258370594937, 1), (4815886237359917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP552319717
  · exact FacP16.primeP3258370594937
  · exact FacP19.primeP4815886237359917

private theorem hprime_2977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (157, 1), (1057487, 1), (164480517787, 1), (115947114033319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP157
  · exact FacP6.primeP1057487
  · exact FacP14.primeP164480517787
  · exact FacP18.primeP115947114033319

private theorem hprime_2978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12157, 1), (86793829, 1), (6711682027, 1), (539761838602361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP12157
  · exact FacP9.primeP86793829
  · exact FacP12.primeP6711682027
  · exact FacP18.primeP539761838602361

private theorem hprime_2979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (69029, 1), (2605224439, 1), (40757158483, 1), (40768483423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP3.primeP69029
  · exact FacP12.primeP2605224439
  · exact FacP13.primeP40757158483
  · exact FacP13.primeP40768483423

private theorem hprime_2980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (37, 1), (59, 1), (457403, 1), (455401536143, 1), (113316185714443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP5.primeP457403
  · exact FacP15.primeP455401536143
  · exact FacP18.primeP113316185714443

private theorem hprime_2981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8731, 1), (29295881, 1), (4970320372036924171457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP8731
  · exact FacP9.primeP29295881
  · exact FacP24.primeP4970320372036924171457

private theorem hprime_2982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (365055740563, 1), (82073676954861101335619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP15.primeP365055740563
  · exact FacP24.primeP82073676954861101335619

private theorem hprime_2983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (27809, 1), (732380263183075043752210373197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP1.primeP27809
  · exact FacP28.primeP732380263183075043752210373197

private theorem hprime_2984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (648444084593341, 1), (4961884621494812747599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP648444084593341
  · exact FacP24.primeP4961884621494812747599

private theorem hprime_2985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9489728569, 1), (20360383471604344773189029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP9489728569
  · exact FacP26.primeP20360383471604344773189029

private theorem hprime_2986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (26124869851714350542866257217639267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP30.primeP26124869851714350542866257217639267

private theorem hprime_2987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (233, 1), (28317127, 1), (132899099, 1), (10676356560036971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP233
  · exact FacP8.primeP28317127
  · exact FacP10.primeP132899099
  · exact FacP19.primeP10676356560036971

private theorem hprime_2988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (1231, 1), (41149, 1), (2803676211309492094373442793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP1231
  · exact FacP2.primeP41149
  · exact FacP27.primeP2803676211309492094373442793

private theorem hprime_2989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2719, 1), (7349, 1), (317729, 1), (3264822271, 1), (42240105772483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2719
  · exact FacP0.primeP7349
  · exact FacP4.primeP317729
  · exact FacP12.primeP3264822271
  · exact FacP17.primeP42240105772483

private theorem hprime_2990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (797, 1), (70841, 1), (733288271, 1), (14483315017496463751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP3.primeP70841
  · exact FacP11.primeP733288271
  · exact FacP22.primeP14483315017496463751

private theorem hprime_2991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (87559, 1), (219217, 1), (46860085865706280908615607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP87559
  · exact FacP4.primeP219217
  · exact FacP26.primeP46860085865706280908615607

private theorem hprime_2992 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (143636749, 1), (37404850656395627557154153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP143636749
  · exact FacP26.primeP37404850656395627557154153

private theorem hprime_2993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (875264517015333904300344437963268467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP875264517015333904300344437963268467

private theorem hprime_2994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (773, 1), (4583898228333692709838946944589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP773
  · exact FacP29.primeP4583898228333692709838946944589

private theorem hprime_2995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (107, 1), (3238823989, 1), (76157558921, 1), (5771216574157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP12.primeP3238823989
  · exact FacP14.primeP76157558921
  · exact FacP16.primeP5771216574157

private theorem hprime_2996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (233, 1), (509, 1), (1583, 1), (484660881923, 1), (41991566961233423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP0.primeP509
  · exact FacP0.primeP1583
  · exact FacP15.primeP484660881923
  · exact FacP20.primeP41991566961233423

private theorem hprime_2997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (124245969713, 1), (146627864444926197446563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP14.primeP124245969713
  · exact FacP25.primeP146627864444926197446563

private theorem hprime_2998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (156719, 1), (130543663906625009811575278363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP156719
  · exact FacP28.primeP130543663906625009811575278363

private theorem hprime_2999 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (37268653, 1), (331791727, 1), (345195060366144133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP9.primeP37268653
  · exact FacP10.primeP331791727
  · exact FacP21.primeP345195060366144133

private theorem hprime_3000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (30211, 1), (163433, 1), (10988785103, 1), (16126171724342917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP30211
  · exact FacP4.primeP163433
  · exact FacP13.primeP10988785103
  · exact FacP20.primeP16126171724342917

private theorem hprime_3001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3109, 1), (167684698293719, 1), (16607510000161163549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3109
  · exact FacP18.primeP167684698293719
  · exact FacP22.primeP16607510000161163549

private theorem hprime_3002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (15320867, 1), (37148806109821710401590631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP15320867
  · exact FacP26.primeP37148806109821710401590631

private theorem hprime_3003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (1141511651540965892388846553134287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP1141511651540965892388846553134287

private theorem hprime_3004 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1294334806343, 1), (135145529804575959598507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1294334806343
  · exact FacP25.primeP135145529804575959598507

private theorem hprime_3005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20409749029, 1), (424126634848347848887363667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP20409749029
  · exact FacP27.primeP424126634848347848887363667

private theorem hprime_3006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (167, 1), (811, 1), (66559728196340271273304291723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP167
  · exact FacP0.primeP811
  · exact FacP28.primeP66559728196340271273304291723

private theorem hprime_3007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50649565525922775948221869492981531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP50649565525922775948221869492981531

private theorem hprime_3008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1283, 1), (1871, 1), (2617, 1), (573527, 1), (4127393, 1), (58797494413729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1283
  · exact FacP0.primeP1871
  · exact FacP0.primeP2617
  · exact FacP5.primeP573527
  · exact FacP7.primeP4127393
  · exact FacP17.primeP58797494413729

private theorem hprime_3009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2251, 1), (3373, 1), (271829, 1), (32331634759, 1), (129704133690997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2251
  · exact FacP0.primeP3373
  · exact FacP4.primeP271829
  · exact FacP13.primeP32331634759
  · exact FacP18.primeP129704133690997

private theorem hprime_3010 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (842353, 1), (207593898476516752000822026241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP842353
  · exact FacP28.primeP207593898476516752000822026241

private theorem hprime_3011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (167, 1), (379, 1), (2039, 1), (153429159956648507129085929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP379
  · exact FacP0.primeP2039
  · exact FacP26.primeP153429159956648507129085929

private theorem hprime_3012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (80442617, 1), (621739679186746539468468257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP9.primeP80442617
  · exact FacP27.primeP621739679186746539468468257

private theorem hprime_3013 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (17, 1), (547, 1), (1777, 1), (429773, 1), (5676767, 1), (1736440943047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP547
  · exact FacP0.primeP1777
  · exact FacP5.primeP429773
  · exact FacP7.primeP5676767
  · exact FacP15.primeP1736440943047

private theorem hprime_3014 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (1867, 1), (31121, 1), (4687315807861, 1), (15891609280699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1867
  · exact FacP2.primeP31121
  · exact FacP16.primeP4687315807861
  · exact FacP17.primeP15891609280699

private theorem hprime_3015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (4063373, 1), (946699673, 1), (6882956755082644097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP7.primeP4063373
  · exact FacP11.primeP946699673
  · exact FacP22.primeP6882956755082644097

private theorem hprime_3016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1979, 1), (2195432656993, 1), (498678303451603842923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1979
  · exact FacP16.primeP2195432656993
  · exact FacP23.primeP498678303451603842923

private theorem hprime_3017 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (641, 1), (56081, 1), (120710734717, 1), (40259659212126577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP641
  · exact FacP2.primeP56081
  · exact FacP14.primeP120710734717
  · exact FacP20.primeP40259659212126577

private theorem hprime_3018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (547, 1), (1502995355861, 1), (1062397080949509934571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP547
  · exact FacP15.primeP1502995355861
  · exact FacP23.primeP1062397080949509934571

private theorem hprime_3019 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (19, 1), (23893319, 1), (31034049097, 1), (13461993723677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP8.primeP23893319
  · exact FacP13.primeP31034049097
  · exact FacP17.primeP13461993723677

private theorem hprime_3020 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (103, 1), (3301, 1), (12547, 1), (7614785437806412636429133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP103
  · exact FacP0.primeP3301
  · exact FacP1.primeP12547
  · exact FacP26.primeP7614785437806412636429133

private theorem hprime_3021 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (281, 1), (373, 1), (383378264043063843907529711741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP281
  · exact FacP0.primeP373
  · exact FacP28.primeP383378264043063843907529711741

private theorem hprime_3022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5407, 1), (90561299, 1), (348409519, 1), (235178727906613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5407
  · exact FacP9.primeP90561299
  · exact FacP10.primeP348409519
  · exact FacP18.primeP235178727906613

private theorem hprime_3023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (428180728931, 1), (2039486808136365516430283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP428180728931
  · exact FacP25.primeP2039486808136365516430283

private theorem hprime_3024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31543, 1), (139121, 1), (246049, 1), (808754586562913039557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP31543
  · exact FacP3.primeP139121
  · exact FacP4.primeP246049
  · exact FacP23.primeP808754586562913039557

private theorem hprime_3025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (215004617, 1), (140038145850879083992487669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP10.primeP215004617
  · exact FacP26.primeP140038145850879083992487669

private theorem hprime_3026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (167, 1), (2137, 1), (143911095406010230920545269363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP2137
  · exact FacP28.primeP143911095406010230920545269363

private theorem hprime_3027 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (22037, 1), (1640729, 1), (254177609452385737399381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP22037
  · exact FacP6.primeP1640729
  · exact FacP25.primeP254177609452385737399381

private theorem hprime_3028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (89, 1), (2522682307213105472655055152784627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP89
  · exact FacP30.primeP2522682307213105472655055152784627

private theorem hprime_3029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (86065563625493, 1), (10559129539359137419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP17.primeP86065563625493
  · exact FacP22.primeP10559129539359137419

private theorem hprime_3030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (349, 1), (87421, 1), (14252730073, 1), (8613098614083059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP349
  · exact FacP3.primeP87421
  · exact FacP13.primeP14252730073
  · exact FacP19.primeP8613098614083059

private theorem hprime_3031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1871, 1), (13921, 1), (71832823, 1), (1454513143, 1), (320647506863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1871
  · exact FacP1.primeP13921
  · exact FacP9.primeP71832823
  · exact FacP11.primeP1454513143
  · exact FacP15.primeP320647506863

private theorem hprime_3032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (183905229776935770821813966188071709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP183905229776935770821813966188071709

private theorem hprime_3033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (853, 1), (170327, 1), (6005735049537259241700024433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP853
  · exact FacP4.primeP170327
  · exact FacP27.primeP6005735049537259241700024433

private theorem hprime_3034 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1087717, 1), (23987361451, 1), (6688093649370405773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1087717
  · exact FacP13.primeP23987361451
  · exact FacP22.primeP6688093649370405773

private theorem hprime_3035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (3445442857, 1), (2644490965223436102280921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP12.primeP3445442857
  · exact FacP25.primeP2644490965223436102280921

private theorem hprime_3036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (872426434513946046922684697989041853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP872426434513946046922684697989041853

private theorem hprime_3037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (709, 1), (135497, 1), (10051163, 1), (11291509, 1), (2231922925339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP709
  · exact FacP3.primeP135497
  · exact FacP8.primeP10051163
  · exact FacP8.primeP11291509
  · exact FacP16.primeP2231922925339

private theorem hprime_3038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (1423, 1), (2899077407, 1), (10968057166776149553371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP0.primeP1423
  · exact FacP12.primeP2899077407
  · exact FacP24.primeP10968057166776149553371

private theorem hprime_3039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (8527, 1), (31706065571, 1), (657298422270274898591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8527
  · exact FacP13.primeP31706065571
  · exact FacP23.primeP657298422270274898591

private theorem hprime_3040 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (2269, 1), (35323, 1), (608616787, 1), (45268684442349013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP2269
  · exact FacP2.primeP35323
  · exact FacP11.primeP608616787
  · exact FacP20.primeP45268684442349013

private theorem hprime_3041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13829, 1), (624784252341469379038966526089319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13829
  · exact FacP30.primeP624784252341469379038966526089319

private theorem hprime_3042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (293448206261892536586933599936543069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP293448206261892536586933599936543069

private theorem hprime_3043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1903365051538800097171296904009511281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1903365051538800097171296904009511281

private theorem hprime_3044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53595755081034884878857815081555429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP53595755081034884878857815081555429

private theorem hprime_3045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (871836916903682206492798361545618279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP871836916903682206492798361545618279

private theorem hprime_3046 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (53, 1), (59, 1), (441307, 1), (3414922462425732142367797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP53
  · exact FacP0.primeP59
  · exact FacP5.primeP441307
  · exact FacP25.primeP3414922462425732142367797

private theorem hprime_3047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (53, 1), (6247, 1), (152078504473197064510914301147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP6247
  · exact FacP28.primeP152078504473197064510914301147

private theorem hprime_3048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (691, 1), (398849605690663, 1), (77132665767311261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP691
  · exact FacP18.primeP398849605690663
  · exact FacP20.primeP77132665767311261

private theorem hprime_3049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (50287, 1), (164292412399, 1), (9421245733576571663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP50287
  · exact FacP14.primeP164292412399
  · exact FacP22.primeP9421245733576571663

private theorem hprime_3050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281349505245199, 1), (30694516038770601768689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP281349505245199
  · exact FacP24.primeP30694516038770601768689

private theorem hprime_3051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149, 1), (751, 1), (8075142957041683552527358363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP0.primeP751
  · exact FacP27.primeP8075142957041683552527358363

private theorem hprime_3052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (2973828582510177422433091673506799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP30.primeP2973828582510177422433091673506799

private theorem hprime_3053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1481, 1), (319577, 1), (444863, 1), (157062838061590080481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1481
  · exact FacP4.primeP319577
  · exact FacP5.primeP444863
  · exact FacP23.primeP157062838061590080481

private theorem hprime_3054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (8159093, 1), (81410218985622913546354484027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP8159093
  · exact FacP28.primeP81410218985622913546354484027

private theorem hprime_3055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 2), (2268533249796502724775041402702227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP2268533249796502724775041402702227

private theorem hprime_3056 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (1433, 1), (9311, 1), (456996589033, 1), (123022702351993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP1433
  · exact FacP0.primeP9311
  · exact FacP15.primeP456996589033
  · exact FacP18.primeP123022702351993

private theorem hprime_3057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13970609628668519, 1), (618055401857861333911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP13970609628668519
  · exact FacP23.primeP618055401857861333911

private theorem hprime_3058 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (53527, 1), (8352079, 1), (65064647, 1), (1116227240647681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP2.primeP53527
  · exact FacP7.primeP8352079
  · exact FacP9.primeP65064647
  · exact FacP18.primeP1116227240647681

private theorem hprime_3059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (641, 1), (182431, 1), (16495621, 1), (1462138449440960903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP641
  · exact FacP4.primeP182431
  · exact FacP8.primeP16495621
  · exact FacP21.primeP1462138449440960903

private theorem hprime_3060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (5347, 1), (2294653497967338638027866295317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP5347
  · exact FacP28.primeP2294653497967338638027866295317

private theorem hprime_3061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (131, 1), (271, 1), (499, 1), (2450711, 1), (13589045515649097787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP131
  · exact FacP0.primeP271
  · exact FacP0.primeP499
  · exact FacP6.primeP2450711
  · exact FacP22.primeP13589045515649097787

private theorem hprime_3062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1553, 1), (64187, 1), (8738263798171775281641533597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1553
  · exact FacP2.primeP64187
  · exact FacP27.primeP8738263798171775281641533597

private theorem hprime_3063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (2778107, 1), (3258155402772253738415024527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP6.primeP2778107
  · exact FacP27.primeP3258155402772253738415024527

private theorem hprime_3064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (311, 1), (2441, 1), (249943, 1), (3867114673, 1), (1186909336414273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP0.primeP2441
  · exact FacP4.primeP249943
  · exact FacP12.primeP3867114673
  · exact FacP19.primeP1186909336414273

private theorem hprime_3065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (7883, 1), (4803307515072027690460810766087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7883
  · exact FacP29.primeP4803307515072027690460810766087

private theorem hprime_3066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3115529, 1), (4257720931223, 1), (287413185382825063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3115529
  · exact FacP16.primeP4257720931223
  · exact FacP21.primeP287413185382825063

private theorem hprime_3067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2006159, 1), (434034703673343924645558848507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2006159
  · exact FacP28.primeP434034703673343924645558848507

private theorem hprime_3068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (58207, 1), (1676392009770479, 1), (2157431096689369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP2.primeP58207
  · exact FacP19.primeP1676392009770479
  · exact FacP19.primeP2157431096689369

private theorem hprime_3069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5347, 1), (6917, 1), (1713296821, 1), (366100707968414327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5347
  · exact FacP0.primeP6917
  · exact FacP11.primeP1713296821
  · exact FacP21.primeP366100707968414327

private theorem hprime_3070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (114113, 1), (9417203416519, 1), (1111849099197713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP3.primeP114113
  · exact FacP16.primeP9417203416519
  · exact FacP18.primeP1111849099197713

private theorem hprime_3071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (30941, 1), (787799675237, 1), (35711964489045877111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP30941
  · exact FacP15.primeP787799675237
  · exact FacP22.primeP35711964489045877111

private theorem hprime_3072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (22817, 1), (97171, 1), (18758361534069215502362201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP22817
  · exact FacP3.primeP97171
  · exact FacP26.primeP18758361534069215502362201

private theorem hprime_3073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (71, 1), (3527, 1), (206651, 1), (21964522591874229264361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP71
  · exact FacP0.primeP3527
  · exact FacP4.primeP206651
  · exact FacP24.primeP21964522591874229264361

private theorem hprime_3074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (271981219921, 1), (2376050352948181241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP15.primeP271981219921
  · exact FacP21.primeP2376050352948181241

private theorem hprime_3075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (7687, 1), (86354655504402145156680914806571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP7687
  · exact FacP29.primeP86354655504402145156680914806571

private theorem hprime_3076 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (89, 1), (437263, 1), (235432039263370732191397957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP5.primeP437263
  · exact FacP26.primeP235432039263370732191397957

private theorem hprime_3077 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (762339599351640282088577051548183619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP762339599351640282088577051548183619

private theorem hprime_3078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1297, 1), (1893707, 1), (7180417883, 1), (49347306443863037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1297
  · exact FacP6.primeP1893707
  · exact FacP12.primeP7180417883
  · exact FacP20.primeP49347306443863037

private theorem hprime_3079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7243, 1), (7253, 1), (13163, 1), (3129509863247596931306293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7243
  · exact FacP0.primeP7253
  · exact FacP1.primeP13163
  · exact FacP25.primeP3129509863247596931306293

private theorem hprime_3080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (93229, 1), (8939407, 1), (31677473, 1), (83027732502829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP3.primeP93229
  · exact FacP8.primeP8939407
  · exact FacP9.primeP31677473
  · exact FacP17.primeP83027732502829

private theorem hprime_3081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5923, 1), (50069, 1), (98543, 1), (1522097, 1), (6348110228136109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5923
  · exact FacP2.primeP50069
  · exact FacP3.primeP98543
  · exact FacP6.primeP1522097
  · exact FacP19.primeP6348110228136109

private theorem hprime_3082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (109, 1), (245082258163, 1), (3628696113991456156937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP109
  · exact FacP14.primeP245082258163
  · exact FacP24.primeP3628696113991456156937

private theorem hprime_3083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (208907, 1), (88614159830932057631709138913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP4.primeP208907
  · exact FacP28.primeP88614159830932057631709138913

private theorem hprime_3084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (1819729057, 1), (4733821471370353038036859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP12.primeP1819729057
  · exact FacP26.primeP4733821471370353038036859

private theorem hprime_3085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23099, 1), (72707, 1), (300972827, 1), (4280824378878552061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP23099
  · exact FacP3.primeP72707
  · exact FacP10.primeP300972827
  · exact FacP21.primeP4280824378878552061

private theorem hprime_3086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (907, 1), (96973, 1), (39716963527, 1), (636598467368333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP907
  · exact FacP3.primeP96973
  · exact FacP13.primeP39716963527
  · exact FacP18.primeP636598467368333

private theorem hprime_3087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (10333, 1), (34757, 1), (4321781, 1), (50986687406976247321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP1.primeP10333
  · exact FacP2.primeP34757
  · exact FacP7.primeP4321781
  · exact FacP22.primeP50986687406976247321

private theorem hprime_3088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (83, 1), (103, 1), (1019, 1), (13561899276253, 1), (686299061008529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP83
  · exact FacP0.primeP103
  · exact FacP0.primeP1019
  · exact FacP17.primeP13561899276253
  · exact FacP18.primeP686299061008529

private theorem hprime_3089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6869773613, 1), (554685034200169478760464659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP6869773613
  · exact FacP27.primeP554685034200169478760464659

private theorem hprime_3090 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1669, 1), (72624523, 1), (1435034617772277961953253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1669
  · exact FacP9.primeP72624523
  · exact FacP25.primeP1435034617772277961953253

private theorem hprime_3091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (71, 1), (157, 1), (15481021, 1), (23871022606117903859351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP71
  · exact FacP0.primeP157
  · exact FacP8.primeP15481021
  · exact FacP24.primeP23871022606117903859351

private theorem hprime_3092 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (91065001, 1), (1909767572803823744465457197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP91065001
  · exact FacP27.primeP1909767572803823744465457197

private theorem hprime_3093 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (41, 1), (67, 1), (21792263, 1), (170837060687721913427837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP67
  · exact FacP8.primeP21792263
  · exact FacP25.primeP170837060687721913427837

private theorem hprime_3094 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (17137, 1), (37309, 1), (17346740337945755287751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP17137
  · exact FacP2.primeP37309
  · exact FacP24.primeP17346740337945755287751

private theorem hprime_3095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1031, 1), (288620357, 1), (4854317911, 1), (16159949128613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1031
  · exact FacP10.primeP288620357
  · exact FacP12.primeP4854317911
  · exact FacP17.primeP16159949128613

private theorem hprime_3096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (10487, 1), (4031475541, 1), (5858051569, 1), (96418586629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP1.primeP10487
  · exact FacP12.primeP4031475541
  · exact FacP12.primeP5858051569
  · exact FacP14.primeP96418586629

private theorem hprime_3097 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (109, 1), (11027, 1), (39601346231, 1), (115896090071868251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP1.primeP11027
  · exact FacP13.primeP39601346231
  · exact FacP20.primeP115896090071868251

private theorem hprime_3098 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (571, 1), (52447271693504360206953443587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP571
  · exact FacP28.primeP52447271693504360206953443587

private theorem hprime_3099 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (152354194070896912793668792601909723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP152354194070896912793668792601909723

private theorem hprime_3100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (66818473463276811853238331450247351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP66818473463276811853238331450247351

private theorem hprime_3101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1010083, 1), (66723739, 1), (214882471, 1), (595072036041629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP1010083
  · exact FacP9.primeP66723739
  · exact FacP10.primeP214882471
  · exact FacP18.primeP595072036041629

private theorem hprime_3102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (991, 1), (412779373, 1), (3829914719, 1), (20327127128603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP991
  · exact FacP10.primeP412779373
  · exact FacP12.primeP3829914719
  · exact FacP17.primeP20327127128603

private theorem hprime_3103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (32233, 1), (5602080153181, 1), (21090144222234922267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP32233
  · exact FacP16.primeP5602080153181
  · exact FacP22.primeP21090144222234922267

private theorem hprime_3104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8837, 1), (252138707, 1), (557692128866952228655403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8837
  · exact FacP10.primeP252138707
  · exact FacP25.primeP557692128866952228655403

private theorem hprime_3105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (25344016542787, 1), (1075277267580480445889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP17.primeP25344016542787
  · exact FacP23.primeP1075277267580480445889

private theorem hprime_3106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (301039, 1), (1439749, 1), (54570980459870003741659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP301039
  · exact FacP6.primeP1439749
  · exact FacP24.primeP54570980459870003741659

private theorem hprime_3107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (868360017427607238237940249054653023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP868360017427607238237940249054653023

private theorem hprime_3108 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (54999643, 1), (18444399106726702243186193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP9.primeP54999643
  · exact FacP26.primeP18444399106726702243186193

private theorem hprime_3109 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (1511553143, 1), (4995173050697136684050039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1511553143
  · exact FacP26.primeP4995173050697136684050039

private theorem hprime_3110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (9257, 1), (374818304063884510955996568493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP9257
  · exact FacP28.primeP374818304063884510955996568493

private theorem hprime_3111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (73, 1), (85766979447364394317430623323329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP73
  · exact FacP29.primeP85766979447364394317430623323329

private theorem hprime_3112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5507, 1), (62383, 1), (18472783403, 1), (136805036797982213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5507
  · exact FacP2.primeP62383
  · exact FacP13.primeP18472783403
  · exact FacP20.primeP136805036797982213

private theorem hprime_3113 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (59, 1), (406247019032265140797172854332043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP29.primeP406247019032265140797172854332043

private theorem hprime_3114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (74441251, 1), (61343051006507, 1), (190105503183121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP74441251
  · exact FacP17.primeP61343051006507
  · exact FacP18.primeP190105503183121

private theorem hprime_3115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15307, 1), (91459, 1), (188914001, 1), (25364791620795169541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP15307
  · exact FacP3.primeP91459
  · exact FacP10.primeP188914001
  · exact FacP22.primeP25364791620795169541

private theorem hprime_3116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (27479, 1), (68986219, 1), (27809264267, 1), (16466182902667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP27479
  · exact FacP9.primeP68986219
  · exact FacP13.primeP27809264267
  · exact FacP17.primeP16466182902667

private theorem hprime_3117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11471, 1), (330749, 1), (1730876747, 1), (1311744482162021329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11471
  · exact FacP4.primeP330749
  · exact FacP11.primeP1730876747
  · exact FacP21.primeP1311744482162021329

private theorem hprime_3118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (617542086585409, 1), (1405520238297798499003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP617542086585409
  · exact FacP23.primeP1405520238297798499003

private theorem hprime_3119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (263, 1), (408133882909897, 1), (80244258528776192819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP18.primeP408133882909897
  · exact FacP22.primeP80244258528776192819

private theorem hprime_3120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (444108037, 1), (5050884800927325511497173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP11.primeP444108037
  · exact FacP26.primeP5050884800927325511497173

private theorem hprime_3121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (359, 1), (185034961, 1), (3053818011962747758747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP10.primeP185034961
  · exact FacP24.primeP3053818011962747758747

private theorem hprime_3122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (463, 1), (1345623490229971, 1), (23605160864430241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP463
  · exact FacP19.primeP1345623490229971
  · exact FacP20.primeP23605160864430241

private theorem hprime_3123 : ∀ q e, (q, e) ∈ [(5, 1), (17, 2), (31, 2), (53026634940958428890479860371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP28.primeP53026634940958428890479860371

private theorem hprime_3124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (721783, 1), (1201912313978823952087444742141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP721783
  · exact FacP28.primeP1201912313978823952087444742141

private theorem hprime_3125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (751851348186451, 1), (15207292434101851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP18.primeP751851348186451
  · exact FacP19.primeP15207292434101851

private theorem hprime_3126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1889, 1), (13457079301, 1), (338719061662268624890939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1889
  · exact FacP13.primeP13457079301
  · exact FacP25.primeP338719061662268624890939

private theorem hprime_3127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (51022346566761140737461690691060949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP51022346566761140737461690691060949

private theorem hprime_3128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (388301, 1), (7021759, 1), (9355231, 1), (1099927434262577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP4.primeP388301
  · exact FacP7.primeP7021759
  · exact FacP8.primeP9355231
  · exact FacP18.primeP1099927434262577

private theorem hprime_3129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (683, 1), (1269791965591167264446155218525319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP683
  · exact FacP30.primeP1269791965591167264446155218525319

private theorem hprime_3130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (51005429, 1), (627648743, 1), (268921213428552279827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP51005429
  · exact FacP11.primeP627648743
  · exact FacP23.primeP268921213428552279827

private theorem hprime_3131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (395181071, 1), (2194183934858575817598409783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP395181071
  · exact FacP27.primeP2194183934858575817598409783

private theorem hprime_3132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21101441, 1), (73388587, 1), (5558443669573430292001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP21101441
  · exact FacP9.primeP73388587
  · exact FacP24.primeP5558443669573430292001

private theorem hprime_3133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (79, 1), (157384503130849, 1), (9149668927726973389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP79
  · exact FacP18.primeP157384503130849
  · exact FacP22.primeP9149668927726973389

private theorem hprime_3134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (21585318294665123247908044926493549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP21585318294665123247908044926493549

private theorem hprime_3135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (599, 1), (599117, 1), (248046694733, 1), (601030722450593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP599
  · exact FacP5.primeP599117
  · exact FacP14.primeP248046694733
  · exact FacP18.primeP601030722450593

private theorem hprime_3136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (24593, 1), (404479436093, 1), (60231496716540713027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP24593
  · exact FacP15.primeP404479436093
  · exact FacP22.primeP60231496716540713027

private theorem hprime_3137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (12063871, 1), (3380198414458241264458066837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP8.primeP12063871
  · exact FacP27.primeP3380198414458241264458066837

private theorem hprime_3138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (6301, 1), (5294788409641, 1), (33232278917837093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP6301
  · exact FacP16.primeP5294788409641
  · exact FacP20.primeP33232278917837093

private theorem hprime_3139 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (945671, 1), (72863115001, 1), (2515840497375399827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP945671
  · exact FacP14.primeP72863115001
  · exact FacP21.primeP2515840497375399827

private theorem hprime_3140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1181, 1), (99787, 1), (18033391, 1), (462277271, 1), (3872903985481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1181
  · exact FacP3.primeP99787
  · exact FacP8.primeP18033391
  · exact FacP11.primeP462277271
  · exact FacP16.primeP3872903985481

private theorem hprime_3141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4289, 1), (344683, 1), (8052949, 1), (4493584256518571167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4289
  · exact FacP4.primeP344683
  · exact FacP7.primeP8052949
  · exact FacP22.primeP4493584256518571167

private theorem hprime_3142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (1307, 1), (666678653934661, 1), (58491339878809823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1307
  · exact FacP18.primeP666678653934661
  · exact FacP20.primeP58491339878809823

private theorem hprime_3143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4485781, 1), (1917873868103908831573829347753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4485781
  · exact FacP28.primeP1917873868103908831573829347753

private theorem hprime_3144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (177113, 1), (4708441, 1), (477699433, 1), (2174604101501483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP177113
  · exact FacP7.primeP4708441
  · exact FacP11.primeP477699433
  · exact FacP19.primeP2174604101501483

private theorem hprime_3145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (997, 1), (12889, 1), (8375023, 1), (79934872093975147686401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP997
  · exact FacP1.primeP12889
  · exact FacP7.primeP8375023
  · exact FacP24.primeP79934872093975147686401

private theorem hprime_3146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1709, 1), (24379, 1), (51863307342319703081738287901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1709
  · exact FacP1.primeP24379
  · exact FacP28.primeP51863307342319703081738287901

private theorem hprime_3147 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (340369, 1), (8610484476361, 1), (215982555252094963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP340369
  · exact FacP16.primeP8610484476361
  · exact FacP20.primeP215982555252094963

private theorem hprime_3148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (67, 1), (829275919804335238775220119425157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP30.primeP829275919804335238775220119425157

private theorem hprime_3149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (210788719, 1), (101260809364831893024525163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP10.primeP210788719
  · exact FacP26.primeP101260809364831893024525163

private theorem hprime_3150 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29837, 1), (126207964501731583538754350483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP29837
  · exact FacP28.primeP126207964501731583538754350483

private theorem hprime_3151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8601463868628276538002695902604834357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8601463868628276538002695902604834357

private theorem hprime_3152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8377, 1), (2112341831441057, 1), (48940625145072223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8377
  · exact FacP19.primeP2112341831441057
  · exact FacP20.primeP48940625145072223

private theorem hprime_3153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (50938394066290470804620906961919067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP50938394066290470804620906961919067

private theorem hprime_3154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4637, 1), (99206147, 1), (212603898970915182069233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4637
  · exact FacP9.primeP99206147
  · exact FacP25.primeP212603898970915182069233

private theorem hprime_3155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (41, 1), (113717, 1), (12003731, 1), (533475586817738125721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP3.primeP113717
  · exact FacP8.primeP12003731
  · exact FacP23.primeP533475586817738125721

private theorem hprime_3156 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1081509757619, 1), (160106714763125429303401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1081509757619
  · exact FacP25.primeP160106714763125429303401

private theorem hprime_3157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (59, 1), (60307488139, 1), (65319102282245841964751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP14.primeP60307488139
  · exact FacP24.primeP65319102282245841964751

private theorem hprime_3158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (44357, 1), (30783585258401, 1), (129901468291253987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP44357
  · exact FacP17.primeP30783585258401
  · exact FacP20.primeP129901468291253987

private theorem hprime_3159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (8492651, 1), (34869015260340050064699469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP79
  · exact FacP7.primeP8492651
  · exact FacP26.primeP34869015260340050064699469

private theorem hprime_3160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2399, 1), (5087, 1), (120293, 1), (3923687, 1), (15086521, 1), (77183302117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2399
  · exact FacP0.primeP5087
  · exact FacP3.primeP120293
  · exact FacP7.primeP3923687
  · exact FacP8.primeP15086521
  · exact FacP14.primeP77183302117

private theorem hprime_3161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (179, 1), (3769, 1), (749637553832234728352079445553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP179
  · exact FacP0.primeP3769
  · exact FacP28.primeP749637553832234728352079445553

private theorem hprime_3162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (5610095111, 1), (1733274506685571582499807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP12.primeP5610095111
  · exact FacP25.primeP1733274506685571582499807

private theorem hprime_3163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (331, 1), (675727677952295363865814690162787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP331
  · exact FacP30.primeP675727677952295363865814690162787

private theorem hprime_3164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2190361, 1), (18288293, 1), (147202857323, 1), (1457912410777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2190361
  · exact FacP8.primeP18288293
  · exact FacP14.primeP147202857323
  · exact FacP15.primeP1457912410777

private theorem hprime_3165 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (23, 1), (147299, 1), (10888457, 1), (638523176541855904331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP3.primeP147299
  · exact FacP8.primeP10888457
  · exact FacP23.primeP638523176541855904331

private theorem hprime_3166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (197, 1), (4308916359464806152253201923671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP197
  · exact FacP29.primeP4308916359464806152253201923671

private theorem hprime_3167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53468690419219875009921486698938891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP53468690419219875009921486698938891

private theorem hprime_3168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (125593339, 1), (4324655683999406761664819759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP125593339
  · exact FacP27.primeP4324655683999406761664819759

private theorem hprime_3169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (18507591083, 1), (10800748752814025004472049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP13.primeP18507591083
  · exact FacP26.primeP10800748752814025004472049

private theorem hprime_3170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (271, 1), (10733873, 1), (387714025025654213943541567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP8.primeP10733873
  · exact FacP27.primeP387714025025654213943541567

private theorem hprime_3171 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (34597839065388972843695137067990347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP34597839065388972843695137067990347

private theorem hprime_3172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (356929, 1), (1513238163671831891159964608969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP356929
  · exact FacP28.primeP1513238163671831891159964608969

private theorem hprime_3173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (347, 1), (13919043318606277484379999780137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP347
  · exact FacP29.primeP13919043318606277484379999780137

private theorem hprime_3174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (15973, 1), (70658792286349, 1), (245600445058897171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP1.primeP15973
  · exact FacP17.primeP70658792286349
  · exact FacP21.primeP245600445058897171

private theorem hprime_3175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (18413, 1), (117282654079909800080671439928467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP18413
  · exact FacP29.primeP117282654079909800080671439928467

private theorem hprime_3176 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (620401, 1), (312781003, 1), (891180631957715191969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP620401
  · exact FacP10.primeP312781003
  · exact FacP23.primeP891180631957715191969

private theorem hprime_3177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1583, 1), (5667029, 1), (2484939543211, 1), (38785406246611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1583
  · exact FacP7.primeP5667029
  · exact FacP16.primeP2484939543211
  · exact FacP17.primeP38785406246611

private theorem hprime_3178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (864582581854189203006259023629290733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP864582581854189203006259023629290733

private theorem hprime_3179 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (101, 1), (1249, 1), (140333, 1), (6632113, 1), (86629126775371549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP1249
  · exact FacP3.primeP140333
  · exact FacP7.primeP6632113
  · exact FacP20.primeP86629126775371549

private theorem hprime_3180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (251, 1), (82895831, 1), (1499316588397324278217121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP251
  · exact FacP9.primeP82895831
  · exact FacP25.primeP1499316588397324278217121

private theorem hprime_3181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (307, 1), (1171, 1), (4648307, 1), (17381895829, 1), (29760143483359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP0.primeP1171
  · exact FacP7.primeP4648307
  · exact FacP13.primeP17381895829
  · exact FacP17.primeP29760143483359

private theorem hprime_3182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (17305097, 1), (29200608197385600380272565977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP8.primeP17305097
  · exact FacP28.primeP29200608197385600380272565977

private theorem hprime_3183 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (32189, 1), (11569213, 1), (9658408349, 1), (50647381327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP32189
  · exact FacP8.primeP11569213
  · exact FacP13.primeP9658408349
  · exact FacP14.primeP50647381327

private theorem hprime_3184 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (2378791, 1), (14532545453346623254396745963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2378791
  · exact FacP27.primeP14532545453346623254396745963

private theorem hprime_3185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (677, 1), (79959547, 1), (765696719, 1), (73670503956521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP677
  · exact FacP9.primeP79959547
  · exact FacP11.primeP765696719
  · exact FacP17.primeP73670503956521

private theorem hprime_3186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (887, 1), (8607925207094229520736657307763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP887
  · exact FacP29.primeP8607925207094229520736657307763

private theorem hprime_3187 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (29, 1), (3210001, 1), (348212658287697853922867879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP7.primeP3210001
  · exact FacP27.primeP348212658287697853922867879

private theorem hprime_3188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (40559, 1), (1390590038275160802437310277709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP40559
  · exact FacP28.primeP1390590038275160802437310277709

private theorem hprime_3189 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (330389, 1), (645751, 1), (1140859, 1), (5372399, 1), (132119345977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP330389
  · exact FacP5.primeP645751
  · exact FacP6.primeP1140859
  · exact FacP7.primeP5372399
  · exact FacP14.primeP132119345977

private theorem hprime_3190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (131, 1), (728699474746035217665271407965879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP131
  · exact FacP30.primeP728699474746035217665271407965879

private theorem hprime_3191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3359, 1), (69403, 1), (2143177, 1), (1080821404077434026967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3359
  · exact FacP3.primeP69403
  · exact FacP6.primeP2143177
  · exact FacP23.primeP1080821404077434026967

private theorem hprime_3192 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (541763, 1), (6637949, 1), (48033455221999078694207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP541763
  · exact FacP7.primeP6637949
  · exact FacP24.primeP48033455221999078694207

private theorem hprime_3193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5077, 1), (87711778597, 1), (5258943268597505609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5077
  · exact FacP14.primeP87711778597
  · exact FacP22.primeP5258943268597505609

private theorem hprime_3194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3297617, 1), (35854890271, 1), (7304093622106077149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3297617
  · exact FacP13.primeP35854890271
  · exact FacP22.primeP7304093622106077149

private theorem hprime_3195 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (311, 1), (9377, 1), (111872248171, 1), (2328855706758562073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP311
  · exact FacP0.primeP9377
  · exact FacP14.primeP111872248171
  · exact FacP21.primeP2328855706758562073

private theorem hprime_3196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1909991, 1), (303546367, 1), (14807427181681881326023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1909991
  · exact FacP10.primeP303546367
  · exact FacP24.primeP14807427181681881326023

private theorem hprime_3197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (47, 1), (966957285144803519884067697143959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP966957285144803519884067697143959

private theorem hprime_3198 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (43, 1), (1153, 1), (20183, 1), (105075853, 1), (132541624869529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP1153
  · exact FacP1.primeP20183
  · exact FacP9.primeP105075853
  · exact FacP18.primeP132541624869529

private theorem hprime_3199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2081, 1), (599779, 1), (69277051, 1), (2545783843, 1), (2720855971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2081
  · exact FacP5.primeP599779
  · exact FacP9.primeP69277051
  · exact FacP12.primeP2545783843
  · exact FacP12.primeP2720855971

def facTablePart_07 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 175765340279, Q := 167315682240, lo := 5230242, hi := 10460481, k := 4202958010055, N0 := 483229589783469375671279066954357164345, pe := [(5, 1), (7, 1), (23, 1), (3209, 1), (571670329, 1), (92132452403, 1), (3551645727463, 1)], hprime := hprime_2800, heq := rfl },
  { C := 125067215, D := 65691648, P := 69801209033, Q := 66445733760, lo := 523087, hi := 1046171, k := 16689137119865, N0 := 76210301309882260169841099878116691335, pe := [(5, 1), (7, 1), (409, 1), (2179, 1), (910906831, 1), (2682199870248239887241, 1)], hprime := hprime_2801, heq := rfl },
  { C := 125067215, D := 65691648, P := 139820651021, Q := 133099209600, lo := 523101, hi := 1046199, k := 33429559465085, N0 := 305795033911370311506731444796745558915, pe := [(5, 1), (7, 1), (3390143597, 1), (2577177254859595439867747077, 1)], hprime := hprime_2802, heq := rfl },
  { C := 125067215, D := 65691648, P := 213663511109, Q := 203392304640, lo := 523116, hi := 1046228, k := 51083115102005, N0 := 714082697394288952263757885042584584395, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (30588250049016446873581404371068091, 1)], hprime := hprime_2803, heq := rfl },
  { C := 125067215, D := 65691648, P := 139810379783, Q := 133089432000, lo := 523347, hi := 1046691, k := 33411375757655, N0 := 305750107823403032850001776140148082345, pe := [(5, 1), (7, 1), (397, 1), (39945593, 1), (550857408973917584226342727, 1)], hprime := hprime_2804, heq := rfl },
  { C := 125067215, D := 65691648, P := 213632824331, Q := 203363092800, lo := 523429, hi := 1046856, k := 51045155460635, N0 := 713877595354005427537177078365863291365, pe := [(5, 1), (7, 1), (23, 1), (656683815797, 1), (1350428387217029533818269, 1)], hprime := hprime_2805, heq := rfl },
  { C := 125067215, D := 65691648, P := 139803532291, Q := 133082913600, lo := 523511, hi := 1047020, k := 33399253286035, N0 := 305720158931655969261631603483727577965, pe := [(5, 1), (7, 1), (13, 1), (61, 1), (20129, 1), (302723, 1), (392540849, 1), (4605007788792221, 1)], hprime := hprime_2806, heq := rfl },
  { C := 125067215, D := 65691648, P := 13354026293, Q := 12712073136, lo := 523544, hi := 1047084, k := 3190098452261, N0 := 2789409281567378601144091193506570459, pe := [(7, 1), (17, 2), (23, 1), (3257, 1), (38183, 1), (17759011, 1), (27144505887310631, 1)], hprime := hprime_2807, heq := rfl },
  { C := 125067215, D := 65691648, P := 213619185763, Q := 203350109760, lo := 523569, hi := 1047135, k := 51028284508915, N0 := 713786448347759481096630057522388694285, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (867037, 1), (24842229773, 1), (957361055971201459, 1)], hprime := hprime_2808, heq := rfl },
  { C := 125067215, D := 65691648, P := 9438430297, Q := 8984707200, lo := 523637, hi := 1047271, k := 2254313518345, N0 := 1393436984362409387693808688687057655, pe := [(5, 1), (7, 1), (41, 1), (1439, 1), (256805068853, 1), (2627671354698680639, 1)], hprime := hprime_2809, heq := rfl },
  { C := 125067215, D := 65691648, P := 213612366479, Q := 203343618240, lo := 523639, hi := 1047275, k := 51019849033055, N0 := 713740877026813958669725778872846621345, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (114089, 1), (246607, 1), (470349529142843360237369, 1)], hprime := hprime_2810, heq := rfl },
  { C := 125067215, D := 65691648, P := 92721259781, Q := 88263974400, lo := 523715, hi := 1047427, k := 22142630442485, N0 := 134476511593353980222851510859613653515, pe := [(5, 1), (7, 1), (89, 1), (727, 1), (2441, 1), (21522920211761, 1), (1130277279753343, 1)], hprime := hprime_2811, heq := rfl },
  { C := 125067215, D := 65691648, P := 14857137241, Q := 14142902400, lo := 5238426, hi := 10476849, k := 354713656585, N0 := 3452687808505137222447866623000519415, pe := [(5, 1), (23, 1), (73, 1), (193, 1), (92717, 1), (2491961, 1), (64532581, 1), (142922187437, 1)], hprime := hprime_2812, heq := rfl },
  { C := 125067215, D := 65691648, P := 213591908627, Q := 203324143680, lo := 523849, hi := 1047694, k := 50994542605475, N0 := 713604171792687194562489870013001304925, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (2927, 1), (1389277, 1), (2294702170039819704633277, 1)], hprime := hprime_2813, heq := rfl },
  { C := 125067215, D := 65691648, P := 213561221849, Q := 203294931840, lo := 524164, hi := 1048324, k := 50956582964105, N0 := 713399138490993369827039864160429618295, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (1361, 1), (2113, 1), (70627, 1), (926089, 1), (362420070601108997, 1)], hprime := hprime_2814, heq := rfl },
  { C := 125067215, D := 65691648, P := 139772718577, Q := 133053580800, lo := 524252, hi := 1048501, k := 33344702163745, N0 := 305585407071082292723516930364815660255, pe := [(5, 1), (7, 1), (49783, 1), (133859423, 1), (590791297, 1), (2217688093088141, 1)], hprime := hprime_2815, heq := rfl },
  { C := 125067215, D := 65691648, P := 213547583281, Q := 203281948800, lo := 524304, hi := 1048604, k := 50939712012385, N0 := 713308022035231734493662088127688179615, pe := [(5, 1), (7, 1), (23, 1), (882722167, 1), (961751423, 1), (1043744878638023323, 1)], hprime := hprime_2816, heq := rfl },
  { C := 125067215, D := 65691648, P := 139769294831, Q := 133050321600, lo := 524335, hi := 1048666, k := 33338640927935, N0 := 305570436475694117513176017577358816065, pe := [(5, 1), (7, 1), (11821, 1), (19250833395379, 1), (38365382936920266701, 1)], hprime := hprime_2817, heq := rfl },
  { C := 125067215, D := 65691648, P := 43030522991, Q := 40961894400, lo := 5244318, hi := 10488633, k := 1026198102335, N0 := 28962782973178218751988904574154153665, pe := [(5, 1), (7, 3), (17, 1), (993407064763444306362164451180043, 1)], hprime := hprime_2818, heq := rfl },
  { C := 125067215, D := 65691648, P := 175755111353, Q := 167305944960, lo := 5245730, hi := 10491457, k := 4190304796265, N0 := 483173346614624808721870524378790166935, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (3677, 1), (22916596357, 1), (73433057203568485499, 1)], hprime := hprime_2819, heq := rfl },
  { C := 125067215, D := 65691648, P := 213516896503, Q := 203252736960, lo := 524619, hi := 1049236, k := 50901752371015, N0 := 713103031285998200228912101832923392185, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (97, 1), (311, 1), (331, 1), (2017, 1), (234654701, 1), (14418423430916801, 1)], hprime := hprime_2820, heq := rfl },
  { C := 125067215, D := 65691648, P := 139752176101, Q := 133034025600, lo := 524748, hi := 1049492, k := 33308334748885, N0 := 305495588999446608009820272984008035115, pe := [(5, 1), (7, 1), (30024571, 1), (211337617103, 1), (1375571858619722453, 1)], hprime := hprime_2821, heq := rfl },
  { C := 125067215, D := 65691648, P := 52856014649, Q := 50315126400, lo := 524776, hi := 1049549, k := 12596938981865, N0 := 43699514706814071704645600775370522135, pe := [(5, 1), (7, 2), (53, 1), (163, 1), (793769, 1), (26010752807571586395561053, 1)], hprime := hprime_2822, heq := rfl },
  { C := 125067215, D := 65691648, P := 213496438651, Q := 203233262400, lo := 524830, hi := 1049657, k := 50876445943435, N0 := 712966387152840058336014682594544392565, pe := [(5, 1), (7, 1), (23, 1), (72105029, 1), (46049040743, 1), (266739314983939739, 1)], hprime := hprime_2823, heq := rfl },
  { C := 125067215, D := 65691648, P := 92700590369, Q := 88244298240, lo := 524853, hi := 1049704, k := 22089671546705, N0 := 134416562743810961470534888495039211695, pe := [(5, 1), (7, 1), (449, 1), (1657, 1), (5701, 1), (19009, 1), (136063033237, 1), (350078493733, 1)], hprime := hprime_2824, heq := rfl },
  { C := 125067215, D := 65691648, P := 213479390441, Q := 203217033600, lo := 525006, hi := 1050008, k := 50855357253785, N0 := 712852527043521589561542478851790010215, pe := [(5, 1), (7, 1), (23, 1), (6932137, 1), (127742872002538016088217787299, 1)], hprime := hprime_2825, heq := rfl },
  { C := 125067215, D := 65691648, P := 213475980799, Q := 203213787840, lo := 525041, hi := 1050079, k := 50851139515855, N0 := 712829756112746621203332653989336746545, pe := [(5, 1), (7, 1), (23, 1), (577, 1), (1699, 1), (82567, 1), (579270016067, 1), (18885704650627, 1)], hprime := hprime_2826, heq := rfl },
  { C := 125067215, D := 65691648, P := 139738481117, Q := 133020988800, lo := 525078, hi := 1050154, k := 33284089805645, N0 := 305435717619280640265154260522047538355, pe := [(5, 1), (7, 1), (47, 1), (213491, 1), (1395659, 1), (623153484434692606171471, 1)], hprime := hprime_2827, heq := rfl },
  { C := 125067215, D := 65691648, P := 175751701711, Q := 167302699200, lo := 5250914, hi := 10501825, k := 4186087058335, N0 := 483154599619069103336524087444332909665, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (491, 1), (26813, 1), (32255539, 1), (108721561657479575813, 1)], hprime := hprime_2828, heq := rfl },
  { C := 125067215, D := 65691648, P := 213455522947, Q := 203194313280, lo := 525252, hi := 1050501, k := 50825833088275, N0 := 712693138165717888830866016017300454125, pe := [(5, 3), (7, 1), (23, 1), (47, 1), (139721, 1), (5392710980950886136042910919, 1)], hprime := hprime_2829, heq := rfl },
  { C := 125067215, D := 65691648, P := 213445294021, Q := 203184576000, lo := 525357, hi := 1050712, k := 50813179874485, N0 := 712624834102102786929713468518721565515, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (370813, 1), (155062392811577, 1), (290487714909191, 1)], hprime := hprime_2830, heq := rfl },
  { C := 125067215, D := 65691648, P := 92690255663, Q := 88234460160, lo := 525425, hi := 1050846, k := 22063192098815, N0 := 134386593331066000294255543671954192385, pe := [(5, 1), (7, 1), (5347, 1), (6101, 1), (117700061934070888837194361813, 1)], hprime := hprime_2831, heq := rfl },
  { C := 125067215, D := 65691648, P := 213438474737, Q := 203178084480, lo := 525428, hi := 1050853, k := 50804744398625, N0 := 712579299878173927990086129996498327775, pe := [(5, 2), (7, 1), (23, 1), (122527, 1), (7230043, 1), (198815851133, 1), (1005179517127, 1)], hprime := hprime_2832, heq := rfl },
  { C := 125067215, D := 65691648, P := 139721362387, Q := 133004692800, lo := 525492, hi := 1050982, k := 33253783626595, N0 := 305360886645113230406844973960497077405, pe := [(5, 1), (7, 1), (113, 1), (743, 1), (103914967559034164773229441567737, 1)], hprime := hprime_2833, heq := rfl },
  { C := 125067215, D := 65691648, P := 213414607243, Q := 203155364160, lo := 525675, hi := 1051346, k := 50775220233115, N0 := 712419941550854538366578911972741930085, pe := [(5, 1), (7, 1), (23, 1), (884993716212241662567178772636946497, 1)], hprime := hprime_2834, heq := rfl },
  { C := 125067215, D := 65691648, P := 10976452391, Q := 10448793600, lo := 525721, hi := 1051438, k := 2611269244535, N0 := 1884567860297581204694982903673219465, pe := [(5, 1), (7, 1), (1261366123, 1), (3086512225613, 1), (13830394610701, 1)], hprime := hprime_2835, heq := rfl },
  { C := 125067215, D := 65691648, P := 139707667403, Q := 132991656000, lo := 525824, hi := 1051646, k := 33229538683355, N0 := 305301028466611342378216127923976836645, pe := [(5, 1), (7, 1), (7333, 1), (117763, 1), (2348318633, 1), (4301427953847708721, 1)], hprime := hprime_2836, heq := rfl },
  { C := 125067215, D := 65691648, P := 175744882427, Q := 167296207680, lo := 5261312, hi := 10522621, k := 4177651582475, N0 := 483117106719046417962515829461516007925, pe := [(5, 2), (7, 1), (23, 1), (571, 1), (21079599859, 1), (9972132953194989970973, 1)], hprime := hprime_2837, heq := rfl },
  { C := 125067215, D := 65691648, P := 213356643329, Q := 203100186240, lo := 526275, hi := 1052547, k := 50703518688305, N0 := 712033002664255061969758119883971206095, pe := [(5, 1), (7, 1), (23, 1), (1998723383, 1), (442538999799100507605836213, 1)], hprime := hprime_2838, heq := rfl },
  { C := 125067215, D := 65691648, P := 84157233409, Q := 80111485440, lo := 52627970, hi := 105255937, k := 199994624305, N0 := 110782169637773793838690794920917350095, pe := [(5, 1), (7, 2), (17, 1), (523, 1), (50857285003993395678129360312041, 1)], hprime := hprime_2839, heq := rfl },
  { C := 125067215, D := 65691648, P := 213343004761, Q := 203087203200, lo := 526417, hi := 1052830, k := 50686647736585, N0 := 711941973495591458371149614739038791415, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (20721433, 1), (422578656484661062128242791, 1)], hprime := hprime_2840, heq := rfl },
  { C := 125067215, D := 65691648, P := 6534716407, Q := 6220569600, lo := 5265732, hi := 10531461, k := 155207105095, N0 := 667944734090563637838724632394302905, pe := [(5, 1), (7, 1), (19, 1), (18697961, 1), (1653935134829, 1), (32479262731453, 1)], hprime := hprime_2841, heq := rfl },
  { C := 125067215, D := 65691648, P := 213325956551, Q := 203070974400, lo := 526594, hi := 1053184, k := 50665559046935, N0 := 711828195217927394348023602453605369065, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (101, 1), (293, 1), (2099, 1), (26340400063, 1), (12568604221214291, 1)], hprime := hprime_2842, heq := rfl },
  { C := 125067215, D := 65691648, P := 34824879259, Q := 33150781440, lo := 526726, hi := 1053450, k := 8268928432555, N0 := 18969986480841290289862046833479861845, pe := [(5, 1), (7, 1), (29, 1), (5939, 1), (31219, 1), (46727, 1), (404849, 1), (5328533447512861, 1)], hprime := hprime_2843, heq := rfl },
  { C := 125067215, D := 65691648, P := 213305498699, Q := 203051499840, lo := 526806, hi := 1053609, k := 50640252619355, N0 := 711691673286706496883803162458159003045, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (3522267072265999341188305968464819, 1)], hprime := hprime_2844, heq := rfl },
  { C := 125067215, D := 65691648, P := 10974758189, Q := 10447180800, lo := 526821, hi := 1053638, k := 2605415243165, N0 := 1883986136224768822383588653958324835, pe := [(5, 1), (7, 1), (5659, 1), (52277133869, 1), (181952570451849014911, 1)], hprime := hprime_2845, heq := rfl },
  { C := 125067215, D := 65691648, P := 213302089057, Q := 203048254080, lo := 526842, hi := 1053680, k := 50636034881425, N0 := 711668920904439860269231807659365156975, pe := [(5, 2), (7, 1), (23, 1), (6361, 1), (282236965841, 1), (98485620472558970639, 1)], hprime := hprime_2846, heq := rfl },
  { C := 125067215, D := 65691648, P := 213295269773, Q := 203041762560, lo := 526913, hi := 1053822, k := 50627599405565, N0 := 711623417230995312436773713947875077635, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (47, 1), (1446815458277328302928248597549837, 1)], hprime := hprime_2847, heq := rfl },
  { C := 125067215, D := 65691648, P := 213285040847, Q := 203032025280, lo := 527019, hi := 1054035, k := 50614946191775, N0 := 711555164448550304179798113095883990625, pe := [(5, 5), (7, 1), (23, 1), (15415006129, 1), (91746388063189437815533, 1)], hprime := hprime_2848, heq := rfl },
  { C := 125067215, D := 65691648, P := 25158135173, Q := 23948736000, lo := 527043, hi := 1054084, k := 5970033202805, N0 := 9900216105213841537215847047136717195, pe := [(5, 1), (7, 1), (41729, 1), (567949, 1), (591324517079, 1), (20183822949803, 1)], hprime := hprime_2849, heq := rfl },
  { C := 125067215, D := 65691648, P := 213274811921, Q := 203022288000, lo := 527126, hi := 1054248, k := 50602292977985, N0 := 711486914939371472112876359902185742015, pe := [(5, 1), (7, 1), (23, 2), (167, 1), (211674929, 1), (1087069490331040797490307, 1)], hprime := hprime_2850, heq := rfl },
  { C := 125067215, D := 65691648, P := 69759616337, Q := 66406139520, lo := 527169, hi := 1054335, k := 16550036366465, N0 := 76119503833214863165386789173597707135, pe := [(5, 1), (7, 1), (227, 1), (16091, 1), (41861513, 1), (14223421867000198904221, 1)], hprime := hprime_2851, heq := rfl },
  { C := 125067215, D := 65691648, P := 213261173353, Q := 203009304960, lo := 527268, hi := 1054532, k := 50585422026265, N0 := 711395920685547081208175563112376936935, pe := [(5, 1), (7, 1), (23, 1), (883721640603164076035000699518480667, 1)], hprime := hprime_2852, heq := rfl },
  { C := 125067215, D := 65691648, P := 6602926877, Q := 6285511680, lo := 527268, hi := 1054533, k := 1566209859725, N0 := 681962913301248318301897937907490675, pe := [(5, 2), (7, 2), (556704419021427198613794235026523, 1)], hprime := hprime_2853, heq := rfl },
  { C := 125067215, D := 65691648, P := 92652361741, Q := 88198387200, lo := 527531, hi := 1055060, k := 21966100789885, N0 := 134276734071448862010170568924980938115, pe := [(5, 1), (7, 1), (47, 1), (6068346953, 1), (13451306360136953600730679, 1)], hprime := hprime_2854, heq := rfl },
  { C := 125067215, D := 65691648, P := 139635768737, Q := 132923212800, lo := 527575, hi := 1055146, k := 33102252731345, N0 := 304986869291610344824019024751080772655, pe := [(5, 1), (7, 1), (2617, 1), (39509, 1), (165214531129, 1), (510111477416342209, 1)], hprime := hprime_2855, heq := rfl },
  { C := 125067215, D := 65691648, P := 213210028723, Q := 202960618560, lo := 527801, hi := 1055600, k := 50522155957315, N0 := 711054744060420071658066829740230525885, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (34564574062717, 1), (543723483376953915043, 1)], hprime := hprime_2856, heq := rfl },
  { C := 125067215, D := 65691648, P := 139625497499, Q := 132913435200, lo := 527826, hi := 1055648, k := 33084069023915, N0 := 304942002611131424889456605008964448085, pe := [(5, 1), (7, 1), (13, 2), (3951083120929123, 1), (13048071650001823013, 1)], hprime := hprime_2857, heq := rfl },
  { C := 125067215, D := 65691648, P := 10973063987, Q := 10445568000, lo := 527925, hi := 1055848, k := 2599561241795, N0 := 1883404501948440492460155874432998205, pe := [(5, 1), (7, 1), (71762759, 1), (4253929613009, 1), (176273136802073, 1)], hprime := hprime_2858, heq := rfl },
  { C := 125067215, D := 65691648, P := 213192980513, Q := 202944389760, lo := 527979, hi := 1055956, k := 50501067267665, N0 := 710941036703523158419440850051141935535, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (7399969810631, 1), (7020351115366174672981, 1)], hprime := hprime_2859, heq := rfl },
  { C := 125067215, D := 65691648, P := 139618650007, Q := 132906916800, lo := 527993, hi := 1055984, k := 33071946552295, N0 := 304912093324376600449197931628864711705, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (211, 1), (1610443, 1), (133697141791, 1), (268947269303957, 1)], hprime := hprime_2860, heq := rfl },
  { C := 125067215, D := 65691648, P := 32469793339, Q := 30908908800, lo := 528121, hi := 1056239, k := 7689373123915, N0 := 16490993839012664368513003555224124085, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (311, 1), (401, 1), (107269, 1), (215772468493, 1), (244724769139, 1)], hprime := hprime_2861, heq := rfl },
  { C := 125067215, D := 65691648, P := 15674080199, Q := 14920597440, lo := 528134, hi := 1056266, k := 3711780786455, N0 := 3842836522621187210952891424251571945, pe := [(5, 1), (7, 2), (311, 1), (71987, 1), (305331269, 1), (2294563486991773117, 1)], hprime := hprime_2862, heq := rfl },
  { C := 125067215, D := 65691648, P := 175731243859, Q := 167283224640, lo := 5282236, hi := 10564468, k := 4160780630755, N0 := 483042125283355948801237777040272655645, pe := [(5, 1), (7, 1), (23, 1), (4421, 1), (60779, 1), (2233135424493472205617504271, 1)], hprime := hprime_2863, heq := rfl },
  { C := 125067215, D := 65691648, P := 139608378769, Q := 132897139200, lo := 528245, hi := 1056487, k := 33053762844865, N0 := 304867232144591047062984331230681827135, pe := [(5, 1), (7, 1), (34151681, 1), (255053106960922820471735516981, 1)], hprime := hprime_2864, heq := rfl },
  { C := 125067215, D := 65691648, P := 92638582133, Q := 88185269760, lo := 528302, hi := 1056601, k := 21930794859365, N0 := 134236796387606676411648483148551111835, pe := [(5, 1), (7, 1), (570403, 1), (180657403, 1), (37219108881245855205209, 1)], hprime := hprime_2865, heq := rfl },
  { C := 125067215, D := 65691648, P := 3695733563, Q := 3518072640, lo := 528305, hi := 1056607, k := 874904184395, N0 := 213643206858053108951901454783060405, pe := [(5, 1), (23, 1), (619, 1), (81364999, 1), (36886120055341913383987, 1)], hprime := hprime_2866, heq := rfl },
  { C := 125067215, D := 65691648, P := 139604955023, Q := 132893880000, lo := 528329, hi := 1056655, k := 33047701609055, N0 := 304852279151421644807359640343811990945, pe := [(5, 1), (7, 1), (149, 1), (134285313573289, 1), (435317990635564917607, 1)], hprime := hprime_2867, heq := rfl },
  { C := 125067215, D := 65691648, P := 213152064809, Q := 202905440640, lo := 528408, hi := 1056812, k := 50450454412505, N0 := 710668176143987230134015438924648153895, pe := [(5, 1), (7, 1), (23, 1), (599, 1), (78274303, 1), (14190056921, 1), (1326908018926747, 1)], hprime := hprime_2868, heq := rfl },
  { C := 125067215, D := 65691648, P := 52835049053, Q := 50295168000, lo := 528413, hi := 1056824, k := 12505266630605, N0 := 43664853758254299790907506304271929395, pe := [(5, 1), (7, 1), (29, 1), (2127269, 1), (25119793, 1), (400608823, 1), (2009587821623, 1)], hprime := hprime_2869, heq := rfl },
  { C := 125067215, D := 65691648, P := 139598107531, Q := 132887361600, lo := 528497, hi := 1056990, k := 33035579137435, N0 := 304822374265221513605780022438859006565, pe := [(5, 1), (7, 1), (943724298931787327, 1), (9228554041842624617, 1)], hprime := hprime_2870, heq := rfl },
  { C := 125067215, D := 65691648, P := 213131606957, Q := 202885966080, lo := 528622, hi := 1057241, k := 50425147984925, N0 := 710531765503816323131625819311158293475, pe := [(5, 2), (7, 1), (23, 1), (307, 1), (107924585569987, 1), (5327934151829380211, 1)], hprime := hprime_2871, heq := rfl },
  { C := 125067215, D := 65691648, P := 13396950613, Q := 12752933760, lo := 528824, hi := 1057644, k := 3168398020165, N0 := 2807370242299811314220945826465903035, pe := [(5, 1), (7, 2), (19, 1), (239, 1), (2522699, 1), (1000268680611135683569777, 1)], hprime := hprime_2872, heq := rfl },
  { C := 125067215, D := 65691648, P := 28686966551, Q := 27307929600, lo := 528828, hi := 1057653, k := 6784452236135, N0 := 12872326101315141562309474646849907865, pe := [(5, 1), (7, 1), (17, 1), (647, 1), (460525585987, 1), (72607590227902793303, 1)], hprime := hprime_2873, heq := rfl },
  { C := 125067215, D := 65691648, P := 213107739463, Q := 202863245760, lo := 528873, hi := 1057742, k := 50395623819415, N0 := 710372636305129266811887937367900583785, pe := [(5, 1), (7, 1), (23, 1), (119953, 1), (159721, 1), (2628359, 1), (17523970966488066811, 1)], hprime := hprime_2874, heq := rfl },
  { C := 125067215, D := 65691648, P := 92628247427, Q := 88175431680, lo := 528882, hi := 1057760, k := 21904315411475, N0 := 134206847022967908034885003762274898925, pe := [(5, 2), (7, 1), (83, 1), (89, 1), (313, 1), (18675599, 1), (17760273438448941779279, 1)], hprime := hprime_2875, heq := rfl },
  { C := 125067215, D := 65691648, P := 139574141309, Q := 132864547200, lo := 529086, hi := 1058168, k := 32993150486765, N0 := 304717718714977124151783880393783785235, pe := [(5, 1), (7, 1), (17, 1), (8887, 1), (57626940439860153420544195968199, 1)], hprime := hprime_2876, heq := rfl },
  { C := 125067215, D := 65691648, P := 213087281611, Q := 202843771200, lo := 529088, hi := 1058172, k := 50370317391835, N0 := 710236254033265220123298330792948656165, pe := [(5, 1), (7, 1), (23, 1), (5413, 1), (14639, 1), (532512089, 1), (20908748914195635611, 1)], hprime := hprime_2877, heq := rfl },
  { C := 125067215, D := 65691648, P := 213080462327, Q := 202837279680, lo := 529159, hi := 1058315, k := 50361881915975, N0 := 710190796185547138951594104297558314425, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (357118529, 1), (13353498036681278738304109, 1)], hprime := hprime_2878, heq := rfl },
  { C := 125067215, D := 65691648, P := 69738819989, Q := 66386342400, lo := 529236, hi := 1058469, k := 16480485989765, N0 := 76074125390111206177968959376047514235, pe := [(5, 1), (7, 1), (4093, 1), (4253, 1), (124862433934044460512244786849, 1)], hprime := hprime_2879, heq := rfl },
  { C := 125067215, D := 65691648, P := 213070233401, Q := 202827542400, lo := 529267, hi := 1058531, k := 50349228702185, N0 := 710122612141691830685749304269716833815, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (13209463, 1), (458658879293, 1), (5020702583387653, 1)], hprime := hprime_2880, heq := rfl },
  { C := 125067215, D := 65691648, P := 92621357623, Q := 88168872960, lo := 529269, hi := 1058535, k := 21886662446215, N0 := 134186882636181524746627486526684164985, pe := [(5, 1), (7, 2), (362604988382239, 1), (1510463394957420542827, 1)], hprime := hprime_2881, heq := rfl },
  { C := 125067215, D := 65691648, P := 213066823759, Q := 202824296640, lo := 529303, hi := 1058602, k := 50345010964255, N0 := 710099884854465878194924114851168082145, pe := [(5, 1), (7, 1), (23, 1), (8623, 1), (9187, 1), (12041, 1), (775681, 1), (1192190753827488409, 1)], hprime := hprime_2882, heq := rfl },
  { C := 125067215, D := 65691648, P := 139563870071, Q := 132854769600, lo := 529338, hi := 1058674, k := 32974966779335, N0 := 304672871836994323791277210289827844665, pe := [(5, 1), (7, 1), (131, 1), (167, 1), (397903697734730308793027524392647, 1)], hprime := hprime_2883, heq := rfl },
  { C := 125067215, D := 65691648, P := 13346297989, Q := 12704716080, lo := 529348, hi := 1058694, k := 3153290269045, N0 := 2786181557704528039959982817994927755, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (251, 1), (269, 1), (1579, 1), (32638608851, 1), (58509291656273, 1)], hprime := hprime_2884, heq := rfl },
  { C := 125067215, D := 65691648, P := 8090128661, Q := 7701220800, lo := 529383, hi := 1058763, k := 1911304807685, N0 := 1023761127930882785791024031190424315, pe := [(5, 1), (7, 2), (13, 1), (2153, 1), (149294967619331907475462157683, 1)], hprime := hprime_2885, heq := rfl },
  { C := 125067215, D := 65691648, P := 12716838103, Q := 12105515520, lo := 529511, hi := 1059018, k := 3003648660775, N0 := 2529566278315920659039249350155217625, pe := [(5, 3), (7, 1), (1542727, 1), (1959331417, 1), (956403215068917157, 1)], hprime := hprime_2886, heq := rfl },
  { C := 125067215, D := 65691648, P := 139546751341, Q := 132838473600, lo := 529760, hi := 1059518, k := 32944660600285, N0 := 304598134374614145254897852575145863715, pe := [(5, 1), (7, 1), (29, 1), (67217, 1), (4464595029723438120603548533093, 1)], hprime := hprime_2887, heq := rfl },
  { C := 125067215, D := 65691648, P := 10970240317, Q := 10442880000, lo := 529778, hi := 1059553, k := 2589804572845, N0 := 1882435311035635614561015620089827155, pe := [(5, 1), (7, 1), (37, 1), (337039, 1), (4312907410714245595562049331, 1)], hprime := hprime_2888, heq := rfl },
  { C := 125067215, D := 65691648, P := 213019088771, Q := 202778856000, lo := 529806, hi := 1059608, k := 50285962633235, N0 := 709781741021407932207333019004902006765, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (89, 1), (582760375726238383046584277056321, 1)], hprime := hprime_2889, heq := rfl },
  { C := 125067215, D := 65691648, P := 69731887873, Q := 66379743360, lo := 529929, hi := 1059854, k := 16457302530865, N0 := 76059002249110734073245879155339568335, pe := [(5, 1), (7, 1), (67, 1), (26723, 1), (101486027, 1), (11959590630975978995383, 1)], hprime := hprime_2890, heq := rfl },
  { C := 125067215, D := 65691648, P := 2140176349, Q := 2037294000, lo := 529967, hi := 1059931, k := 505062725965, N0 := 71645166843799216202706414525114035, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (149, 1), (158771, 1), (2939191, 1), (8318243, 1), (218886427, 1)], hprime := hprime_2891, heq := rfl },
  { C := 125067215, D := 65691648, P := 15468185087, Q := 14724600000, lo := 529968, hi := 1059934, k := 3650345977295, N0 := 3742540404792169135929796103382022705, pe := [(5, 1), (23, 1), (53, 1), (257399, 1), (2385535766979231881092818361, 1)], hprime := hprime_2892, heq := rfl },
  { C := 125067215, D := 65691648, P := 139533056357, Q := 132825436800, lo := 530098, hi := 1060194, k := 32920415657045, N0 := 304538351005542042283812949616120406955, pe := [(5, 1), (7, 1), (41, 1), (148353052747, 1), (1430518910537978053068019, 1)], hprime := hprime_2893, heq := rfl },
  { C := 125067215, D := 65691648, P := 44893696651, Q := 42735571200, lo := 530218, hi := 1060433, k := 10589503278235, N0 := 31525248064032037728391348624097489765, pe := [(5, 1), (7, 1), (4564207, 1), (4992761814211, 1), (39526129350535027, 1)], hprime := hprime_2894, heq := rfl },
  { C := 125067215, D := 65691648, P := 212964534499, Q := 202726923840, lo := 530382, hi := 1060760, k := 50218478826355, N0 := 709418235356439739956283894639835516045, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (463, 1), (1433546202233, 1), (5289809841670961261, 1)], hprime := hprime_2895, heq := rfl },
  { C := 125067215, D := 65691648, P := 65271071227, Q := 62133261120, lo := 5305144, hi := 10610286, k := 1538746728715, N0 := 66639007587628793038823050704859184885, pe := [(5, 1), (7, 1), (107, 1), (439, 1), (563, 1), (71995239975953181004366219489, 1)], hprime := hprime_2896, heq := rfl },
  { C := 125067215, D := 65691648, P := 212947486289, Q := 202710695040, lo := 530562, hi := 1061121, k := 50197390136705, N0 := 709304658930189874319811821282460461695, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (79, 1), (16163953219441, 1), (9718604463798264971, 1)], hprime := hprime_2897, heq := rfl },
  { C := 125067215, D := 65691648, P := 212944076647, Q := 202707449280, lo := 530598, hi := 1061193, k := 50193172398775, N0 := 709281944736028626589202022497083063625, pe := [(5, 3), (7, 1), (19, 1), (23, 1), (1854938070574772478821057920881551, 1)], hprime := hprime_2898, heq := rfl },
  { C := 125067215, D := 65691648, P := 92597243309, Q := 88145917440, lo := 530629, hi := 1061255, k := 21824877067805, N0 := 134117018977157795704110431040255066595, pe := [(5, 1), (7, 2), (2232941, 1), (47264593, 1), (5186861324359534134787, 1)], hprime := hprime_2899, heq := rfl },
  { C := 125067215, D := 65691648, P := 212927028437, Q := 202691220480, lo := 530779, hi := 1061554, k := 50172083709125, N0 := 709168379220666014919576108000684137275, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (67, 1), (122992570352723, 1), (362391319310394449, 1)], hprime := hprime_2900, heq := rfl },
  { C := 125067215, D := 65691648, P := 175714195649, Q := 167266995840, lo := 5308630, hi := 10617256, k := 4139691941105, N0 := 482948406671908302824774830659450561295, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (1136897, 1), (6679695195985578251696428013, 1)], hprime := hprime_2901, heq := rfl },
  { C := 125067215, D := 65691648, P := 50245797947, Q := 47830305600, lo := 5308725, hi := 10617447, k := 1183731249995, N0 := 39489945569643536270809665362702798005, pe := [(5, 1), (7, 1), (61, 1), (4493, 1), (44003737, 1), (536255857, 1), (174457895100199, 1)], hprime := hprime_2902, heq := rfl },
  { C := 125067215, D := 65691648, P := 69721489699, Q := 66369844800, lo := 530972, hi := 1061940, k := 16422527342515, N0 := 76036320356391976126551442929098385485, pe := [(5, 1), (7, 3), (47, 1), (107, 1), (1543, 1), (9719, 1), (3891383, 1), (151071953926862341, 1)], hprime := hprime_2903, heq := rfl },
  { C := 125067215, D := 65691648, P := 7800589193, Q := 7425600000, lo := 531069, hi := 1062135, k := 1837049992505, N0 := 951793182954081636205501741062007495, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (881, 1), (12717163, 1), (1242343351, 1), (8840452309589, 1)], hprime := hprime_2904, heq := rfl },
  { C := 125067215, D := 65691648, P := 22972064537, Q := 21867753600, lo := 531100, hi := 1062197, k := 5409641011145, N0 := 8254444109407295469918083764940236855, pe := [(5, 1), (7, 1), (19, 1), (101, 1), (122897999097852981015679055533987, 1)], hprime := hprime_2905, heq := rfl },
  { C := 125067215, D := 65691648, P := 34814206057, Q := 33140620800, lo := 531107, hi := 1062212, k := 8198205035545, N0 := 18958360043364710473638311667257748455, pe := [(5, 1), (7, 1), (19, 1), (1153, 1), (951341, 1), (66313803383, 1), (391931042741053, 1)], hprime := hprime_2906, heq := rfl },
  { C := 125067215, D := 65691648, P := 175710786007, Q := 167263750080, lo := 5313941, hi := 10627878, k := 4135474203175, N0 := 482929664040707499026166857269383755225, pe := [(5, 2), (7, 1), (23, 2), (47, 1), (59, 1), (1881223055041706027095960370411, 1)], hprime := hprime_2907, heq := rfl },
  { C := 125067215, D := 65691648, P := 2019586159, Q := 1922500800, lo := 531413, hi := 1062823, k := 475307959615, N0 := 63798805375073950603033570533448385, pe := [(5, 1), (9467, 1), (37853, 1), (20965246849, 1), (1698360498680323, 1)], hprime := hprime_2908, heq := rfl },
  { C := 125067215, D := 65691648, P := 2290408297, Q := 2180304000, lo := 531573, hi := 1063143, k := 538883301145, N0 := 82056613896391745766516286901018855, pe := [(5, 1), (7, 1), (53, 1), (6449, 1), (20549, 1), (41765432003, 1), (7992260496967, 1)], hprime := hprime_2909, heq := rfl },
  { C := 125067215, D := 65691648, P := 212852016313, Q := 202619813760, lo := 531575, hi := 1063146, k := 50079293474665, N0 := 708668798970854337844999056940192528535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (283, 1), (7043, 1), (33975038349831404721593878471, 1)], hprime := hprime_2910, heq := rfl },
  { C := 125067215, D := 65691648, P := 212841787387, Q := 202610076480, lo := 531683, hi := 1063364, k := 50066640260875, N0 := 708600688029943631157023521280891105525, pe := [(5, 2), (7, 1), (23, 1), (1355243, 1), (1491079, 1), (87119998336631511657713, 1)], hprime := hprime_2911, heq := rfl },
  { C := 125067215, D := 65691648, P := 24562241173, Q := 23381487360, lo := 531747, hi := 1063490, k := 5777073695365, N0 := 9436778415576352994220521697840403835, pe := [(5, 1), (7, 1), (43, 1), (24509, 1), (619023437, 1), (11325101989, 1), (36493242391, 1)], hprime := hprime_2912, heq := rfl },
  { C := 125067215, D := 65691648, P := 15465633739, Q := 14722171200, lo := 531886, hi := 1063769, k := 3636585508315, N0 := 3741305879566010200523853456481243685, pe := [(5, 1), (23, 1), (32533094604921827830642203969402119, 1)], hprime := hprime_2913, heq := rfl },
  { C := 125067215, D := 65691648, P := 44886665807, Q := 42728878080, lo := 531948, hi := 1063893, k := 10553415334175, N0 := 31515374246548924748155673445797824225, pe := [(5, 2), (7, 1), (19, 1), (179, 1), (52951441587010416681069724779767, 1)], hprime := hprime_2914, heq := rfl },
  { C := 125067215, D := 65691648, P := 8101691963, Q := 7712228160, lo := 532016, hi := 1064029, k := 1904564522315, N0 := 1026689753889629613929286584752648885, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (4005636125522113, 1), (33136559511917107, 1)], hprime := hprime_2915, heq := rfl },
  { C := 125067215, D := 65691648, P := 10966851913, Q := 10439654400, lo := 532019, hi := 1064036, k := 2578096570105, N0 := 1881272611194044619837906038906437895, pe := [(5, 1), (7, 1), (53750646034115560566797315397326797, 1)], hprime := hprime_2916, heq := rfl },
  { C := 125067215, D := 65691648, P := 139454310199, Q := 132750475200, lo := 532052, hi := 1064102, k := 32781007233415, N0 := 304194710497730137750895318021146238585, pe := [(5, 1), (7, 1), (9241213, 1), (36063303907, 1), (26078891146497892741, 1)], hprime := hprime_2917, heq := rfl },
  { C := 125067215, D := 65691648, P := 122564971181, Q := 116672841600, lo := 5320802, hi := 10641601, k := 2880930982685, N0 := 234973980864209245745398047692847961315, pe := [(5, 1), (7, 1), (167, 1), (40200852158119631436338417056090327, 1)], hprime := hprime_2918, heq := rfl },
  { C := 125067215, D := 65691648, P := 212800871683, Q := 202571127360, lo := 532119, hi := 1064235, k := 50016027405715, N0 := 708328276998962566305659855226613797485, pe := [(5, 1), (7, 1), (23, 1), (3259, 1), (10072553, 1), (26804936172494461431164851, 1)], hprime := hprime_2919, heq := rfl },
  { C := 125067215, D := 65691648, P := 212794052399, Q := 202564635840, lo := 532192, hi := 1064381, k := 50007591929855, N0 := 708282880252213107348294118352689772545, pe := [(5, 1), (7, 1), (23, 1), (2359901, 1), (372835347597241746251848436369, 1)], hprime := hprime_2920, heq := rfl },
  { C := 125067215, D := 65691648, P := 139444038961, Q := 132740697600, lo := 532308, hi := 1064614, k := 32762823525985, N0 := 304149902124600903228830383324724378015, pe := [(5, 1), (7, 1), (59, 1), (147288088195932640788779846646355631, 1)], hprime := hprime_2921, heq := rfl },
  { C := 125067215, D := 65691648, P := 6853435331, Q := 6523977600, lo := 532358, hi := 1064712, k := 1610087396435, N0 := 734690479722782461566524042511387565, pe := [(5, 1), (7, 1), (23, 1), (61, 1), (139, 1), (27997, 1), (3844610956442762155701091, 1)], hprime := hprime_2922, heq := rfl },
  { C := 125067215, D := 65691648, P := 212759955979, Q := 202532178240, lo := 532556, hi := 1065109, k := 49965414550555, N0 := 708055918340240320495157751705021903845, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (6863, 1), (578402171, 1), (756240867750574427161, 1)], hprime := hprime_2923, heq := rfl },
  { C := 125067215, D := 65691648, P := 212749727053, Q := 202522440960, lo := 532665, hi := 1065327, k := 49952761336765, N0 := 707987836858725199517666844970356026435, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (5417, 1), (5581, 1), (8988568991, 1), (170339316802253399, 1)], hprime := hprime_2924, heq := rfl },
  { C := 125067215, D := 65691648, P := 212732678843, Q := 202506212160, lo := 532847, hi := 1065692, k := 49931672647115, N0 := 707874374996791500533079439653230316085, pe := [(5, 1), (7, 1), (23, 1), (557, 1), (12107, 1), (143886858361, 1), (906248796763488823, 1)], hprime := hprime_2925, heq := rfl },
  { C := 125067215, D := 65691648, P := 212729269201, Q := 202502966400, lo := 532884, hi := 1065765, k := 49927454909185, N0 := 707851683715493486132846574475902786815, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (1100524232488581979233119931709517, 1)], hprime := hprime_2926, heq := rfl },
  { C := 125067215, D := 65691648, P := 212722449917, Q := 202496474880, lo := 532957, hi := 1065911, k := 49919019433325, N0 := 707806302243986182729065460007345341075, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (617, 1), (2087, 1), (1538075281, 1), (1675280237412384529, 1)], hprime := hprime_2927, heq := rfl },
  { C := 125067215, D := 65691648, P := 212712220991, Q := 202486737600, lo := 533066, hi := 1066130, k := 49906366219535, N0 := 707738232764447041115105328019753204465, pe := [(5, 1), (7, 1), (23, 1), (123934477, 1), (719218811, 1), (9863330842578711779, 1)], hprime := hprime_2928, heq := rfl },
  { C := 125067215, D := 65691648, P := 139413225247, Q := 132711364800, lo := 533078, hi := 1066154, k := 32708272403695, N0 := 304015496807709319236691328873619180305, pe := [(5, 1), (7, 1), (6869, 1), (6642917, 1), (190359841659779325153228451, 1)], hprime := hprime_2929, heq := rfl },
  { C := 125067215, D := 65691648, P := 212708811349, Q := 202483491840, lo := 533103, hi := 1066203, k := 49902148481605, N0 := 707715543665326477508241694614620900795, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (93977141, 1), (23564059919325168278933647, 1)], hprime := hprime_2930, heq := rfl },
  { C := 125067215, D := 65691648, P := 74113027, Q := 70550272, lo := 533109, hi := 1066215, k := 17386946707, N0 := 85916559168145184715412947353453, pe := [(13, 1), (17, 1), (193, 1), (223, 1), (26539, 1), (249534191, 1), (1363979411363, 1)], hprime := hprime_2931, heq := rfl },
  { C := 125067215, D := 65691648, P := 10965157711, Q := 10438041600, lo := 533148, hi := 1066293, k := 2572242568735, N0 := 1880691395967975201058293453599095265, pe := [(5, 1), (7, 1), (5507, 1), (9757406915707152979627453130297, 1)], hprime := hprime_2932, heq := rfl },
  { C := 125067215, D := 65691648, P := 212691763139, Q := 202467263040, lo := 533285, hi := 1066568, k := 49881059791955, N0 := 707602103625167286457346607019447446445, pe := [(5, 1), (7, 1), (23, 1), (1307, 1), (1211983, 1), (554908170200395609974901829, 1)], hprime := hprime_2933, heq := rfl },
  { C := 125067215, D := 65691648, P := 92549014681, Q := 88100006400, lo := 533373, hi := 1066742, k := 21701306310985, N0 := 133977346234510529128869509312043065015, pe := [(5, 1), (7, 3), (127, 1), (615125209405250242780787903455123, 1)], hprime := hprime_2934, heq := rfl },
  { C := 125067215, D := 65691648, P := 212681534213, Q := 202457525760, lo := 533395, hi := 1066787, k := 49868406578165, N0 := 707534043965426673413548018006733825035, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (5261, 1), (725057, 1), (4347455445237603489724127, 1)], hprime := hprime_2935, heq := rfl },
  { C := 125067215, D := 65691648, P := 212657666719, Q := 202434805440, lo := 533651, hi := 1067299, k := 49838882412655, N0 := 707375250822067039272671828981540857745, pe := [(5, 1), (7, 1), (23, 1), (202882159789, 1), (209423449091, 1), (20681632329691, 1)], hprime := hprime_2936, heq := rfl },
  { C := 125067215, D := 65691648, P := 139382411533, Q := 132682032000, lo := 533851, hi := 1067699, k := 32653721281405, N0 := 303881121194561914605635898879754558595, pe := [(5, 1), (7, 1), (23, 1), (353, 1), (619, 1), (1021429, 1), (1691353168413388131288193, 1)], hprime := hprime_2937, heq := rfl },
  { C := 125067215, D := 65691648, P := 52803600659, Q := 50265230400, lo := 533970, hi := 1067938, k := 12367758103715, N0 := 43612888119268727347310402358279400285, pe := [(5, 1), (7, 1), (23, 1), (61, 1), (1301, 1), (682671599013091092231346989017, 1)], hprime := hprime_2938, heq := rfl },
  { C := 125067215, D := 65691648, P := 212626979941, Q := 202405593600, lo := 533981, hi := 1067959, k := 49800922771285, N0 := 707171114395305490611976081501206892715, pe := [(5, 1), (7, 1), (23, 1), (1783, 1), (1626652636441907, 1), (302888279234966323, 1)], hprime := hprime_2939, heq := rfl },
  { C := 125067215, D := 65691648, P := 212620160657, Q := 202399102080, lo := 534054, hi := 1068105, k := 49792487295425, N0 := 707125754745572695141887284754601702975, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (859, 1), (1721, 1), (6254651773948315432184627119, 1)], hprime := hprime_2940, heq := rfl },
  { C := 125067215, D := 65691648, P := 69690295177, Q := 66340149120, lo := 534127, hi := 1068251, k := 16318201777465, N0 := 75968294973465743801277459805084136135, pe := [(5, 1), (7, 1), (267049801, 1), (8127782553665309340696714661, 1)], hprime := hprime_2941, heq := rfl },
  { C := 125067215, D := 65691648, P := 14855861567, Q := 14141688000, lo := 5341585, hi := 10683167, k := 347833422095, N0 := 3452094906999784709013891054468017905, pe := [(5, 1), (17, 2), (23, 1), (17389, 1), (394926971, 1), (15125009015569352117, 1)], hprime := hprime_2942, heq := rfl },
  { C := 125067215, D := 65691648, P := 15132409027, Q := 14404965120, lo := 534175, hi := 1068347, k := 3542982885715, N0 := 3581821298538170144630782702123187885, pe := [(5, 1), (7, 1), (13, 1), (1613, 1), (4880430701836275515053899568919, 1)], hprime := hprime_2943, heq := rfl },
  { C := 125067215, D := 65691648, P := 20009607487, Q := 19047672000, lo := 53422210, hi := 106844416, k := 46844673295, N0 := 6262736006955474044323928925484286705, pe := [(5, 1), (7, 1), (73, 1), (131, 1), (20287, 1), (922325202642725820748079423, 1)], hprime := hprime_2944, heq := rfl },
  { C := 125067215, D := 65691648, P := 122558123689, Q := 116666323200, lo := 5342987, hi := 10685972, k := 2868808511065, N0 := 234947726238127156028094946422125760935, pe := [(5, 1), (7, 1), (19, 1), (173, 1), (425237, 1), (10086643562651, 1), (476130254144189, 1)], hprime := hprime_2945, heq := rfl },
  { C := 125067215, D := 65691648, P := 212596293163, Q := 202376381760, lo := 534311, hi := 1068619, k := 49762963129915, N0 := 706967007427939527661764962945508473285, pe := [(5, 1), (7, 1), (23, 1), (310313, 1), (826019, 1), (3426204328164986473939571, 1)], hprime := hprime_2946, heq := rfl },
  { C := 125067215, D := 65691648, P := 139361869057, Q := 132662476800, lo := 534367, hi := 1068732, k := 32617353866545, N0 := 303791553954543744496645403582311797455, pe := [(5, 1), (7, 1), (902481029, 1), (9617663314245174628537273697, 1)], hprime := hprime_2947, heq := rfl },
  { C := 125067215, D := 65691648, P := 212589473879, Q := 202369890240, lo := 534384, hi := 1068766, k := 49754527654055, N0 := 706921654324739084571783861515488960345, pe := [(5, 1), (7, 1), (23, 1), (878163545745017496362464424242843429, 1)], hprime := hprime_2948, heq := rfl },
  { C := 125067215, D := 65691648, P := 8311397287, Q := 7911852480, lo := 534483, hi := 1068963, k := 1944844528375, N0 := 1080527576403277932185849608039798025, pe := [(5, 2), (7, 1), (31, 1), (2241721, 1), (8864222489897, 1), (10023373278649, 1)], hprime := hprime_2949, heq := rfl },
  { C := 125067215, D := 65691648, P := 212579244953, Q := 202360152960, lo := 534495, hi := 1068986, k := 49741874440265, N0 := 706853627397660233428523749085703722935, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (48605037137, 1), (137905324876017078480361, 1)], hprime := hprime_2950, heq := rfl },
  { C := 125067215, D := 65691648, P := 13339535723, Q := 12698278656, lo := 534540, hi := 1069077, k := 3121083108731, N0 := 2783358832109442528182550414044115589, pe := [(7, 1), (17, 1), (23, 1), (211, 1), (99721, 1), (48330948885669211618969087, 1)], hprime := hprime_2951, heq := rfl },
  { C := 125067215, D := 65691648, P := 92528345269, Q := 88080330240, lo := 534558, hi := 1069113, k := 21648347415205, N0 := 133917508763335248151641028263073103195, pe := [(5, 1), (7, 1), (50177109179, 1), (76254184402010761448465963, 1)], hprime := hprime_2952, heq := rfl },
  { C := 125067215, D := 65691648, P := 22968401023, Q := 21864265920, lo := 534712, hi := 1069421, k := 5372240311375, N0 := 8251811427807792550014155599021231025, pe := [(5, 2), (7, 2), (71935402382593951, 1), (93641967251423159, 1)], hprime := hprime_2953, heq := rfl },
  { C := 125067215, D := 65691648, P := 139348174073, Q := 132649440000, lo := 534712, hi := 1069422, k := 32593108923305, N0 := 303731849795456119821783499175927876695, pe := [(5, 1), (7, 1), (29, 1), (37, 1), (2459, 1), (9526708250053, 1), (345240053028211787, 1)], hprime := hprime_2954, heq := rfl },
  { C := 125067215, D := 65691648, P := 212555377459, Q := 202337432640, lo := 534752, hi := 1069501, k := 49712350274755, N0 := 706694910630511377055570672087343651645, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (71, 1), (38280289389074323559099687482133, 1)], hprime := hprime_2955, heq := rfl },
  { C := 125067215, D := 65691648, P := 92524900367, Q := 88077050880, lo := 534756, hi := 1069509, k := 21639520932575, N0 := 133907537150886991596145643070260161825, pe := [(5, 2), (7, 2), (13, 1), (163, 1), (475379, 1), (17482200017, 1), (6207288053416981, 1)], hprime := hprime_2956, heq := rfl },
  { C := 125067215, D := 65691648, P := 212545148533, Q := 202327695360, lo := 534863, hi := 1069722, k := 49699697060965, N0 := 706626894614319779879156718518534542235, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (3249477970580059, 1), (1617574210917875659, 1)], hprime := hprime_2957, heq := rfl },
  { C := 125067215, D := 65691648, P := 212538329249, Q := 202321203840, lo := 534936, hi := 1069869, k := 49691261585105, N0 := 706581552422006590756021775949491157295, pe := [(5, 1), (7, 1), (23, 1), (310385363, 1), (2827907380765648274016376913, 1)], hprime := hprime_2958, heq := rfl },
  { C := 125067215, D := 65691648, P := 212494003903, Q := 202279008960, lo := 535415, hi := 1070828, k := 49636430992015, N0 := 706286863632354436847894665548881571185, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (227, 1), (1257307, 1), (65406393044453509872555299, 1)], hprime := hprime_2959, heq := rfl },
  { C := 125067215, D := 65691648, P := 10961769307, Q := 10434816000, lo := 535420, hi := 1070837, k := 2560534565995, N0 := 1879529234905288520662952693553114005, pe := [(5, 1), (7, 1), (239, 1), (541, 1), (415322897184110035247859102557, 1)], hprime := hprime_2960, heq := rfl },
  { C := 125067215, D := 65691648, P := 8085999113, Q := 7697289600, lo := 535542, hi := 1071082, k := 1888359141305, N0 := 1022716229443526870957974502632730695, pe := [(5, 1), (7, 1), (13, 1), (197, 1), (11409786684258680994678133570957, 1)], hprime := hprime_2961, heq := rfl },
  { C := 125067215, D := 65691648, P := 212476955693, Q := 202262780160, lo := 535600, hi := 1071197, k := 49615342302365, N0 := 706173538156511412448884245993957460835, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (3821, 1), (4166257, 1), (35462445721, 1), (53582846764039, 1)], hprime := hprime_2962, heq := rfl },
  { C := 125067215, D := 65691648, P := 15460531043, Q := 14717313600, lo := 535765, hi := 1071527, k := 3609064570355, N0 := 3738837440050563225116833259981701645, pe := [(5, 1), (23, 1), (20958088727077, 1), (1551268836431608966099, 1)], hprime := hprime_2963, heq := rfl },
  { C := 125067215, D := 65691648, P := 139300241629, Q := 132603811200, lo := 535924, hi := 1071844, k := 32508251621965, N0 := 303522931444473712465896916242625050035, pe := [(5, 1), (7, 1), (31, 1), (113, 1), (2475616259079757860331119581115167, 1)], hprime := hprime_2964, heq := rfl },
  { C := 125067215, D := 65691648, P := 139296817883, Q := 132600552000, lo := 536010, hi := 1072018, k := 32502190386155, N0 := 303508011455464509500365141419355853845, pe := [(5, 1), (7, 1), (118297, 1), (1174487, 1), (62413734580303396613420953, 1)], hprime := hprime_2965, heq := rfl },
  { C := 125067215, D := 65691648, P := 212422401421, Q := 202210848000, lo := 536192, hi := 1072380, k := 49547858495485, N0 := 705810957734782356586389393039666624515, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (547, 1), (103258301, 1), (263104455857115707898851, 1)], hprime := hprime_2966, heq := rfl },
  { C := 125067215, D := 65691648, P := 1520944487, Q := 1447829760, lo := 536200, hi := 1072398, k := 354756995255, N0 := 36183826650477134504540803933001545, pe := [(5, 1), (13, 1), (23, 1), (86669950427, 1), (279257440548936742733, 1)], hprime := hprime_2967, heq := rfl },
  { C := 125067215, D := 65691648, P := 175680099229, Q := 167234538240, lo := 5362233, hi := 10724463, k := 4097514561805, N0 := 482760996726231145788964335050246692595, pe := [(5, 1), (7, 1), (23, 1), (1277, 1), (63901289, 1), (7349127447693033562679243, 1)], hprime := hprime_2968, heq := rfl },
  { C := 125067215, D := 65691648, P := 139276275407, Q := 132580996800, lo := 536532, hi := 1073060, k := 32465822971295, N0 := 303418499222380004874862839561247492705, pe := [(5, 1), (7, 1), (19, 1), (163, 1), (193, 1), (317, 1), (45752648044656211466603982559, 1)], hprime := hprime_2969, heq := rfl },
  { C := 125067215, D := 65691648, P := 92493896249, Q := 88047536640, lo := 536546, hi := 1073090, k := 21560082588905, N0 := 133817809345607843262950397532284361495, pe := [(5, 1), (7, 1), (29, 1), (1523, 1), (86566123605929341727631423287771, 1)], hprime := hprime_2970, heq := rfl },
  { C := 125067215, D := 65691648, P := 212381485717, Q := 202171898880, lo := 536637, hi := 1073270, k := 49497245640325, N0 := 705539083519454186903856742945414814075, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (727, 1), (4324561, 1), (2064058181, 1), (1588941460760257, 1)], hprime := hprime_2971, heq := rfl },
  { C := 125067215, D := 65691648, P := 139266004169, Q := 132571219200, lo := 536793, hi := 1073583, k := 32447639263865, N0 := 303373748056461782455625626041733408135, pe := [(5, 1), (7, 1), (31, 1), (1957469, 1), (18383591, 1), (7770035745681244711289, 1)], hprime := hprime_2972, heq := rfl },
  { C := 125067215, D := 65691648, P := 13336637609, Q := 12695519760, lo := 536798, hi := 1073592, k := 3107280040025, N0 := 2782149530507236945780411505100017575, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (40659839685893123065844523275119, 1)], hprime := hprime_2973, heq := rfl },
  { C := 125067215, D := 65691648, P := 212364437507, Q := 202155670080, lo := 536822, hi := 1073642, k := 49476156950675, N0 := 705425818053491059322500197125859407725, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (778847, 1), (17309716780388758104077543479, 1)], hprime := hprime_2974, heq := rfl },
  { C := 125067215, D := 65691648, P := 212354208581, Q := 202145932800, lo := 536934, hi := 1073864, k := 49463503736885, N0 := 705357863138268084360424733178516615115, pe := [(5, 1), (7, 1), (23, 1), (619, 1), (663857, 1), (12205934189831, 1), (174693770954491, 1)], hprime := hprime_2975, heq := rfl },
  { C := 125067215, D := 65691648, P := 139259156677, Q := 132564700800, lo := 536967, hi := 1073931, k := 32435516792245, N0 := 303343915779414089692250423476701831755, pe := [(5, 1), (7, 1), (552319717, 1), (3258370594937, 1), (4815886237359917, 1)], hprime := hprime_2976, heq := rfl },
  { C := 125067215, D := 65691648, P := 9597019199, Q := 9135672000, lo := 537033, hi := 1074062, k := 2235014451215, N0 := 1440656669311777229543372414411468785, pe := [(5, 1), (7, 1), (13, 1), (157, 1), (1057487, 1), (164480517787, 1), (115947114033319, 1)], hprime := hprime_2977, heq := rfl },
  { C := 125067215, D := 65691648, P := 92483561543, Q := 88037698560, lo := 537146, hi := 1074289, k := 21533603141015, N0 := 133787906759883524751723937498562030185, pe := [(5, 1), (7, 1), (12157, 1), (86793829, 1), (6711682027, 1), (539761838602361, 1)], hprime := hprime_2978, heq := rfl },
  { C := 125067215, D := 65691648, P := 139248885439, Q := 132554923200, lo := 537229, hi := 1074454, k := 32417333084815, N0 := 303299170114189233821362029301121187185, pe := [(5, 1), (7, 1), (29, 1), (69029, 1), (2605224439, 1), (40757158483, 1), (40768483423, 1)], hprime := hprime_2979, heq := rfl },
  { C := 125067215, D := 65691648, P := 212323521803, Q := 202116720960, lo := 537268, hi := 1074534, k := 49425544095515, N0 := 705154018032196216614521427286245267685, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (37, 1), (59, 1), (457403, 1), (455401536143, 1), (113316185714443, 1)], hprime := hprime_2980, heq := rfl },
  { C := 125067215, D := 65691648, P := 212320112161, Q := 202113475200, lo := 537306, hi := 1074608, k := 49421326357585, N0 := 705131370394447218081673197552822250415, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8731, 1), (29295881, 1), (4970320372036924171457, 1)], hprime := hprime_2981, heq := rfl },
  { C := 125067215, D := 65691648, P := 29521835201, Q := 28102663680, lo := 537412, hi := 1074821, k := 6870379854065, N0 := 13632467449275786962248663017031141135, pe := [(5, 1), (7, 1), (13, 1), (365055740563, 1), (82073676954861101335619, 1)], hprime := hprime_2982, heq := rfl },
  { C := 125067215, D := 65691648, P := 212299654309, Q := 202094000640, lo := 537529, hi := 1075055, k := 49396019930005, N0 := 704995492205574304661376130354967436395, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (27809, 1), (732380263183075043752210373197, 1)], hprime := hprime_2983, heq := rfl },
  { C := 125067215, D := 65691648, P := 84849658711, Q := 80770636800, lo := 5375522, hi := 10751042, k := 1974117632935, N0 := 112612665593504305112474865567619839065, pe := [(5, 1), (7, 1), (648444084593341, 1), (4961884621494812747599, 1)], hprime := hprime_2984, heq := rfl },
  { C := 125067215, D := 65691648, P := 20792658041, Q := 19793114880, lo := 537579, hi := 1075155, k := 4837405818665, N0 := 6762507944719770280053021380853432535, pe := [(5, 1), (7, 1), (9489728569, 1), (20360383471604344773189029, 1)], hprime := hprime_2985, heq := rfl },
  { C := 125067215, D := 65691648, P := 69655634597, Q := 66307153920, lo := 537681, hi := 1075359, k := 16202284482965, N0 := 75892746919230188327026477217242070635, pe := [(5, 1), (7, 1), (83, 1), (26124869851714350542866257217639267, 1)], hprime := hprime_2986, heq := rfl },
  { C := 125067215, D := 65691648, P := 52782635063, Q := 50245272000, lo := 537744, hi := 1075486, k := 12276085752455, N0 := 43578261549181069336252358234721287545, pe := [(5, 1), (7, 2), (19, 1), (233, 1), (28317127, 1), (132899099, 1), (10676356560036971, 1)], hprime := hprime_2987, heq := rfl },
  { C := 125067215, D := 65691648, P := 139228342963, Q := 132535368000, lo := 537753, hi := 1075502, k := 32380965669955, N0 := 303209688684987581866613115769040090045, pe := [(5, 1), (7, 1), (61, 1), (1231, 1), (41149, 1), (2803676211309492094373442793, 1)], hprime := hprime_2988, heq := rfl },
  { C := 125067215, D := 65691648, P := 212272377173, Q := 202068034560, lo := 537827, hi := 1075652, k := 49362278026565, N0 := 704814341654066627505759537298316456635, pe := [(5, 1), (7, 1), (23, 1), (2719, 1), (7349, 1), (317729, 1), (3264822271, 1), (42240105772483, 1)], hprime := hprime_2989, heq := rfl },
  { C := 125067215, D := 65691648, P := 175669870303, Q := 167224800960, lo := 5378530, hi := 10757056, k := 4084861348015, N0 := 482704780834604713756671189627120015185, pe := [(5, 1), (7, 1), (23, 1), (797, 1), (70841, 1), (733288271, 1), (14483315017496463751, 1)], hprime := hprime_2990, heq := rfl },
  { C := 125067215, D := 65691648, P := 44862057853, Q := 42705452160, lo := 538096, hi := 1076190, k := 10427107529965, N0 := 31480828064039264239463176113367657235, pe := [(5, 1), (7, 1), (87559, 1), (219217, 1), (46860085865706280908615607, 1)], hprime := hprime_2991, heq := rfl },
  { C := 125067215, D := 65691648, P := 7753037557, Q := 7380334080, lo := 538108, hi := 1076214, k := 1801967133925, N0 := 940224450395157200021775990034504475, pe := [(5, 2), (7, 1), (143636749, 1), (37404850656395627557154153, 1)], hprime := hprime_2992, heq := rfl },
  { C := 125067215, D := 65691648, P := 212238280753, Q := 202035576960, lo := 538201, hi := 1076399, k := 49320100647265, N0 := 704587936197343792961777272560431115935, pe := [(5, 1), (7, 1), (23, 1), (875264517015333904300344437963268467, 1)], hprime := hprime_2993, heq := rfl },
  { C := 125067215, D := 65691648, P := 212231461469, Q := 202029085440, lo := 538276, hi := 1076548, k := 49311665171405, N0 := 704542659470354127639719283157244498995, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (773, 1), (4583898228333692709838946944589, 1)], hprime := hprime_2994, heq := rfl },
  { C := 125067215, D := 65691648, P := 18461453719, Q := 17573976000, lo := 538310, hi := 1076617, k := 4289218173415, N0 := 5331133483128998060574391164057986585, pe := [(5, 1), (7, 1), (107, 1), (3238823989, 1), (76157558921, 1), (5771216574157, 1)], hprime := hprime_2995, heq := rfl },
  { C := 125067215, D := 65691648, P := 92462892131, Q := 88018022400, lo := 538350, hi := 1076697, k := 21480644245235, N0 := 133728111612487984129028950149521770765, pe := [(5, 1), (7, 1), (233, 1), (509, 1), (1583, 1), (484660881923, 1), (41991566961233423, 1)], hprime := hprime_2996, heq := rfl },
  { C := 125067215, D := 65691648, P := 69648702481, Q := 66300554880, lo := 538398, hi := 1076793, k := 16179101024065, N0 := 75877641818434197568800575267386835135, pe := [(5, 1), (7, 2), (17, 1), (124245969713, 1), (146627864444926197446563, 1)], hprime := hprime_2997, heq := rfl },
  { C := 125067215, D := 65691648, P := 32448362311, Q := 30888506880, lo := 538452, hi := 1076900, k := 7536865342615, N0 := 16469231333344803754691514170065652585, pe := [(5, 1), (7, 1), (23, 1), (156719, 1), (130543663906625009811575278363, 1)], hprime := hprime_2998, heq := rfl },
  { C := 125067215, D := 65691648, P := 212211003617, Q := 202009610880, lo := 538500, hi := 1076997, k := 49286358743825, N0 := 704406838018094934847022242036465550575, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (37268653, 1), (331791727, 1), (345195060366144133, 1)], hprime := hprime_2999, heq := rfl },
  { C := 125067215, D := 65691648, P := 212200774691, Q := 201999873600, lo := 538613, hi := 1077222, k := 49273705530035, N0 := 704338932201864602735754492963515333965, pe := [(5, 1), (7, 1), (23, 1), (30211, 1), (163433, 1), (10988785103, 1), (16126171724342917, 1)], hprime := hprime_3000, heq := rfl },
  { C := 125067215, D := 65691648, P := 139187258011, Q := 132496257600, lo := 538804, hi := 1077605, k := 32308230840235, N0 := 303030765431576517105226787981198663765, pe := [(5, 1), (7, 1), (3109, 1), (167684698293719, 1), (16607510000161163549, 1)], hprime := hprime_3001, heq := rfl },
  { C := 125067215, D := 65691648, P := 212180316839, Q := 201980399040, lo := 538837, hi := 1077672, k := 49248399102455, N0 := 704203130389202467083380537792493415945, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (15320867, 1), (37148806109821710401590631, 1)], hprime := hprime_3002, heq := rfl },
  { C := 125067215, D := 65691648, P := 10956686701, Q := 10429977600, lo := 538868, hi := 1077733, k := 2542972561885, N0 := 1877786666784888892979652579905902115, pe := [(5, 1), (7, 1), (47, 1), (1141511651540965892388846553134287, 1)], hprime := hprime_3003, heq := rfl },
  { C := 125067215, D := 65691648, P := 212159858987, Q := 201960924480, lo := 539062, hi := 1078122, k := 49223092674875, N0 := 704067341669605036191221973254642851525, pe := [(5, 2), (7, 1), (23, 1), (1294334806343, 1), (135145529804575959598507, 1)], hprime := hprime_3004, heq := rfl },
  { C := 125067215, D := 65691648, P := 139173563027, Q := 132483220800, lo := 539156, hi := 1078309, k := 32283985896995, N0 := 302971136081918677487908826652309527005, pe := [(5, 1), (7, 1), (20409749029, 1), (424126634848347848887363667, 1)], hprime := hprime_3005, heq := rfl },
  { C := 125067215, D := 65691648, P := 212135991493, Q := 201938204160, lo := 539325, hi := 1078647, k := 49193568509365, N0 := 703908938044920368666753655566297653835, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (167, 1), (811, 1), (66559728196340271273304291723, 1)], hprime := hprime_3006, heq := rfl },
  { C := 125067215, D := 65691648, P := 10645792639, Q := 10134028800, lo := 539335, hi := 1078667, k := 2468675694415, N0 := 1772734793407297158187765432254353585, pe := [(5, 1), (7, 1), (50649565525922775948221869492981531, 1)], hprime := hprime_3007, heq := rfl },
  { C := 125067215, D := 65691648, P := 212129172209, Q := 201931712640, lo := 539400, hi := 1078798, k := 49185133033505, N0 := 703863683139705211278387983885063292895, pe := [(5, 1), (7, 1), (23, 1), (1283, 1), (1871, 1), (2617, 1), (573527, 1), (4127393, 1), (58797494413729, 1)], hprime := hprime_3008, heq := rfl },
  { C := 125067215, D := 65691648, P := 139163291789, Q := 132473443200, lo := 539420, hi := 1078837, k := 32265802189565, N0 := 302926417920160654358764529196396082435, pe := [(5, 1), (7, 1), (2251, 1), (3373, 1), (271829, 1), (32331634759, 1), (129704133690997, 1)], hprime := hprime_3009, heq := rfl },
  { C := 125067215, D := 65691648, P := 212125762567, Q := 201928466880, lo := 539438, hi := 1078873, k := 49180915295575, N0 := 703841056232641995282547455987494918825, pe := [(5, 2), (7, 1), (23, 1), (842353, 1), (207593898476516752000822026241, 1)], hprime := hprime_3010, heq := rfl },
  { C := 125067215, D := 65691648, P := 139146173059, Q := 132457147200, lo := 539861, hi := 1079718, k := 32235496010515, N0 := 302851894984821771207989125895118261485, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (167, 1), (379, 1), (2039, 1), (153429159956648507129085929, 1)], hprime := hprime_3011, heq := rfl },
  { C := 125067215, D := 65691648, P := 139142749313, Q := 132453888000, lo := 539949, hi := 1079895, k := 32229434774705, N0 := 302836991497892667887503809103649385295, pe := [(5, 1), (7, 1), (173, 1), (80442617, 1), (621739679186746539468468257, 1)], hprime := hprime_3012, heq := rfl },
  { C := 125067215, D := 65691648, P := 539355041, Q := 513427200, lo := 540001, hi := 1079999, k := 124917970385, N0 := 4550270832863522019676988499757615, pe := [(5, 1), (13, 1), (17, 1), (547, 1), (1777, 1), (429773, 1), (5676767, 1), (1736440943047, 1)], hprime := hprime_3013, heq := rfl },
  { C := 125067215, D := 65691648, P := 34792859653, Q := 33120299520, lo := 540100, hi := 1080198, k := 8056758241525, N0 := 18935117860207835534101768212186756875, pe := [(5, 4), (7, 1), (1867, 1), (31121, 1), (4687315807861, 1), (15891609280699, 1)], hprime := hprime_3014, heq := rfl },
  { C := 125067215, D := 65691648, P := 52768657999, Q := 50231966400, lo := 540292, hi := 1080580, k := 12214970851615, N0 := 43555184808783100418364784451802652385, pe := [(5, 1), (7, 1), (47, 1), (4063373, 1), (946699673, 1), (6882956755082644097, 1)], hprime := hprime_3015, heq := rfl },
  { C := 125067215, D := 65691648, P := 69627906133, Q := 66280757760, lo := 540561, hi := 1081119, k := 16109550647365, N0 := 75832335536148465967371458553247483835, pe := [(5, 1), (7, 1), (1979, 1), (2195432656993, 1), (498678303451603842923, 1)], hprime := hprime_3016, heq := rfl },
  { C := 125067215, D := 65691648, P := 212023473307, Q := 201831094080, lo := 540569, hi := 1081134, k := 49054383157675, N0 := 703162418139497951893447081405573680725, pe := [(5, 2), (7, 1), (23, 1), (641, 1), (56081, 1), (120710734717, 1), (40259659212126577, 1)], hprime := hprime_3017, heq := rfl },
  { C := 125067215, D := 65691648, P := 212016654023, Q := 201824602560, lo := 540644, hi := 1081285, k := 49045947681815, N0 := 703117187238234753232142959218486801385, pe := [(5, 1), (7, 1), (23, 1), (547, 1), (1502995355861, 1), (1062397080949509934571, 1)], hprime := hprime_3018, heq := rfl },
  { C := 125067215, D := 65691648, P := 887772631, Q := 845095680, lo := 540664, hi := 1081326, k := 205361368615, N0 := 12327961391875260693986240471642585, pe := [(5, 1), (13, 1), (19, 1), (23893319, 1), (31034049097, 1), (13461993723677, 1)], hprime := hprime_3019, heq := rfl },
  { C := 125067215, D := 65691648, P := 15454152673, Q := 14711241600, lo := 540698, hi := 1081393, k := 3574663397905, N0 := 3735753036162887434742180071798554095, pe := [(5, 1), (23, 1), (103, 1), (3301, 1), (12547, 1), (7614785437806412636429133, 1)], hprime := hprime_3020, heq := rfl },
  { C := 125067215, D := 65691648, P := 92421553307, Q := 87978670080, lo := 540776, hi := 1081549, k := 21374726453675, N0 := 133608561413909288482670706325058864725, pe := [(5, 2), (7, 1), (19, 1), (281, 1), (373, 1), (383378264043063843907529711741, 1)], hprime := hprime_3021, heq := rfl },
  { C := 125067215, D := 65691648, P := 9475097171, Q := 9019610880, lo := 540856, hi := 1081710, k := 2191020511715, N0 := 1404284512612942112281786360979795485, pe := [(5, 1), (7, 1), (5407, 1), (90561299, 1), (348409519, 1), (235178727906613, 1)], hprime := hprime_3022, heq := rfl },
  { C := 125067215, D := 65691648, P := 211996196171, Q := 201805128000, lo := 540871, hi := 1081739, k := 49020641254235, N0 := 702981503263154960421707519746007065765, pe := [(5, 1), (7, 1), (23, 1), (428180728931, 1), (2039486808136365516430283, 1)], hprime := hprime_3023, heq := rfl },
  { C := 125067215, D := 65691648, P := 211992786529, Q := 201801882240, lo := 540909, hi := 1081815, k := 49016423516305, N0 := 702958890540245174582766998367707658095, pe := [(5, 1), (7, 1), (23, 1), (31543, 1), (139121, 1), (246049, 1), (808754586562913039557, 1)], hprime := hprime_3024, heq := rfl },
  { C := 125067215, D := 65691648, P := 211982557603, Q := 201792144960, lo := 541022, hi := 1082042, k := 49003770302515, N0 := 702891054553693267859314666005004660685, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (215004617, 1), (140038145850879083992487669, 1)], hprime := hprime_3025, heq := rfl },
  { C := 125067215, D := 65691648, P := 211975738319, Q := 201785653440, lo := 541098, hi := 1082193, k := 48995334826655, N0 := 702845832381139872371487470906698683745, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (167, 1), (2137, 1), (143911095406010230920545269363, 1)], hprime := hprime_3026, heq := rfl },
  { C := 125067215, D := 65691648, P := 211972328677, Q := 201782407680, lo := 541136, hi := 1082269, k := 48991117088725, N0 := 702823221840407537325916181300594501675, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (22037, 1), (1640729, 1), (254177609452385737399381, 1)], hprime := hprime_3027, heq := rfl },
  { C := 125067215, D := 65691648, P := 92414663503, Q := 87972111360, lo := 541183, hi := 1082362, k := 21357073488415, N0 := 133588641578470000304448445615709922785, pe := [(5, 1), (7, 1), (17, 1), (89, 1), (2522682307213105472655055152784627, 1)], hprime := hprime_3028, heq := rfl },
  { C := 125067215, D := 65691648, P := 10953298297, Q := 10426752000, lo := 541193, hi := 1082383, k := 2531264559145, N0 := 1876625403687042736463926521755600855, pe := [(5, 1), (7, 1), (59, 1), (86065563625493, 1), (10559129539359137419, 1)], hprime := hprime_3029, heq := rfl },
  { C := 125067215, D := 65691648, P := 211924593689, Q := 201736967040, lo := 541667, hi := 1083331, k := 48932068757705, N0 := 702506712458260235571879682828552400695, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (349, 1), (87421, 1), (14252730073, 1), (8613098614083059, 1)], hprime := hprime_3030, heq := rfl },
  { C := 125067215, D := 65691648, P := 211914364763, Q := 201727229760, lo := 541781, hi := 1083559, k := 48919415543915, N0 := 702438898293482836782119668187801659285, pe := [(5, 1), (7, 1), (23, 1), (1871, 1), (13921, 1), (71832823, 1), (1454513143, 1), (320647506863, 1)], hprime := hprime_3031, heq := rfl },
  { C := 125067215, D := 65691648, P := 139070850647, Q := 132385444800, lo := 541810, hi := 1083616, k := 32102148822695, N0 := 302524102983059343001883974379377961305, pe := [(5, 1), (7, 1), (47, 1), (183905229776935770821813966188071709, 1)], hprime := hprime_3032, heq := rfl },
  { C := 125067215, D := 65691648, P := 211910955121, Q := 201723984000, lo := 541819, hi := 1083635, k := 48915197805985, N0 := 702416294299282854116656073898283154015, pe := [(5, 1), (7, 1), (23, 1), (853, 1), (170327, 1), (6005735049537259241700024433, 1)], hprime := hprime_3033, heq := rfl },
  { C := 125067215, D := 65691648, P := 211904135837, Q := 201717492480, lo := 541895, hi := 1083787, k := 48906762330125, N0 := 702371087401971614182413501205343756275, pe := [(5, 2), (7, 1), (23, 1), (1087717, 1), (23987361451, 1), (6688093649370405773, 1)], hprime := hprime_3034, heq := rfl },
  { C := 125067215, D := 65691648, P := 25139958643, Q := 23931432000, lo := 541965, hi := 1083928, k := 5801464682755, N0 := 9885915119585183810445696923511957245, pe := [(5, 1), (7, 1), (31, 1), (3445442857, 1), (2644490965223436102280921, 1)], hprime := hprime_3035, heq := rfl },
  { C := 125067215, D := 65691648, P := 211893906911, Q := 201707755200, lo := 542009, hi := 1084015, k := 48894109116335, N0 := 702303279783726567772761181881178691665, pe := [(5, 1), (7, 1), (23, 1), (872426434513946046922684697989041853, 1)], hprime := hprime_3036, heq := rfl },
  { C := 125067215, D := 65691648, P := 69614041901, Q := 66267559680, lo := 542013, hi := 1084024, k := 16063183729565, N0 := 75802138864709845460792538356676545635, pe := [(5, 1), (7, 1), (89, 1), (709, 1), (135497, 1), (10051163, 1), (11291509, 1), (2231922925339, 1)], hprime := hprime_3037, heq := rfl },
  { C := 125067215, D := 65691648, P := 139060579409, Q := 132375667200, lo := 542077, hi := 1084150, k := 32083965115265, N0 := 302479417825461519162832592987065156735, pe := [(5, 1), (7, 1), (191, 1), (1423, 1), (2899077407, 1), (10968057166776149553371, 1)], hprime := hprime_3038, heq := rfl },
  { C := 125067215, D := 65691648, P := 52758175201, Q := 50221987200, lo := 542219, hi := 1084435, k := 12169134675985, N0 := 43537881264306370351928443321826732015, pe := [(5, 1), (7, 2), (8527, 1), (31706065571, 1), (657298422270274898591, 1)], hprime := hprime_3039, heq := rfl },
  { C := 125067215, D := 65691648, P := 211870039417, Q := 201685034880, lo := 542276, hi := 1084548, k := 48864584950825, N0 := 702145074737189922444892955462599023575, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (2269, 1), (35323, 1), (608616787, 1), (45268684442349013, 1)], hprime := hprime_3040, heq := rfl },
  { C := 125067215, D := 65691648, P := 139043460679, Q := 132359371200, lo := 542522, hi := 1085042, k := 32053658936215, N0 := 302404949897056301495545383125121735785, pe := [(5, 1), (7, 1), (13829, 1), (624784252341469379038966526089319, 1)], hprime := hprime_3041, heq := rfl },
  { C := 125067215, D := 65691648, P := 92390549189, Q := 87949155840, lo := 542611, hi := 1085219, k := 21295288110005, N0 := 133518933849161104147054787971127096395, pe := [(5, 1), (7, 1), (13, 1), (293448206261892536586933599936543069, 1)], hprime := hprime_3042, heq := rfl },
  { C := 125067215, D := 65691648, P := 65260673053, Q := 62123362560, lo := 5426946, hi := 10853890, k := 1503971540365, N0 := 66617776803858003400995391640332894835, pe := [(5, 1), (7, 1), (1903365051538800097171296904009511281, 1)], hprime := hprime_3043, heq := rfl },
  { C := 125067215, D := 65691648, P := 10951039361, Q := 10424601600, lo := 542755, hi := 1085507, k := 2523459223985, N0 := 1875851427836220970760023527854440015, pe := [(5, 1), (7, 1), (53595755081034884878857815081555429, 1)], hprime := hprime_3044, heq := rfl },
  { C := 125067215, D := 65691648, P := 211822304429, Q := 201639594240, lo := 542809, hi := 1085616, k := 48805536619805, N0 := 701828718107464176226702681044222714595, pe := [(5, 1), (7, 1), (23, 1), (871836916903682206492798361545618279, 1)], hprime := hprime_3045, heq := rfl },
  { C := 125067215, D := 65691648, P := 211818894787, Q := 201636348480, lo := 542847, hi := 1085692, k := 48801318881875, N0 := 701806123933062722131400629729582724525, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (53, 1), (59, 1), (441307, 1), (3414922462425732142367797, 1)], hprime := hprime_3046, heq := rfl },
  { C := 125067215, D := 65691648, P := 69603643727, Q := 66257661120, lo := 543108, hi := 1086213, k := 16028408541215, N0 := 75779495307425610375404605955997372385, pe := [(5, 1), (7, 1), (43, 1), (53, 1), (6247, 1), (152078504473197064510914301147, 1)], hprime := hprime_3047, heq := rfl },
  { C := 125067215, D := 65691648, P := 211791617651, Q := 201610382400, lo := 543153, hi := 1086303, k := 48767576978435, N0 := 701625383630915794129199609845634157565, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (691, 1), (398849605690663, 1), (77132665767311261, 1)], hprime := hprime_3048, heq := rfl },
  { C := 125067215, D := 65691648, P := 92380214483, Q := 87939317760, lo := 543226, hi := 1086449, k := 21268808662115, N0 := 133489064676947106968354770332086109085, pe := [(5, 1), (7, 3), (50287, 1), (164292412399, 1), (9421245733576571663, 1)], hprime := hprime_3049, heq := rfl },
  { C := 125067215, D := 65691648, P := 139009223219, Q := 132326779200, lo := 543416, hi := 1086830, k := 31993046578115, N0 := 302256041543712698902715060120902093885, pe := [(5, 1), (7, 1), (281349505245199, 1), (30694516038770601768689, 1)], hprime := hprime_3050, heq := rfl },
  { C := 125067215, D := 65691648, P := 6819338899, Q := 6491520000, lo := 543438, hi := 1086874, k := 1569410823715, N0 := 727398339508755915014628393136376285, pe := [(5, 1), (7, 1), (23, 1), (149, 1), (751, 1), (8075142957041683552527358363, 1)], hprime := hprime_3051, heq := rfl },
  { C := 125067215, D := 65691648, P := 211760930873, Q := 201581170560, lo := 543497, hi := 1086992, k := 48729617337065, N0 := 701422078613762997742181167571681146135, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (2973828582510177422433091673506799, 1)], hprime := hprime_3052, heq := rfl },
  { C := 125067215, D := 65691648, P := 8602115987, Q := 8188595520, lo := 543514, hi := 1087024, k := 1979427367715, N0 := 1157439622320519238334010713960305885, pe := [(5, 1), (7, 1), (1481, 1), (319577, 1), (444863, 1), (157062838061590080481, 1)], hprime := hprime_3053, heq := rfl },
  { C := 125067215, D := 65691648, P := 139002375727, Q := 132320260800, lo := 543596, hi := 1087188, k := 31980924106495, N0 := 302226264273598671622828050995204917505, pe := [(5, 1), (7, 1), (13, 1), (8159093, 1), (81410218985622913546354484027, 1)], hprime := hprime_3054, heq := rfl },
  { C := 125067215, D := 65691648, P := 92373324679, Q := 87932759040, lo := 543637, hi := 1087270, k := 21251155696855, N0 := 133469153751777237812139560927985525545, pe := [(5, 1), (7, 1), (41, 2), (2268533249796502724775041402702227, 1)], hprime := hprime_3055, heq := rfl },
  { C := 125067215, D := 65691648, P := 2018998301, Q := 1921941120, lo := 543657, hi := 1087311, k := 464467729805, N0 := 63761667163992583966117289104826995, pe := [(5, 1), (17, 1), (1433, 1), (9311, 1), (456996589033, 1), (123022702351993, 1)], hprime := hprime_3056, heq := rfl },
  { C := 125067215, D := 65691648, P := 138998951981, Q := 132317001600, lo := 543685, hi := 1087367, k := 31974862870685, N0 := 302211376188610994637719428366749673315, pe := [(5, 1), (7, 1), (13970609628668519, 1), (618055401857861333911, 1)], hprime := hprime_3057, heq := rfl },
  { C := 125067215, D := 65691648, P := 15450325651, Q := 14707598400, lo := 543703, hi := 1087404, k := 3554022694435, N0 := 3733903004767152855922253256190681565, pe := [(5, 1), (23, 1), (53527, 1), (8352079, 1), (65064647, 1), (1116227240647681, 1)], hprime := hprime_3058, heq := rfl },
  { C := 125067215, D := 65691648, P := 6646547023, Q := 6327034560, lo := 543715, hi := 1087427, k := 1528865558815, N0 := 691002979820265870824778986459164385, pe := [(5, 1), (7, 2), (641, 1), (182431, 1), (16495621, 1), (1462138449440960903, 1)], hprime := hprime_3059, heq := rfl },
  { C := 125067215, D := 65691648, P := 211737063379, Q := 201558450240, lo := 543766, hi := 1087528, k := 48700093171555, N0 := 701263972856300363512612986787984242845, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (5347, 1), (2294653497967338638027866295317, 1)], hprime := hprime_3060, heq := rfl },
  { C := 125067215, D := 65691648, P := 10960287157, Q := 10433404800, lo := 543786, hi := 1087570, k := 2520799963045, N0 := 1879020949833253513293785799042340955, pe := [(5, 1), (7, 2), (13, 1), (131, 1), (271, 1), (499, 1), (2450711, 1), (13589045515649097787, 1)], hprime := hprime_3061, heq := rfl },
  { C := 125067215, D := 65691648, P := 211726834453, Q := 201548712960, lo := 543881, hi := 1087758, k := 48687439957765, N0 := 701196218701402861540506845882602205435, pe := [(5, 1), (7, 1), (23, 1), (1553, 1), (64187, 1), (8738263798171775281641533597, 1)], hprime := hprime_3062, heq := rfl },
  { C := 125067215, D := 65691648, P := 29511056219, Q := 28092402240, lo := 543909, hi := 1087815, k := 6785830222955, N0 := 13622514018951773362282757558163735445, pe := [(5, 1), (7, 1), (43, 1), (2778107, 1), (3258155402772253738415024527, 1)], hprime := hprime_3063, heq := rfl },
  { C := 125067215, D := 65691648, P := 211709786243, Q := 201532484160, lo := 544073, hi := 1088142, k := 48666351268115, N0 := 701083302383831860898227383614282895085, pe := [(5, 1), (7, 1), (23, 1), (311, 1), (2441, 1), (249943, 1), (3867114673, 1), (1186909336414273, 1)], hprime := hprime_3064, heq := rfl },
  { C := 125067215, D := 65691648, P := 211706376601, Q := 201529238400, lo := 544111, hi := 1088219, k := 48662133530185, N0 := 701060720211406386166456107046716645815, pe := [(5, 1), (7, 1), (23, 2), (7883, 1), (4803307515072027690460810766087, 1)], hprime := hprime_3065, heq := rfl },
  { C := 125067215, D := 65691648, P := 92362989973, Q := 87922920960, lo := 544254, hi := 1088505, k := 21224676248965, N0 := 133439290148481627522193950354724762235, pe := [(5, 1), (7, 1), (3115529, 1), (4257720931223, 1), (287413185382825063, 1)], hprime := hprime_3066, heq := rfl },
  { C := 125067215, D := 65691648, P := 211689328391, Q := 201513009600, lo := 544303, hi := 1088603, k := 48641044840535, N0 := 700947814804722639491022803639373463465, pe := [(5, 1), (7, 1), (23, 1), (2006159, 1), (434034703673343924645558848507, 1)], hprime := hprime_3067, heq := rfl },
  { C := 125067215, D := 65691648, P := 138971562013, Q := 132290928000, lo := 544404, hi := 1088804, k := 31926372984205, N0 := 302092284710373658472887613764547975795, pe := [(5, 1), (7, 1), (41, 1), (58207, 1), (1676392009770479, 1), (2157431096689369, 1)], hprime := hprime_3068, heq := rfl },
  { C := 125067215, D := 65691648, P := 7204779817, Q := 6858432000, lo := 544412, hi := 1088821, k := 1655151472345, N0 := 811949805122773414436106358252687655, pe := [(5, 1), (7, 1), (5347, 1), (6917, 1), (1713296821, 1), (366100707968414327, 1)], hprime := hprime_3069, heq := rfl },
  { C := 125067215, D := 65691648, P := 10469683043, Q := 9966384960, lo := 544427, hi := 1088851, k := 2405128892915, N0 := 1714568434904679855029411236927606285, pe := [(5, 1), (7, 1), (41, 1), (114113, 1), (9417203416519, 1), (1111849099197713, 1)], hprime := hprime_3070, heq := rfl },
  { C := 125067215, D := 65691648, P := 211658641613, Q := 201483797760, lo := 544649, hi := 1089295, k := 48603085199165, N0 := 700744607985555128805619791114205604035, pe := [(5, 1), (7, 1), (23, 1), (30941, 1), (787799675237, 1), (35711964489045877111, 1)], hprime := hprime_3071, heq := rfl },
  { C := 125067215, D := 65691648, P := 34782186451, Q := 33110138880, lo := 544716, hi := 1089430, k := 7986034844515, N0 := 18923502114527540410788959923337878685, pe := [(5, 1), (7, 1), (13, 1), (22817, 1), (97171, 1), (18758361534069215502362201, 1)], hprime := hprime_3072, heq := rfl },
  { C := 125067215, D := 65691648, P := 28661766229, Q := 27283939200, lo := 544721, hi := 1089440, k := 6580717520965, N0 := 12849719706128819678920083971651631035, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (71, 1), (3527, 1), (206651, 1), (21964522591874229264361, 1)], hprime := hprime_3073, heq := rfl },
  { C := 125067215, D := 65691648, P := 137106833, Q := 130515840, lo := 544738, hi := 1089474, k := 31478628545, N0 := 294039688482798873535551404392255, pe := [(5, 1), (7, 1), (13, 1), (271981219921, 1), (2376050352948181241, 1)], hprime := hprime_3074, heq := rfl },
  { C := 125067215, D := 65691648, P := 138957867029, Q := 132277891200, lo := 544764, hi := 1089524, k := 31902128040965, N0 := 302032747772364376867829817413740631035, pe := [(5, 1), (7, 1), (13, 1), (7687, 1), (86354655504402145156680914806571, 1)], hprime := hprime_3075, heq := rfl },
  { C := 125067215, D := 65691648, P := 211648412687, Q := 201474060480, lo := 544765, hi := 1089526, k := 48590431985375, N0 := 700676878925698310957259815589068661025, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (89, 1), (437263, 1), (235432039263370732191397957, 1)], hprime := hprime_3076, heq := rfl },
  { C := 125067215, D := 65691648, P := 92352655267, Q := 87913082880, lo := 544873, hi := 1089743, k := 21198196801075, N0 := 133409429886537049365500984020932133325, pe := [(5, 2), (7, 1), (762339599351640282088577051548183619, 1)], hprime := hprime_3077, heq := rfl },
  { C := 125067215, D := 65691648, P := 211634774119, Q := 201461077440, lo := 544919, hi := 1089835, k := 48573561033655, N0 := 700586578604303272343974722357341596745, pe := [(5, 1), (7, 1), (23, 1), (1297, 1), (1893707, 1), (7180417883, 1), (49347306443863037, 1)], hprime := hprime_3078, heq := rfl },
  { C := 125067215, D := 65691648, P := 69586313437, Q := 66241163520, lo := 544943, hi := 1089884, k := 15970449893965, N0 := 75741763562037085794131876234387379635, pe := [(5, 1), (7, 1), (7243, 1), (7253, 1), (13163, 1), (3129509863247596931306293, 1)], hprime := hprime_3079, heq := rfl },
  { C := 125067215, D := 65691648, P := 211624545193, Q := 201451340160, lo := 545034, hi := 1090066, k := 48560907819865, N0 := 700518857182067532272407058034887943335, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (93229, 1), (8939407, 1), (31677473, 1), (83027732502829, 1)], hprime := hprime_3080, heq := rfl },
  { C := 125067215, D := 65691648, P := 25136323337, Q := 23927971200, lo := 545054, hi := 1090106, k := 5767750978745, N0 := 9883056162832604980155967009397437255, pe := [(5, 1), (7, 1), (5923, 1), (50069, 1), (98543, 1), (1522097, 1), (6348110228136109, 1)], hprime := hprime_3081, heq := rfl },
  { C := 125067215, D := 65691648, P := 138940748299, Q := 132261595200, lo := 545215, hi := 1090426, k := 31871821861915, N0 := 301958334850892824684030800991131610085, pe := [(5, 1), (7, 1), (89, 1), (109, 1), (245082258163, 1), (3628696113991456156937, 1)], hprime := hprime_3082, heq := rfl },
  { C := 125067215, D := 65691648, P := 211607496983, Q := 201435111360, lo := 545227, hi := 1090452, k := 48539819130215, N0 := 700405995418932801464358390071449272985, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (208907, 1), (88614159830932057631709138913, 1)], hprime := hprime_3083, heq := rfl },
  { C := 125067215, D := 65691648, P := 211604087341, Q := 201431865600, lo := 545266, hi := 1090529, k := 48535601392285, N0 := 700383424157394580699433272364859151715, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (1819729057, 1), (4733821471370353038036859, 1)], hprime := hprime_3084, heq := rfl },
  { C := 125067215, D := 65691648, P := 69582847379, Q := 66237864000, lo := 545312, hi := 1090621, k := 15958858164515, N0 := 75734218340472160962033403931993675485, pe := [(5, 1), (7, 1), (23099, 1), (72707, 1), (300972827, 1), (4280824378878552061, 1)], hprime := hprime_3085, heq := rfl },
  { C := 125067215, D := 65691648, P := 52740703871, Q := 50205355200, lo := 545464, hi := 1090924, k := 12092741049935, N0 := 43509049663172289997352330404653638065, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (907, 1), (96973, 1), (39716963527, 1), (636598467368333, 1)], hprime := hprime_3086, heq := rfl },
  { C := 125067215, D := 65691648, P := 138930477061, Q := 132251817600, lo := 545485, hi := 1090968, k := 31853638154485, N0 := 301913691498564586612430446612712949515, pe := [(5, 1), (7, 1), (109, 1), (10333, 1), (34757, 1), (4321781, 1), (50986687406976247321, 1)], hprime := hprime_3087, heq := rfl },
  { C := 125067215, D := 65691648, P := 92342320561, Q := 87903244800, lo := 545493, hi := 1090983, k := 21171717353185, N0 := 133379572965943503342060661926607638815, pe := [(5, 1), (7, 1), (47, 1), (83, 1), (103, 1), (1019, 1), (13561899276253, 1), (686299061008529, 1)], hprime := hprime_3088, heq := rfl },
  { C := 125067215, D := 65691648, P := 92338875659, Q := 87899965440, lo := 545700, hi := 1091398, k := 21162890870555, N0 := 133369621401601439586081142170603503845, pe := [(5, 1), (7, 1), (6869773613, 1), (554685034200169478760464659, 1)], hprime := hprime_3089, heq := rfl },
  { C := 125067215, D := 65691648, P := 211563171637, Q := 201392916480, lo := 545730, hi := 1091456, k := 48484988537125, N0 := 700112597387242791834131872924315629275, pe := [(5, 2), (7, 1), (23, 1), (1669, 1), (72624523, 1), (1435034617772277961953253, 1)], hprime := hprime_3090, heq := rfl },
  { C := 125067215, D := 65691648, P := 10946521489, Q := 10420300800, lo := 545908, hi := 1091813, k := 2507848553665, N0 := 1874303955049159052088012047729814335, pe := [(5, 1), (7, 1), (13, 1), (71, 1), (157, 1), (15481021, 1), (23871022606117903859351, 1)], hprime := hprime_3091, heq := rfl },
  { C := 125067215, D := 65691648, P := 211546123427, Q := 201376687680, lo := 545923, hi := 1091843, k := 48463899847475, N0 := 699999768356769822926621681543805342925, pe := [(5, 2), (7, 1), (23, 1), (91065001, 1), (1909767572803823744465457197, 1)], hprime := hprime_3092, heq := rfl },
  { C := 125067215, D := 65691648, P := 211512027007, Q := 201344230080, lo := 546310, hi := 1092618, k := 48421722468175, N0 := 699774137573042020028716695935225090225, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (41, 1), (67, 1), (21792263, 1), (170837060687721913427837, 1)], hprime := hprime_3093, heq := rfl },
  { C := 125067215, D := 65691648, P := 7363749527, Q := 7009759680, lo := 546364, hi := 1092725, k := 1685626847975, N0 := 848175588364311133049168447129222425, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (17137, 1), (37309, 1), (17346740337945755287751, 1)], hprime := hprime_3094, heq := rfl },
  { C := 125067215, D := 65691648, P := 7227155813, Q := 6879720960, lo := 5465407, hi := 10930810, k := 165382113365, N0 := 816999655650282893701658270214993835, pe := [(5, 1), (7, 1), (1031, 1), (288620357, 1), (4854317911, 1), (16159949128613, 1)], hprime := hprime_3095, heq := rfl },
  { C := 125067215, D := 65691648, P := 138885968363, Q := 132209448000, lo := 546663, hi := 1093323, k := 31774842088955, N0 := 301720275109949563037380725090837271045, pe := [(5, 1), (7, 1), (19, 2), (10487, 1), (4031475541, 1), (5858051569, 1), (96418586629, 1)], hprime := hprime_3096, heq := rfl },
  { C := 125067215, D := 65691648, P := 20785260493, Q := 19786072320, lo := 546886, hi := 1093769, k := 4753386929725, N0 := 6757696698158993554786409204381876675, pe := [(5, 2), (7, 2), (109, 1), (11027, 1), (39601346231, 1), (115896090071868251, 1)], hprime := hprime_3097, heq := rfl },
  { C := 125067215, D := 65691648, P := 12745422353, Q := 12132704976, lo := 5469250, hi := 10938497, k := 291454024001, N0 := 2540946380647274501223725310802953919, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (571, 1), (52447271693504360206953443587, 1)], hprime := hprime_3098, heq := rfl },
  { C := 125067215, D := 65691648, P := 92318206247, Q := 87880289280, lo := 546947, hi := 1093891, k := 21109931974775, N0 := 133309919812034798694460193526671007625, pe := [(5, 3), (7, 1), (152354194070896912793668792601909723, 1)], hprime := hprime_3099, heq := rfl },
  { C := 125067215, D := 65691648, P := 211433605241, Q := 201269577600, lo := 547204, hi := 1094405, k := 48324714495785, N0 := 699255324793191836044139138626838528215, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (66818473463276811853238331450247351, 1)], hprime := hprime_3100, heq := rfl },
  { C := 125067215, D := 65691648, P := 138865425887, Q := 132189892800, lo := 547208, hi := 1094414, k := 31738474674095, N0 := 301631026910146652732621751741534029905, pe := [(5, 1), (7, 1), (1010083, 1), (66723739, 1), (214882471, 1), (595072036041629, 1)], hprime := hprime_3101, heq := rfl },
  { C := 125067215, D := 65691648, P := 84835879103, Q := 80757519360, lo := 5472522, hi := 10945041, k := 1938811702415, N0 := 112576091536367800321614647522445308785, pe := [(5, 1), (7, 1), (101, 1), (991, 1), (412779373, 1), (3829914719, 1), (20327127128603, 1)], hprime := hprime_3102, heq := rfl },
  { C := 125067215, D := 65691648, P := 92311316443, Q := 87873730560, lo := 547364, hi := 1094725, k := 21092279009515, N0 := 133290022252269058071255561080442961685, pe := [(5, 1), (7, 1), (32233, 1), (5602080153181, 1), (21090144222234922267, 1)], hprime := hprime_3103, heq := rfl },
  { C := 125067215, D := 65691648, P := 52730221073, Q := 50195376000, lo := 547430, hi := 1094857, k := 12046904874305, N0 := 43491755286288123638297336034021845695, pe := [(5, 1), (7, 1), (8837, 1), (252138707, 1), (557692128866952228655403, 1)], hprime := hprime_3104, heq := rfl },
  { C := 125067215, D := 65691648, P := 50001199327, Q := 47597457600, lo := 54749469, hi := 109498935, k := 114220485295, N0 := 39106397370716987423233512659690042705, pe := [(5, 1), (7, 1), (41, 1), (25344016542787, 1), (1075277267580480445889, 1)], hprime := hprime_3105, heq := rfl },
  { C := 125067215, D := 65691648, P := 92307871541, Q := 87870451200, lo := 547573, hi := 1095142, k := 21083452526885, N0 := 133280074029278026448528685563906961115, pe := [(5, 1), (7, 2), (23, 1), (301039, 1), (1439749, 1), (54570980459870003741659, 1)], hprime := hprime_3106, heq := rfl },
  { C := 125067215, D := 65691648, P := 211399508821, Q := 201237120000, lo := 547594, hi := 1095185, k := 48282537116485, N0 := 699029814029223826781541900488995683515, pe := [(5, 1), (7, 1), (23, 1), (868360017427607238237940249054653023, 1)], hprime := hprime_3107, heq := rfl },
  { C := 125067215, D := 65691648, P := 13323113077, Q := 12682644912, lo := 547605, hi := 1095207, k := 3042865719397, N0 := 2776509597342737347556731425837143963, pe := [(7, 1), (17, 1), (23, 1), (54999643, 1), (18444399106726702243186193, 1)], hprime := hprime_3108, heq := rfl },
  { C := 125067215, D := 65691648, P := 211392689537, Q := 201230628480, lo := 547672, hi := 1095341, k := 48274101640625, N0 := 698984716240785126515760916405817565775, pe := [(5, 2), (7, 1), (23, 2), (1511553143, 1), (4995173050697136684050039, 1)], hprime := hprime_3109, heq := rfl },
  { C := 125067215, D := 65691648, P := 172686433553, Q := 164384760960, lo := 54768413, hi := 109536822, k := 394340659265, N0 := 466448183929109704830529523630344703935, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (9257, 1), (374818304063884510955996568493, 1)], hprime := hprime_3110, heq := rfl },
  { C := 125067215, D := 65691648, P := 24544029383, Q := 23364149760, lo := 547773, hi := 1095543, k := 5603896430615, N0 := 9422789196984689181684515431417540585, pe := [(5, 1), (7, 1), (43, 1), (73, 1), (85766979447364394317430623323329, 1)], hprime := hprime_3111, heq := rfl },
  { C := 125067215, D := 65691648, P := 211379050969, Q := 201217645440, lo := 547828, hi := 1095653, k := 48257230688905, N0 := 698894525028262627570937411783851781495, pe := [(5, 1), (7, 1), (23, 1), (5507, 1), (62383, 1), (18472783403, 1), (136805036797982213, 1)], hprime := hprime_3112, heq := rfl },
  { C := 125067215, D := 65691648, P := 175608496747, Q := 167166377280, lo := 5478471, hi := 10956938, k := 4008942065275, N0 := 482367554223435821554043117912509557125, pe := [(5, 3), (7, 1), (23, 1), (59, 1), (406247019032265140797172854332043, 1)], hprime := hprime_3113, heq := rfl },
  { C := 125067215, D := 65691648, P := 211368822043, Q := 201207908160, lo := 547945, hi := 1095887, k := 48244577475115, N0 := 698826885437681292250715938918719088085, pe := [(5, 1), (7, 1), (23, 1), (74441251, 1), (61343051006507, 1), (190105503183121, 1)], hprime := hprime_3114, heq := rfl },
  { C := 125067215, D := 65691648, P := 122517038737, Q := 116627212800, lo := 5480138, hi := 10960273, k := 2796073681345, N0 := 234790229285517470395029727123819822655, pe := [(5, 1), (7, 1), (15307, 1), (91459, 1), (188914001, 1), (25364791620795169541, 1)], hprime := hprime_3115, heq := rfl },
  { C := 125067215, D := 65691648, P := 211362002759, Q := 201201416640, lo := 548023, hi := 1096044, k := 48236141999255, N0 := 698781794195774944365042650152126647145, pe := [(5, 1), (7, 1), (23, 1), (27479, 1), (68986219, 1), (27809264267, 1), (16466182902667, 1)], hprime := hprime_3116, heq := rfl },
  { C := 125067215, D := 65691648, P := 138834612173, Q := 132160560000, lo := 548029, hi := 1096055, k := 31683923551805, N0 := 301497179363562436743052978765279648195, pe := [(5, 1), (7, 1), (11471, 1), (330749, 1), (1730876747, 1), (1311744482162021329, 1)], hprime := hprime_3117, heq := rfl },
  { C := 125067215, D := 65691648, P := 211351773833, Q := 201191679360, lo := 548141, hi := 1096278, k := 48223488785465, N0 := 698714160060637236028244256717482017735, pe := [(5, 1), (7, 1), (23, 1), (617542086585409, 1), (1405520238297798499003, 1)], hprime := hprime_3118, heq := rfl },
  { C := 125067215, D := 65691648, P := 138827764681, Q := 132154041600, lo := 548212, hi := 1096420, k := 31671801080185, N0 := 301467439498163301991937941178329863815, pe := [(5, 1), (7, 1), (263, 1), (408133882909897, 1), (80244258528776192819, 1)], hprime := hprime_3119, heq := rfl },
  { C := 125067215, D := 65691648, P := 8077740017, Q := 7689427200, lo := 548321, hi := 1096638, k := 1842467808545, N0 := 1020628032994101492219818846596127455, pe := [(5, 1), (7, 1), (13, 1), (444108037, 1), (5050884800927325511497173, 1)], hprime := hprime_3120, heq := rfl },
  { C := 125067215, D := 65691648, P := 13322147039, Q := 12681725280, lo := 548395, hi := 1096786, k := 3038264696495, N0 := 2776106963943117194720563195121492305, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (359, 1), (185034961, 1), (3053818011962747758747, 1)], hprime := hprime_3121, heq := rfl },
  { C := 125067215, D := 65691648, P := 211317677413, Q := 201159221760, lo := 548532, hi := 1097061, k := 48181311406165, N0 := 698488736583767258500416289467448197035, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (463, 1), (1345623490229971, 1), (23605160864430241, 1)], hprime := hprime_3122, heq := rfl },
  { C := 125067215, D := 65691648, P := 2169695441, Q := 2065393920, lo := 548705, hi := 1097406, k := 494543893505, N0 := 73635171477587217486620405704887295, pe := [(5, 1), (17, 2), (31, 2), (53026634940958428890479860371, 1)], hprime := hprime_3123, heq := rfl },
  { C := 125067215, D := 65691648, P := 211297219561, Q := 201139747200, lo := 548767, hi := 1097531, k := 48156004978585, N0 := 698353499955064878330673363294989709415, pe := [(5, 1), (7, 1), (23, 1), (721783, 1), (1201912313978823952087444742141, 1)], hprime := hprime_3124, heq := rfl },
  { C := 125067215, D := 65691648, P := 6818040101, Q := 6490283520, lo := 548850, hi := 1097696, k := 1553641693205, N0 := 727121274961953671863919093881839595, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (751851348186451, 1), (15207292434101851, 1)], hprime := hprime_3125, heq := rfl },
  { C := 125067215, D := 65691648, P := 138803798459, Q := 132131227200, lo := 548852, hi := 1097701, k := 31629372429515, N0 := 301363361520722400114567830246265842485, pe := [(5, 1), (7, 1), (1889, 1), (13457079301, 1), (338719061662268624890939, 1)], hprime := hprime_3126, heq := rfl },
  { C := 125067215, D := 65691648, P := 211280171351, Q := 201123518400, lo := 548963, hi := 1097923, k := 48134916288935, N0 := 698240812766126210992163237107169087065, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (51022346566761140737461690691060949, 1)], hprime := hprime_3127, heq := rfl },
  { C := 125067215, D := 65691648, P := 64855144267, Q := 61737318720, lo := 54902509, hi := 109805015, k := 147739194715, N0 := 65792414616702604450929010236016478885, pe := [(5, 1), (7, 1), (67, 1), (388301, 1), (7021759, 1), (9355231, 1), (1099927434262577, 1)], hprime := hprime_3128, heq := rfl },
  { C := 125067215, D := 65691648, P := 211266532783, Q := 201110535360, lo := 549120, hi := 1098237, k := 48118045337215, N0 := 698150669561507629501462831473498265985, pe := [(5, 1), (7, 1), (23, 1), (683, 1), (1269791965591167264446155218525319, 1)], hprime := hprime_3129, heq := rfl },
  { C := 125067215, D := 65691648, P := 138793527221, Q := 132121449600, lo := 549127, hi := 1098252, k := 31611188722085, N0 := 301318762173941094429758030619314701915, pe := [(5, 1), (7, 1), (51005429, 1), (627648743, 1), (268921213428552279827, 1)], hprime := hprime_3130, heq := rfl },
  { C := 125067215, D := 65691648, P := 211246074931, Q := 201091060800, lo := 549356, hi := 1098709, k := 48092738909635, N0 := 698015465665467011232258381883968162365, pe := [(5, 1), (7, 1), (23, 1), (395181071, 1), (2194183934858575817598409783, 1)], hprime := hprime_3131, heq := rfl },
  { C := 125067215, D := 65691648, P := 138783255983, Q := 132111672000, lo := 549403, hi := 1098802, k := 31593005014655, N0 := 301274166127575808673957522598723625345, pe := [(5, 1), (7, 1), (21101441, 1), (73388587, 1), (5558443669573430292001, 1)], hprime := hprime_3132, heq := rfl },
  { C := 125067215, D := 65691648, P := 69544720741, Q := 66201569280, lo := 549403, hi := 1098803, k := 15831349140565, N0 := 75651245708539149660383828728085406635, pe := [(5, 1), (7, 1), (19, 1), (79, 1), (157384503130849, 1), (9149668927726973389, 1)], hprime := hprime_3133, heq := rfl },
  { C := 125067215, D := 65691648, P := 28654566137, Q := 27277084800, lo := 549445, hi := 1098886, k := 6522507602345, N0 := 12843264385325748332505286731263661655, pe := [(5, 1), (7, 1), (17, 1), (21585318294665123247908044926493549, 1)], hprime := hprime_3134, heq := rfl },
  { C := 125067215, D := 65691648, P := 10941438883, Q := 10415462400, lo := 549503, hi := 1099002, k := 2490286549555, N0 := 1872563811433828838879671629200938445, pe := [(5, 1), (7, 1), (599, 1), (599117, 1), (248046694733, 1), (601030722450593, 1)], hprime := hprime_3135, heq := rfl },
  { C := 125067215, D := 65691648, P := 175598267821, Q := 167156640000, lo := 5495497, hi := 10990990, k := 3996288851485, N0 := 482311361244672622852126906097432748515, pe := [(5, 1), (7, 1), (23, 1), (24593, 1), (404479436093, 1), (60231496716540713027, 1)], hprime := hprime_3136, heq := rfl },
  { C := 125067215, D := 65691648, P := 69541254683, Q := 66198269760, lo := 549778, hi := 1099553, k := 15819757411115, N0 := 75643704997025345164909650993404880085, pe := [(5, 1), (7, 1), (53, 1), (12063871, 1), (3380198414458241264458066837, 1)], hprime := hprime_3137, heq := rfl },
  { C := 125067215, D := 65691648, P := 6494170933, Q := 6181983360, lo := 549783, hi := 1099562, k := 1477329692965, N0 := 659682827764310668754998846353430235, pe := [(5, 1), (7, 1), (17, 1), (6301, 1), (5294788409641, 1), (33232278917837093, 1)], hprime := hprime_3138, heq := rfl },
  { C := 125067215, D := 65691648, P := 211205159227, Q := 201052111680, lo := 549828, hi := 1099653, k := 48042126054475, N0 := 697745097152579888974495654604422015925, pe := [(5, 2), (7, 1), (23, 1), (945671, 1), (72863115001, 1), (2515840497375399827, 1)], hprime := hprime_3139, heq := rfl },
  { C := 125067215, D := 65691648, P := 92269977619, Q := 87834378240, lo := 549880, hi := 1099757, k := 20986361217955, N0 := 133170668079617580909052445971443940445, pe := [(5, 1), (7, 1), (1181, 1), (99787, 1), (18033391, 1), (462277271, 1), (3872903985481, 1)], hprime := hprime_3140, heq := rfl },
  { C := 125067215, D := 65691648, P := 10940874149, Q := 10414924800, lo := 549905, hi := 1099807, k := 2488335215765, N0 := 1872370512030172177627612399469712235, pe := [(5, 1), (7, 1), (4289, 1), (344683, 1), (8052949, 1), (4493584256518571167, 1)], hprime := hprime_3141, heq := rfl },
  { C := 125067215, D := 65691648, P := 211164243523, Q := 201013162560, lo := 550301, hi := 1100600, k := 47991513199315, N0 := 697474781011951585757594489857561283885, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (1307, 1), (666678653934661, 1), (58491339878809823, 1)], hprime := hprime_3142, heq := rfl },
  { C := 125067215, D := 65691648, P := 138745594777, Q := 132075820800, lo := 550415, hi := 1100827, k := 31526331420745, N0 := 301110675527795709184212932488748003255, pe := [(5, 1), (7, 1), (4485781, 1), (1917873868103908831573829347753, 1)], hprime := hprime_3143, heq := rfl },
  { C := 125067215, D := 65691648, P := 211147195313, Q := 200996933760, lo := 550499, hi := 1100995, k := 47970424509665, N0 := 697362164743780069203584396266085493535, pe := [(5, 1), (7, 1), (23, 1), (177113, 1), (4708441, 1), (477699433, 1), (2174604101501483, 1)], hprime := hprime_3144, heq := rfl },
  { C := 125067215, D := 65691648, P := 138742171031, Q := 132072561600, lo := 550507, hi := 1101012, k := 31520270184935, N0 := 301095814946274864940848406579959959065, pe := [(5, 1), (7, 1), (997, 1), (12889, 1), (8375023, 1), (79934872093975147686401, 1)], hprime := hprime_3145, heq := rfl },
  { C := 125067215, D := 65691648, P := 69534322567, Q := 66191670720, lo := 550530, hi := 1101057, k := 15796573952215, N0 := 75628624701510516258117369165972121385, pe := [(5, 1), (7, 1), (1709, 1), (24379, 1), (51863307342319703081738287901, 1)], hprime := hprime_3146, heq := rfl },
  { C := 125067215, D := 65691648, P := 84153788507, Q := 80108206080, lo := 55055618, hi := 110111234, k := 191168141675, N0 := 110773100190104213261409354384500696725, pe := [(5, 2), (7, 1), (340369, 1), (8610484476361, 1), (215982555252094963, 1)], hprime := hprime_3147, heq := rfl },
  { C := 125067215, D := 65691648, P := 29500277237, Q := 28082140800, lo := 550571, hi := 1101138, k := 6701280591845, N0 := 13612564223588162944495238260363952155, pe := [(5, 1), (7, 2), (67, 1), (829275919804335238775220119425157, 1)], hprime := hprime_3148, heq := rfl },
  { C := 125067215, D := 65691648, P := 138735323539, Q := 132066043200, lo := 550692, hi := 1101381, k := 31508147713315, N0 := 301066094883371849763789118631170558685, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (210788719, 1), (101260809364831893024525163, 1)], hprime := hprime_3149, heq := rfl },
  { C := 125067215, D := 65691648, P := 6490768343, Q := 6178744320, lo := 550723, hi := 1101443, k := 1474033703975, N0 := 658991731446678920158017372188222425, pe := [(5, 2), (7, 1), (29837, 1), (126207964501731583538754350483, 1)], hprime := hprime_3150, heq := rfl },
  { C := 125067215, D := 65691648, P := 138731899793, Q := 132062784000, lo := 550784, hi := 1101566, k := 31502086477505, N0 := 301051235401989678830094356591169202495, pe := [(5, 1), (7, 1), (8601463868628276538002695902604834357, 1)], hprime := hprime_3151, heq := rfl },
  { C := 125067215, D := 65691648, P := 211113098893, Q := 200964476160, lo := 550894, hi := 1101786, k := 47928247130365, N0 := 697136959484655171012679606235574232835, pe := [(5, 1), (7, 1), (23, 1), (8377, 1), (2112341831441057, 1), (48940625145072223, 1)], hprime := hprime_3152, heq := rfl },
  { C := 125067215, D := 65691648, P := 211106279609, Q := 200957984640, lo := 550973, hi := 1101944, k := 47919811654505, N0 := 697091922797185092961237111773862431895, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (50938394066290470804620906961919067, 1)], hprime := hprime_3153, heq := rfl },
  { C := 125067215, D := 65691648, P := 14793250139, Q := 14082109440, lo := 551105, hi := 1102206, k := 3357176821355, N0 := 3423063437989199284138202261877361045, pe := [(5, 1), (7, 1), (4637, 1), (99206147, 1), (212603898970915182069233, 1)], hprime := hprime_3154, heq := rfl },
  { C := 125067215, D := 65691648, P := 211092641041, Q := 200945001600, lo := 551132, hi := 1102261, k := 47902940702785, N0 := 697001853786599838445090586394829281215, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (41, 1), (113717, 1), (12003731, 1), (533475586817738125721, 1)], hprime := hprime_3155, heq := rfl },
  { C := 125067215, D := 65691648, P := 211085821757, Q := 200938510080, lo := 551211, hi := 1102419, k := 47894505226925, N0 := 696956821463484661980386555477507931475, pe := [(5, 2), (7, 1), (23, 1), (1081509757619, 1), (160106714763125429303401, 1)], hprime := hprime_3156, heq := rfl },
  { C := 125067215, D := 65691648, P := 138714781063, Q := 132046488000, lo := 551247, hi := 1102491, k := 31471780298455, N0 := 300976943495772190709969365735095861545, pe := [(5, 1), (7, 1), (37, 1), (59, 1), (60307488139, 1), (65319102282245841964751, 1)], hprime := hprime_3157, heq := rfl },
  { C := 125067215, D := 65691648, P := 52709255477, Q := 50175417600, lo := 551409, hi := 1102814, k := 11955232523045, N0 := 43457176846061425090991362397020404955, pe := [(5, 1), (7, 2), (44357, 1), (30783585258401, 1), (129901468291253987, 1)], hprime := hprime_3158, heq := rfl },
  { C := 125067215, D := 65691648, P := 211061954263, Q := 200915789760, lo := 551489, hi := 1102975, k := 47864981061415, N0 := 696799219789013161019110914070908141785, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (8492651, 1), (34869015260340050064699469, 1)], hprime := hprime_3159, heq := rfl },
  { C := 125067215, D := 65691648, P := 122506767499, Q := 116617435200, lo := 5515548, hi := 11031092, k := 2777889973915, N0 := 234750863298405098809286651315143498085, pe := [(5, 1), (7, 1), (2399, 1), (5087, 1), (120293, 1), (3923687, 1), (15086521, 1), (77183302117, 1)], hprime := hprime_3160, heq := rfl },
  { C := 125067215, D := 65691648, P := 138701086079, Q := 132033451200, lo := 551617, hi := 1103232, k := 31447535355215, N0 := 300917516571630240071887956262957316785, pe := [(5, 1), (7, 1), (17, 1), (179, 1), (3769, 1), (749637553832234728352079445553, 1)], hprime := hprime_3161, heq := rfl },
  { C := 125067215, D := 65691648, P := 211041496411, Q := 200896315200, lo := 551727, hi := 1103451, k := 47839674633835, N0 := 696664146823619590352060370813091574165, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (5610095111, 1), (1733274506685571582499807, 1)], hprime := hprime_3162, heq := rfl },
  { C := 125067215, D := 65691648, P := 92238973501, Q := 87804864000, lo := 551784, hi := 1103565, k := 20906922874285, N0 := 133081187534314810436552874154110085715, pe := [(5, 1), (7, 1), (17, 1), (331, 1), (675727677952295363865814690162787, 1)], hprime := hprime_3163, heq := rfl },
  { C := 125067215, D := 65691648, P := 138694238587, Q := 132026932800, lo := 551803, hi := 1103603, k := 31435412883595, N0 := 300887805309836611372186779264461420405, pe := [(5, 1), (7, 1), (2190361, 1), (18288293, 1), (147202857323, 1), (1457912410777, 1)], hprime := hprime_3164, heq := rfl },
  { C := 125067215, D := 65691648, P := 211034677127, Q := 200889823680, lo := 551807, hi := 1103610, k := 47831239157975, N0 := 696619125411391667854202498756746352425, pe := [(5, 2), (7, 1), (13, 2), (23, 1), (147299, 1), (10888457, 1), (638523176541855904331, 1)], hprime := hprime_3165, heq := rfl },
  { C := 125067215, D := 65691648, P := 138690814841, Q := 132023673600, lo := 551896, hi := 1103788, k := 31429351647785, N0 := 300872950229009133677171072699606816215, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (197, 1), (4308916359464806152253201923671, 1)], hprime := hprime_3166, heq := rfl },
  { C := 125067215, D := 65691648, P := 10938050479, Q := 10412236800, lo := 551927, hi := 1103852, k := 2478578546815, N0 := 1871404164672695625347252034462861185, pe := [(5, 1), (7, 1), (53468690419219875009921486698938891, 1)], hprime := hprime_3167, heq := rfl },
  { C := 125067215, D := 65691648, P := 92235528599, Q := 87801584640, lo := 551996, hi := 1103990, k := 20898096391655, N0 := 133071247107809520458082168529666398745, pe := [(5, 1), (7, 2), (125593339, 1), (4324655683999406761664819759, 1)], hprime := hprime_3168, heq := rfl },
  { C := 125067215, D := 65691648, P := 138683967349, Q := 132017155200, lo := 552081, hi := 1104160, k := 31417229176165, N0 := 300843241167492851596809423438684295835, pe := [(5, 1), (7, 1), (43, 1), (18507591083, 1), (10800748752814025004472049, 1)], hprime := hprime_3169, heq := rfl },
  { C := 125067215, D := 65691648, P := 50235315149, Q := 47820326400, lo := 5521417, hi := 11042830, k := 1137895074365, N0 := 39473469400395680795539869263534429635, pe := [(5, 1), (7, 1), (271, 1), (10733873, 1), (387714025025654213943541567, 1)], hprime := hprime_3170, heq := rfl },
  { C := 125067215, D := 65691648, P := 210983532497, Q := 200841137280, lo := 552403, hi := 1104804, k := 47767973089025, N0 := 696281511190953078479364633493305733375, pe := [(5, 3), (7, 1), (23, 1), (34597839065388972843695137067990347, 1)], hprime := hprime_3171, heq := rfl },
  { C := 125067215, D := 65691648, P := 34764397781, Q := 33093204480, lo := 552594, hi := 1105185, k := 7868162516165, N0 := 18904150458242814977794225277014367035, pe := [(5, 1), (7, 1), (356929, 1), (1513238163671831891159964608969, 1)], hprime := hprime_3172, heq := rfl },
  { C := 125067215, D := 65691648, P := 14329676341, Q := 13640820480, lo := 552632, hi := 1105261, k := 3242986441765, N0 := 3211888840984991560908106849265513435, pe := [(5, 1), (7, 1), (19, 1), (347, 1), (13919043318606277484379999780137, 1)], hprime := hprime_3173, heq := rfl },
  { C := 125067215, D := 65691648, P := 138663424873, Q := 131997600000, lo := 552639, hi := 1105275, k := 31380861761305, N0 := 300754122784053391833082586606210238695, pe := [(5, 1), (7, 1), (31, 1), (15973, 1), (70658792286349, 1), (245600445058897171, 1)], hprime := hprime_3174, heq := rfl },
  { C := 125067215, D := 65691648, P := 69513526219, Q := 66171873600, lo := 552799, hi := 1105595, k := 15727023575515, N0 := 75583392835068270210989112819100200485, pe := [(5, 1), (7, 1), (18413, 1), (117282654079909800080671439928467, 1)], hprime := hprime_3175, heq := rfl },
  { C := 125067215, D := 65691648, P := 210949436077, Q := 200808679680, lo := 552802, hi := 1105602, k := 47725795709725, N0 := 696056480506024243757998385238412520675, pe := [(5, 2), (7, 1), (23, 1), (620401, 1), (312781003, 1), (891180631957715191969, 1)], hprime := hprime_3176, heq := rfl },
  { C := 125067215, D := 65691648, P := 210942616793, Q := 200802188160, lo := 552882, hi := 1105761, k := 47717360233865, N0 := 696011478733393378400463599131824329335, pe := [(5, 1), (7, 1), (23, 1), (1583, 1), (5667029, 1), (2484939543211, 1), (38785406246611, 1)], hprime := hprime_3177, heq := rfl },
  { C := 125067215, D := 65691648, P := 210939207151, Q := 200798942400, lo := 552922, hi := 1105841, k := 47713142495935, N0 := 695988978392622308420038514021579040065, pe := [(5, 1), (7, 1), (23, 1), (864582581854189203006259023629290733, 1)], hprime := hprime_3178, heq := rfl },
  { C := 125067215, D := 65691648, P := 210932387867, Q := 200792450880, lo := 553002, hi := 1106001, k := 47704707020075, N0 := 695943978802168893855872959687186074325, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (101, 1), (1249, 1), (140333, 1), (6632113, 1), (86629126775371549, 1)], hprime := hprime_3179, heq := rfl },
  { C := 125067215, D := 65691648, P := 8354876393, Q := 7953240960, lo := 553143, hi := 1106284, k := 1889065248665, N0 := 1091862125422164939816405053102610535, pe := [(5, 1), (7, 1), (251, 1), (82895831, 1), (1499316588397324278217121, 1)], hprime := hprime_3180, heq := rfl },
  { C := 125067215, D := 65691648, P := 210918749299, Q := 200779467840, lo := 553162, hi := 1106321, k := 47687836068355, N0 := 695853983985616966314280314562790594045, pe := [(5, 1), (7, 1), (23, 1), (307, 1), (1171, 1), (4648307, 1), (17381895829, 1), (29760143483359, 1)], hprime := hprime_3181, heq := rfl },
  { C := 125067215, D := 65691648, P := 138642882397, Q := 131978044800, lo := 553198, hi := 1106394, k := 31344494346445, N0 := 300665017602278011785392916199176437555, pe := [(5, 1), (7, 1), (17, 1), (17305097, 1), (29200608197385600380272565977, 1)], hprime := hprime_3182, heq := rfl },
  { C := 125067215, D := 65691648, P := 6846616477, Q := 6517486080, lo := 553204, hi := 1106405, k := 1547873018125, N0 := 733229188416315528072776039775084275, pe := [(5, 2), (7, 1), (23, 1), (32189, 1), (11569213, 1), (9658408349, 1), (50647381327, 1)], hprime := hprime_3183, heq := rfl },
  { C := 125067215, D := 65691648, P := 210898291447, Q := 200759993280, lo := 553402, hi := 1106801, k := 47662529640775, N0 := 695719002671676328968737505737173501625, pe := [(5, 3), (7, 1), (23, 1), (2378791, 1), (14532545453346623254396745963, 1)], hprime := hprime_3184, heq := rfl },
  { C := 125067215, D := 65691648, P := 210888062521, Q := 200750256000, lo := 553522, hi := 1107041, k := 47649876426985, N0 := 695651516924605274581046872811804213015, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (677, 1), (79959547, 1), (765696719, 1), (73670503956521, 1)], hprime := hprime_3185, heq := rfl },
  { C := 125067215, D := 65691648, P := 10935791543, Q := 10410086400, lo := 553557, hi := 1107110, k := 2470773211655, N0 := 1870631266379682488298886682836516345, pe := [(5, 1), (7, 2), (887, 1), (8607925207094229520736657307763, 1)], hprime := hprime_3186, heq := rfl },
  { C := 125067215, D := 65691648, P := 15437568911, Q := 14695454400, lo := 553979, hi := 1107955, k := 3485220349535, N0 := 3727739542689421609965516481217026465, pe := [(5, 1), (23, 1), (29, 1), (3210001, 1), (348212658287697853922867879, 1)], hprime := hprime_3187, heq := rfl },
  { C := 125067215, D := 65691648, P := 11233971751, Q := 10693932480, lo := 553994, hi := 1107985, k := 2536137610615, N0 := 1974032947684078644511920364375976585, pe := [(5, 1), (7, 1), (40559, 1), (1390590038275160802437310277709, 1)], hprime := hprime_3188, heq := rfl },
  { C := 125067215, D := 65691648, P := 210847146817, Q := 200711306880, lo := 554003, hi := 1108003, k := 47599263571825, N0 := 695381606668982818930822817693255442575, pe := [(5, 2), (7, 1), (23, 1), (330389, 1), (645751, 1), (1140859, 1), (5372399, 1), (132119345977, 1)], hprime := hprime_3189, heq := rfl },
  { C := 125067215, D := 65691648, P := 52695278413, Q := 50162112000, lo := 554095, hi := 1108187, k := 11894117622205, N0 := 43434132192237429148938502271806217795, pe := [(5, 1), (7, 1), (13, 1), (131, 1), (728699474746035217665271407965879, 1)], hprime := hprime_3190, heq := rfl },
  { C := 125067215, D := 65691648, P := 34760840047, Q := 33089817600, lo := 554198, hi := 1108393, k := 7844588050495, N0 := 18900281314963234857074270223013357505, pe := [(5, 1), (7, 1), (3359, 1), (69403, 1), (2143177, 1), (1080821404077434026967, 1)], hprime := hprime_3191, heq := rfl },
  { C := 125067215, D := 65691648, P := 210830098607, Q := 200695078080, lo := 554204, hi := 1108405, k := 47578174882175, N0 := 695269159519563738862928186446909636225, pe := [(5, 2), (7, 1), (23, 1), (541763, 1), (6637949, 1), (48033455221999078694207, 1)], hprime := hprime_3192, heq := rfl },
  { C := 125067215, D := 65691648, P := 2289137789, Q := 2179094400, lo := 554253, hi := 1108503, k := 516545654765, N0 := 81965597901407639399608772338569235, pe := [(5, 1), (7, 1), (5077, 1), (87711778597, 1), (5258943268597505609, 1)], hprime := hprime_3193, heq := rfl },
  { C := 125067215, D := 65691648, P := 210819869681, Q := 200685340800, lo := 554324, hi := 1108646, k := 47565521668385, N0 := 695201695594267192408929871243492603615, pe := [(5, 1), (7, 1), (23, 1), (3297617, 1), (35854890271, 1), (7304093622106077149, 1)], hprime := hprime_3194, heq := rfl },
  { C := 125067215, D := 65691648, P := 92197634677, Q := 87765511680, lo := 554345, hi := 1108687, k := 20801005082725, N0 := 132961926919492233005423797750218827675, pe := [(5, 2), (7, 1), (311, 1), (9377, 1), (111872248171, 1), (2328855706758562073, 1)], hprime := hprime_3195, heq := rfl },
  { C := 125067215, D := 65691648, P := 138598373699, Q := 131935675200, lo := 554415, hi := 1108826, k := 31265698280915, N0 := 300472001664140072930137242915655191085, pe := [(5, 1), (7, 1), (1909991, 1), (303546367, 1), (14807427181681881326023, 1)], hprime := hprime_3196, heq := rfl },
  { C := 125067215, D := 65691648, P := 210806231113, Q := 200672357760, lo := 554485, hi := 1108967, k := 47548650716665, N0 := 695111748785619182321460325107392086535, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (47, 1), (966957285144803519884067697143959, 1)], hprime := hprime_3197, heq := rfl },
  { C := 125067215, D := 65691648, P := 320091949, Q := 304704000, lo := 5545483, hi := 11090963, k := 7219031965, N0 := 1602642066995758863550049802408035, pe := [(5, 1), (23, 1), (43, 1), (1153, 1), (20183, 1), (105075853, 1), (132541624869529, 1)], hprime := hprime_3198, heq := rfl },
  { C := 125067215, D := 65691648, P := 175567581043, Q := 167127428160, lo := 5547228, hi := 11094453, k := 3958329210115, N0 := 482142801947980083886701356601959353085, pe := [(5, 1), (7, 1), (23, 1), (2081, 1), (599779, 1), (69277051, 1), (2545783843, 1), (2720855971, 1)], hprime := hprime_3199, heq := rfl }]
