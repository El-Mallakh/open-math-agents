-- fac_part_23.lean (t387): gap-table entries 9200..9599 (400 entries).
-- hprime_9200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_9200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (165437, 1), (9836343833060449949563846507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP165437
  · exact FacP27.primeP9836343833060449949563846507

private theorem hprime_9201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (18143, 1), (7065605633, 1), (459271068378181021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP18143
  · exact FacP12.primeP7065605633
  · exact FacP21.primeP459271068378181021

private theorem hprime_9202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (31, 1), (41, 1), (53, 1), (67957, 1), (139047222840346919871953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP67957
  · exact FacP25.primeP139047222840346919871953

private theorem hprime_9203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9241, 1), (23251, 1), (7346371, 1), (2274694156102391399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9241
  · exact FacP1.primeP23251
  · exact FacP7.primeP7346371
  · exact FacP21.primeP2274694156102391399

private theorem hprime_9204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1693, 1), (302936080221255251075671744309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1693
  · exact FacP28.primeP302936080221255251075671744309

private theorem hprime_9205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 2), (89490066769, 1), (1806975737225586581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP14.primeP89490066769
  · exact FacP21.primeP1806975737225586581

private theorem hprime_9206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (8501, 1), (2411433067039, 1), (410099016954313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP8501
  · exact FacP16.primeP2411433067039
  · exact FacP18.primeP410099016954313

private theorem hprime_9207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (211145271361443099710911857415967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP211145271361443099710911857415967

private theorem hprime_9208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (56957, 1), (258887, 1), (32963510143, 1), (478254166921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP56957
  · exact FacP4.primeP258887
  · exact FacP13.primeP32963510143
  · exact FacP15.primeP478254166921

private theorem hprime_9209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (2876320835153, 1), (23540865542099957221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2876320835153
  · exact FacP22.primeP23540865542099957221

private theorem hprime_9210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6169765803613, 1), (581631624170713185943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP6169765803613
  · exact FacP23.primeP581631624170713185943

private theorem hprime_9211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (1187, 1), (5149795742505296751296241631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP0.primeP1187
  · exact FacP27.primeP5149795742505296751296241631

private theorem hprime_9212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1289, 1), (8747, 1), (64305278087, 1), (380628294300983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP0.primeP8747
  · exact FacP14.primeP64305278087
  · exact FacP18.primeP380628294300983

private theorem hprime_9213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (183461666723, 1), (102367303444781540063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP14.primeP183461666723
  · exact FacP23.primeP102367303444781540063

private theorem hprime_9214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (43, 1), (53, 1), (349, 1), (1903102829, 1), (743152915945527727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP12.primeP1903102829
  · exact FacP21.primeP743152915945527727

private theorem hprime_9215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (227219, 1), (24747237539, 1), (1023775652397613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP4.primeP227219
  · exact FacP13.primeP24747237539
  · exact FacP18.primeP1023775652397613

private theorem hprime_9216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (590784107, 1), (6069947111558851443311537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP590784107
  · exact FacP26.primeP6069947111558851443311537

private theorem hprime_9217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (277, 1), (8242411, 1), (50663949431201060903077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP7.primeP8242411
  · exact FacP24.primeP50663949431201060903077

private theorem hprime_9218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (277, 1), (10937, 1), (2148121676074259128480361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP1.primeP10937
  · exact FacP25.primeP2148121676074259128480361

private theorem hprime_9219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1861, 1), (5849, 1), (146933, 1), (8995543, 1), (249226829618099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1861
  · exact FacP0.primeP5849
  · exact FacP3.primeP146933
  · exact FacP8.primeP8995543
  · exact FacP18.primeP249226829618099

private theorem hprime_9220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (193, 1), (89293, 1), (1588197680686964882793361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP193
  · exact FacP3.primeP89293
  · exact FacP25.primeP1588197680686964882793361

private theorem hprime_9221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12941, 1), (277033461550427446390090345379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12941
  · exact FacP28.primeP277033461550427446390090345379

private theorem hprime_9222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (94427, 1), (3523993157, 1), (633743593145890603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP94427
  · exact FacP12.primeP3523993157
  · exact FacP21.primeP633743593145890603

private theorem hprime_9223 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (31, 1), (79728708017624166660820766035283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP29.primeP79728708017624166660820766035283

private theorem hprime_9224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (821, 1), (4603, 1), (20981, 1), (362369057, 1), (284141850511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP821
  · exact FacP0.primeP4603
  · exact FacP1.primeP20981
  · exact FacP10.primeP362369057
  · exact FacP15.primeP284141850511

private theorem hprime_9225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (241, 1), (782668531629278869626536861821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP28.primeP782668531629278869626536861821

private theorem hprime_9226 : ∀ q e, (q, e) ∈ [(5, 1), (13, 2), (17, 1), (23, 1), (463, 1), (10304297, 1), (19996297, 1), (2147119700903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP463
  · exact FacP8.primeP10304297
  · exact FacP8.primeP19996297
  · exact FacP16.primeP2147119700903

private theorem hprime_9227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3833, 1), (934832736335453852878760194583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3833
  · exact FacP28.primeP934832736335453852878760194583

private theorem hprime_9228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (6781, 1), (89501, 1), (37875727, 1), (105106608683429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP0.primeP6781
  · exact FacP3.primeP89501
  · exact FacP9.primeP37875727
  · exact FacP17.primeP105106608683429

private theorem hprime_9229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (113, 1), (149, 1), (431, 1), (7569985271, 1), (31402290262891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP113
  · exact FacP0.primeP149
  · exact FacP0.primeP431
  · exact FacP12.primeP7569985271
  · exact FacP17.primeP31402290262891

private theorem hprime_9230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439321942154479, 1), (8155050931103493941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP439321942154479
  · exact FacP22.primeP8155050931103493941

private theorem hprime_9231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16747, 1), (12583044522938775336134116141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP16747
  · exact FacP27.primeP12583044522938775336134116141

private theorem hprime_9232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (70017683, 1), (51155005971653580672818173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP70017683
  · exact FacP26.primeP51155005971653580672818173

private theorem hprime_9233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (149650834849, 1), (108291126593397841721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP14.primeP149650834849
  · exact FacP23.primeP108291126593397841721

private theorem hprime_9234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4297, 1), (119052281255999993196035219471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4297
  · exact FacP28.primeP119052281255999993196035219471

private theorem hprime_9235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5185753, 1), (13752755641, 1), (50206697461411493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5185753
  · exact FacP13.primeP13752755641
  · exact FacP20.primeP50206697461411493

private theorem hprime_9236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (115198931, 1), (71946943403, 1), (502917342307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP10.primeP115198931
  · exact FacP14.primeP71946943403
  · exact FacP15.primeP502917342307

private theorem hprime_9237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (67554727882072942947666872451863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP67554727882072942947666872451863

private theorem hprime_9238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (61, 1), (1019, 1), (261509, 1), (353531, 1), (629929421923871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1019
  · exact FacP4.primeP261509
  · exact FacP4.primeP353531
  · exact FacP18.primeP629929421923871

private theorem hprime_9239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (25463, 1), (122002197371, 1), (8664421492279871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP25463
  · exact FacP14.primeP122002197371
  · exact FacP19.primeP8664421492279871

private theorem hprime_9240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (24623, 1), (173259078961833974593167337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP1.primeP24623
  · exact FacP26.primeP173259078961833974593167337

private theorem hprime_9241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (83, 1), (12251, 1), (26959, 1), (26183756993, 1), (54790967449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP12251
  · exact FacP1.primeP26959
  · exact FacP13.primeP26183756993
  · exact FacP14.primeP54790967449

private theorem hprime_9242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (86072611, 1), (317352981457744131605179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP9.primeP86072611
  · exact FacP25.primeP317352981457744131605179

private theorem hprime_9243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3578213218883611864715267394956959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3578213218883611864715267394956959

private theorem hprime_9244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (2969, 1), (302933717, 1), (377545271, 1), (48557987099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP10.primeP302933717
  · exact FacP10.primeP377545271
  · exact FacP14.primeP48557987099

private theorem hprime_9245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (55501, 1), (238922911, 1), (8198124001, 1), (32911591619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55501
  · exact FacP10.primeP238922911
  · exact FacP13.primeP8198124001
  · exact FacP13.primeP32911591619

private theorem hprime_9246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5476483, 1), (93326123918393380783495439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5476483
  · exact FacP26.primeP93326123918393380783495439

private theorem hprime_9247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1061, 1), (37886543137889202494028706771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1061
  · exact FacP28.primeP37886543137889202494028706771

private theorem hprime_9248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (3041, 1), (3120424212389810797372951537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3041
  · exact FacP27.primeP3120424212389810797372951537

private theorem hprime_9249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (1033, 1), (512927923, 1), (14094843884291543999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP1033
  · exact FacP11.primeP512927923
  · exact FacP22.primeP14094843884291543999

private theorem hprime_9250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3137, 1), (41959, 1), (120937, 1), (26112991, 1), (8605788488449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3137
  · exact FacP2.primeP41959
  · exact FacP3.primeP120937
  · exact FacP8.primeP26112991
  · exact FacP16.primeP8605788488449

private theorem hprime_9251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (26317, 1), (26813, 1), (59905987, 1), (4453511539084693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP26317
  · exact FacP1.primeP26813
  · exact FacP9.primeP59905987
  · exact FacP19.primeP4453511539084693

private theorem hprime_9252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (479, 1), (689639914247, 1), (28720366838446039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP15.primeP689639914247
  · exact FacP20.primeP28720366838446039

private theorem hprime_9253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (508694777, 1), (19582207522793927521313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP11.primeP508694777
  · exact FacP24.primeP19582207522793927521313

private theorem hprime_9254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (87220159228742633013734117232899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP87220159228742633013734117232899

private theorem hprime_9255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (167, 1), (123931924931, 1), (230674868409229133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP167
  · exact FacP14.primeP123931924931
  · exact FacP20.primeP230674868409229133

private theorem hprime_9256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (37511, 1), (141041, 1), (2312660929, 1), (292202272998941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP37511
  · exact FacP3.primeP141041
  · exact FacP12.primeP2312660929
  · exact FacP18.primeP292202272998941

private theorem hprime_9257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (420331, 1), (190040639, 1), (844399298578409207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP420331
  · exact FacP10.primeP190040639
  · exact FacP21.primeP844399298578409207

private theorem hprime_9258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1117, 1), (5402027311, 1), (43410402796211568121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1117
  · exact FacP12.primeP5402027311
  · exact FacP22.primeP43410402796211568121

private theorem hprime_9259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (359, 1), (2417, 1), (30097, 1), (10920982317943840853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP151
  · exact FacP0.primeP359
  · exact FacP0.primeP2417
  · exact FacP2.primeP30097
  · exact FacP22.primeP10920982317943840853

private theorem hprime_9260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (5172278123, 1), (17102836568367702497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP12.primeP5172278123
  · exact FacP22.primeP17102836568367702497

private theorem hprime_9261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (6079, 1), (1604329, 1), (4426799281, 1), (1235614223527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP6079
  · exact FacP6.primeP1604329
  · exact FacP12.primeP4426799281
  · exact FacP15.primeP1235614223527

private theorem hprime_9262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5347, 1), (668431028972981522261977993187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5347
  · exact FacP28.primeP668431028972981522261977993187

private theorem hprime_9263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (151, 1), (367, 1), (863, 1), (1217, 1), (6643958249, 1), (81786028451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP151
  · exact FacP0.primeP367
  · exact FacP0.primeP863
  · exact FacP0.primeP1217
  · exact FacP12.primeP6643958249
  · exact FacP14.primeP81786028451

private theorem hprime_9264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3134917, 1), (162851629262572572630266611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3134917
  · exact FacP26.primeP162851629262572572630266611

private theorem hprime_9265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (4882789, 1), (40683581, 1), (30960549659106791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP7.primeP4882789
  · exact FacP9.primeP40683581
  · exact FacP20.primeP30960549659106791

private theorem hprime_9266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (6796393, 1), (22857443657812031246708281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP7.primeP6796393
  · exact FacP26.primeP22857443657812031246708281

private theorem hprime_9267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (593, 1), (57220403, 1), (966012842508528887999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP593
  · exact FacP9.primeP57220403
  · exact FacP23.primeP966012842508528887999

private theorem hprime_9268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157, 1), (53819, 1), (1509289, 1), (14741653225311077603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP53819
  · exact FacP6.primeP1509289
  · exact FacP22.primeP14741653225311077603

private theorem hprime_9269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (131, 1), (29147, 1), (19089269358669536284922773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP29147
  · exact FacP26.primeP19089269358669536284922773

private theorem hprime_9270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (983, 1), (780348886631, 1), (8935390776949283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP0.primeP983
  · exact FacP15.primeP780348886631
  · exact FacP19.primeP8935390776949283

private theorem hprime_9271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (7001, 1), (302959, 1), (4018003784022700597079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP7001
  · exact FacP4.primeP302959
  · exact FacP24.primeP4018003784022700597079

private theorem hprime_9272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (31812041, 1), (2691240466122957092716321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP31812041
  · exact FacP25.primeP2691240466122957092716321

private theorem hprime_9273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (46722828392509, 1), (2635290668844325799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP46722828392509
  · exact FacP21.primeP2635290668844325799

private theorem hprime_9274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (378949, 1), (11420363, 1), (35859890205998355989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP4.primeP378949
  · exact FacP8.primeP11420363
  · exact FacP22.primeP35859890205998355989

private theorem hprime_9275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (281, 1), (10889, 1), (51787, 1), (21720292521531583879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP281
  · exact FacP1.primeP10889
  · exact FacP2.primeP51787
  · exact FacP22.primeP21720292521531583879

private theorem hprime_9276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167, 1), (1069427, 1), (293798505156909221555221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP6.primeP1069427
  · exact FacP25.primeP293798505156909221555221

private theorem hprime_9277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (10849376470943, 1), (365852837481622177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP10849376470943
  · exact FacP21.primeP365852837481622177

private theorem hprime_9278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (113, 1), (347, 1), (3332245421, 1), (306816727271360821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP113
  · exact FacP0.primeP347
  · exact FacP12.primeP3332245421
  · exact FacP21.primeP306816727271360821

private theorem hprime_9279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8443, 1), (24851, 1), (100621, 1), (681803147, 1), (247845674099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8443
  · exact FacP1.primeP24851
  · exact FacP3.primeP100621
  · exact FacP11.primeP681803147
  · exact FacP14.primeP247845674099

private theorem hprime_9280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (99989, 1), (35678348908602815824650199781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP99989
  · exact FacP28.primeP35678348908602815824650199781

private theorem hprime_9281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (452831, 1), (52872302666473735228513181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP5.primeP452831
  · exact FacP26.primeP52872302666473735228513181

private theorem hprime_9282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5333, 1), (40620451, 1), (156254909, 1), (15054660280441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5333
  · exact FacP9.primeP40620451
  · exact FacP10.primeP156254909
  · exact FacP17.primeP15054660280441

private theorem hprime_9283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (726661535063661573089382113767117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP726661535063661573089382113767117

private theorem hprime_9284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (284326468859, 1), (19569814223870784361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP15.primeP284326468859
  · exact FacP22.primeP19569814223870784361

private theorem hprime_9285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3566142707770296028912323658934159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3566142707770296028912323658934159

private theorem hprime_9286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (15437711, 1), (265784037523, 1), (349083293417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP8.primeP15437711
  · exact FacP15.primeP265784037523
  · exact FacP15.primeP349083293417

private theorem hprime_9287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (54262073, 1), (209360527, 1), (44829497885007497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP54262073
  · exact FacP10.primeP209360527
  · exact FacP20.primeP44829497885007497

private theorem hprime_9288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1176049241, 1), (28328167872369190121147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP11.primeP1176049241
  · exact FacP24.primeP28328167872369190121147

private theorem hprime_9289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2696707903, 1), (4970181737, 1), (4359544362179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP12.primeP2696707903
  · exact FacP12.primeP4970181737
  · exact FacP16.primeP4359544362179

private theorem hprime_9290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (11087, 1), (12893, 1), (3561309508468857421471997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11087
  · exact FacP1.primeP12893
  · exact FacP25.primeP3561309508468857421471997

private theorem hprime_9291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26107, 1), (34757, 1), (215767, 1), (331099, 1), (6745391, 1), (8148347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26107
  · exact FacP2.primeP34757
  · exact FacP4.primeP215767
  · exact FacP4.primeP331099
  · exact FacP7.primeP6745391
  · exact FacP7.primeP8148347

private theorem hprime_9292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (17431, 1), (286520929, 1), (1429619915572997909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP1.primeP17431
  · exact FacP10.primeP286520929
  · exact FacP21.primeP1429619915572997909

private theorem hprime_9293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (15557696862315411628661008058591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP29.primeP15557696862315411628661008058591

private theorem hprime_9294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1123, 1), (3009407, 1), (28634909, 1), (48688403, 1), (108009691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP7.primeP3009407
  · exact FacP8.primeP28634909
  · exact FacP9.primeP48688403
  · exact FacP10.primeP108009691

private theorem hprime_9295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (3709, 1), (1025393, 1), (187966447, 1), (74368632013943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP3709
  · exact FacP6.primeP1025393
  · exact FacP10.primeP187966447
  · exact FacP17.primeP74368632013943

private theorem hprime_9296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1552811495461, 1), (2293793768147638060669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1552811495461
  · exact FacP23.primeP2293793768147638060669

private theorem hprime_9297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (35393, 1), (48463, 1), (62440810291, 1), (211803391123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP35393
  · exact FacP2.primeP48463
  · exact FacP14.primeP62440810291
  · exact FacP14.primeP211803391123

private theorem hprime_9298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (307, 1), (397, 1), (2247630169571031007450638667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP397
  · exact FacP27.primeP2247630169571031007450638667

private theorem hprime_9299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17839287360469, 1), (199609668975732463081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP17839287360469
  · exact FacP23.primeP199609668975732463081

private theorem hprime_9300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (159599743, 1), (769347513844207510709137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP159599743
  · exact FacP25.primeP769347513844207510709137

private theorem hprime_9301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (859, 1), (46301, 1), (1544423, 1), (342987447781479623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP2.primeP46301
  · exact FacP6.primeP1544423
  · exact FacP21.primeP342987447781479623

private theorem hprime_9302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (134681, 1), (65511575299, 1), (2071089612948779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP3.primeP134681
  · exact FacP14.primeP65511575299
  · exact FacP19.primeP2071089612948779

private theorem hprime_9303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (209427701288987205016074634509077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP209427701288987205016074634509077

private theorem hprime_9304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (132439, 1), (4838333637041, 1), (292414384388219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP132439
  · exact FacP16.primeP4838333637041
  · exact FacP18.primeP292414384388219

private theorem hprime_9305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (375451, 1), (9481682941580791561010826509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP375451
  · exact FacP27.primeP9481682941580791561010826509

private theorem hprime_9306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4607956332268847, 1), (110352355434805271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4607956332268847
  · exact FacP20.primeP110352355434805271

private theorem hprime_9307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15121, 1), (61297, 1), (3840103431260595631164647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15121
  · exact FacP2.primeP61297
  · exact FacP25.primeP3840103431260595631164647

private theorem hprime_9308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2549, 1), (17681, 1), (109576371329, 1), (720640033570859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2549
  · exact FacP1.primeP17681
  · exact FacP14.primeP109576371329
  · exact FacP18.primeP720640033570859

private theorem hprime_9309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (94727742337, 1), (37568896146519027822797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP94727742337
  · exact FacP24.primeP37568896146519027822797

private theorem hprime_9310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1363975663, 1), (84163663571401841921353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP1363975663
  · exact FacP24.primeP84163663571401841921353

private theorem hprime_9311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (4679, 1), (5689, 1), (748883, 1), (3367982014401641011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4679
  · exact FacP0.primeP5689
  · exact FacP5.primeP748883
  · exact FacP21.primeP3367982014401641011

private theorem hprime_9312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (402361, 1), (58563101517079770945948319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP5.primeP402361
  · exact FacP26.primeP58563101517079770945948319

private theorem hprime_9313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (157, 1), (20173, 1), (3513739, 1), (2407230037, 1), (65863247731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP157
  · exact FacP1.primeP20173
  · exact FacP7.primeP3513739
  · exact FacP12.primeP2407230037
  · exact FacP14.primeP65863247731

private theorem hprime_9314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193327, 1), (79872530417, 1), (230403414892634171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP193327
  · exact FacP14.primeP79872530417
  · exact FacP20.primeP230403414892634171

private theorem hprime_9315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (359, 1), (6029, 1), (812167, 1), (70476053, 1), (1248493700863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP6029
  · exact FacP5.primeP812167
  · exact FacP9.primeP70476053
  · exact FacP15.primeP1248493700863

private theorem hprime_9316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (191, 1), (241687, 1), (24510200101, 1), (28843998840313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP191
  · exact FacP4.primeP241687
  · exact FacP13.primeP24510200101
  · exact FacP17.primeP28843998840313

private theorem hprime_9317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (594242227, 1), (402444911789, 1), (971442629779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP594242227
  · exact FacP15.primeP402444911789
  · exact FacP15.primeP971442629779

private theorem hprime_9318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (14957, 1), (22248449191, 1), (3225975485130239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP1.primeP14957
  · exact FacP13.primeP22248449191
  · exact FacP19.primeP3225975485130239

private theorem hprime_9319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (3079, 1), (3821, 1), (185021, 1), (84683483, 1), (8985533201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP3079
  · exact FacP0.primeP3821
  · exact FacP4.primeP185021
  · exact FacP9.primeP84683483
  · exact FacP13.primeP8985533201

private theorem hprime_9320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (109, 1), (569, 1), (9433, 1), (15838717, 1), (3224695877012381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP569
  · exact FacP1.primeP9433
  · exact FacP8.primeP15838717
  · exact FacP19.primeP3224695877012381

private theorem hprime_9321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 2), (1367, 1), (1141299906453246442636089313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1367
  · exact FacP27.primeP1141299906453246442636089313

private theorem hprime_9322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (593, 1), (6091, 1), (10816104462047538336427583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP0.primeP6091
  · exact FacP26.primeP10816104462047538336427583

private theorem hprime_9323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8494699, 1), (119687279, 1), (3496505430768356659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP8494699
  · exact FacP10.primeP119687279
  · exact FacP21.primeP3496505430768356659

private theorem hprime_9324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9216611, 1), (176439224591537695072082549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9216611
  · exact FacP26.primeP176439224591537695072082549

private theorem hprime_9325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (68239, 1), (148345867, 1), (198509628260961047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP68239
  · exact FacP10.primeP148345867
  · exact FacP20.primeP198509628260961047

private theorem hprime_9326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (187062967536145782199019317608961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP187062967536145782199019317608961

private theorem hprime_9327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (122556706427822082949652012736541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP122556706427822082949652012736541

private theorem hprime_9328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16073, 1), (221105774509048921379551069093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16073
  · exact FacP28.primeP221105774509048921379551069093

private theorem hprime_9329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (461, 1), (61153, 1), (126461, 1), (949634268019243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP461
  · exact FacP2.primeP61153
  · exact FacP3.primeP126461
  · exact FacP18.primeP949634268019243

private theorem hprime_9330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3553573646834323843359876626269339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3553573646834323843359876626269339

private theorem hprime_9331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3553417971271226244371326833589309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3553417971271226244371326833589309

private theorem hprime_9332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (273315894644234441010339586115653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP273315894644234441010339586115653

private theorem hprime_9333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6233267, 1), (1284798943079, 1), (443660738570123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6233267
  · exact FacP15.primeP1284798943079
  · exact FacP18.primeP443660738570123

private theorem hprime_9334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (31, 1), (137, 1), (1224354721973, 1), (34331198072161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP137
  · exact FacP15.primeP1224354721973
  · exact FacP17.primeP34331198072161

private theorem hprime_9335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (449, 1), (27568718400103811290883753603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP28.primeP27568718400103811290883753603

private theorem hprime_9336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (465281, 1), (5895335280799, 1), (1294925759063611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP465281
  · exact FacP16.primeP5895335280799
  · exact FacP19.primeP1294925759063611

private theorem hprime_9337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (2677183, 1), (4280533, 1), (57760529, 1), (15919761997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP6.primeP2677183
  · exact FacP7.primeP4280533
  · exact FacP9.primeP57760529
  · exact FacP13.primeP15919761997

private theorem hprime_9338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (586801561, 1), (444428637511, 1), (13616365894559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP586801561
  · exact FacP15.primeP444428637511
  · exact FacP17.primeP13616365894559

private theorem hprime_9339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (30313, 1), (1244591, 1), (5535959603377912483169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP30313
  · exact FacP6.primeP1244591
  · exact FacP24.primeP5535959603377912483169

private theorem hprime_9340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (1657, 1), (70541144911, 1), (10767385855637027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1657
  · exact FacP14.primeP70541144911
  · exact FacP19.primeP10767385855637027

private theorem hprime_9341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (556517671, 1), (7709225131892929417571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP11.primeP556517671
  · exact FacP24.primeP7709225131892929417571

private theorem hprime_9342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (122971, 1), (65762668235027162164707811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP3.primeP122971
  · exact FacP26.primeP65762668235027162164707811

private theorem hprime_9343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (50647, 1), (1046101214324935564381952141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP50647
  · exact FacP27.primeP1046101214324935564381952141

private theorem hprime_9344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (983, 1), (71972748779, 1), (1166552514837153289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP14.primeP71972748779
  · exact FacP21.primeP1166552514837153289

private theorem hprime_9345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (83, 1), (2579, 1), (113759, 1), (2974027632702948684557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP2579
  · exact FacP3.primeP113759
  · exact FacP24.primeP2974027632702948684557

private theorem hprime_9346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1831, 1), (671015591, 1), (222160367924798928943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1831
  · exact FacP11.primeP671015591
  · exact FacP23.primeP222160367924798928943

private theorem hprime_9347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (122349207968248876398774569604341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP122349207968248876398774569604341

private theorem hprime_9348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (977299, 1), (3630225675114184233387254791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP977299
  · exact FacP27.primeP3630225675114184233387254791

private theorem hprime_9349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (601, 1), (213467, 1), (3882913, 1), (165573220788384553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP4.primeP213467
  · exact FacP7.primeP3882913
  · exact FacP20.primeP165573220788384553

private theorem hprime_9350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3989, 1), (1476928890667, 1), (85993975664279399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3989
  · exact FacP15.primeP1476928890667
  · exact FacP20.primeP85993975664279399

private theorem hprime_9351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (154406959849007, 1), (8968233165171107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP18.primeP154406959849007
  · exact FacP19.primeP8968233165171107

private theorem hprime_9352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (45823, 1), (1579303695461171993621323007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP45823
  · exact FacP27.primeP1579303695461171993621323007

private theorem hprime_9353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (4519, 1), (8878033, 1), (9410501, 1), (12639983360369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP0.primeP4519
  · exact FacP8.primeP8878033
  · exact FacP8.primeP9410501
  · exact FacP16.primeP12639983360369

private theorem hprime_9354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8221, 1), (51859, 1), (8316597307376169911986231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8221
  · exact FacP2.primeP51859
  · exact FacP26.primeP8316597307376169911986231

private theorem hprime_9355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (61, 1), (3391, 1), (1085600119801, 1), (118707242325283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP3391
  · exact FacP15.primeP1085600119801
  · exact FacP18.primeP118707242325283

private theorem hprime_9356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3544498274607376326058173448723589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3544498274607376326058173448723589

private theorem hprime_9357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9715222921, 1), (364791614532945991781459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9715222921
  · exact FacP25.primeP364791614532945991781459

private theorem hprime_9358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49141261932559, 1), (72106614082432193501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP49141261932559
  · exact FacP22.primeP72106614082432193501

private theorem hprime_9359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (22973, 1), (62682869, 1), (70625833, 1), (20505898991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP1.primeP22973
  · exact FacP9.primeP62682869
  · exact FacP9.primeP70625833
  · exact FacP13.primeP20505898991

private theorem hprime_9360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (83, 1), (487, 1), (32411, 1), (707869, 1), (23730746382169571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP487
  · exact FacP2.primeP32411
  · exact FacP5.primeP707869
  · exact FacP20.primeP23730746382169571

private theorem hprime_9361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (3651133, 1), (14062834507, 1), (339898019957263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP3651133
  · exact FacP13.primeP14062834507
  · exact FacP18.primeP339898019957263

private theorem hprime_9362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3847786003, 1), (16868206913, 1), (54572026648231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3847786003
  · exact FacP13.primeP16868206913
  · exact FacP17.primeP54572026648231

private theorem hprime_9363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2278823, 1), (85510952537, 1), (18174679223636059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2278823
  · exact FacP14.primeP85510952537
  · exact FacP20.primeP18174679223636059

private theorem hprime_9364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 2), (53, 1), (592087, 1), (240980171, 1), (5565684079259363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP592087
  · exact FacP10.primeP240980171
  · exact FacP19.primeP5565684079259363

private theorem hprime_9365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1153, 1), (215297, 1), (14257582397945474716770899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP4.primeP215297
  · exact FacP26.primeP14257582397945474716770899

private theorem hprime_9366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3539058620946959485334720347060139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3539058620946959485334720347060139

private theorem hprime_9367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (1069, 1), (15287, 1), (128363316002158232494349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP1069
  · exact FacP1.primeP15287
  · exact FacP25.primeP128363316002158232494349

private theorem hprime_9368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (8209110274528009705969066709689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP29.primeP8209110274528009705969066709689

private theorem hprime_9369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (50549, 1), (534266220334249889118006811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP50549
  · exact FacP27.primeP534266220334249889118006811

private theorem hprime_9370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (16651, 1), (574163, 1), (316872923, 1), (37671496874831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP16651
  · exact FacP5.primeP574163
  · exact FacP10.primeP316872923
  · exact FacP17.primeP37671496874831

private theorem hprime_9371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (12953695419023, 1), (432755169372153653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP16.primeP12953695419023
  · exact FacP21.primeP432755169372153653

private theorem hprime_9372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (136382412497, 1), (84479141331122130821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP14.primeP136382412497
  · exact FacP22.primeP84479141331122130821

private theorem hprime_9373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1806885373, 1), (12468368335139401081949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP12.primeP1806885373
  · exact FacP24.primeP12468368335139401081949

private theorem hprime_9374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (169567, 1), (719231598420545355420973073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP169567
  · exact FacP27.primeP719231598420545355420973073

private theorem hprime_9375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (67, 1), (131, 1), (503917071421, 1), (1663102213518287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP131
  · exact FacP15.primeP503917071421
  · exact FacP19.primeP1663102213518287

private theorem hprime_9376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1117, 1), (22751793541, 1), (350543903776961021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP1117
  · exact FacP13.primeP22751793541
  · exact FacP21.primeP350543903776961021

private theorem hprime_9377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30355487, 1), (116496713672043801238048007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP30355487
  · exact FacP26.primeP116496713672043801238048007

private theorem hprime_9378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1241813, 1), (151875937, 1), (18747446817674618689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1241813
  · exact FacP10.primeP151875937
  · exact FacP22.primeP18747446817674618689

private theorem hprime_9379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3534761660339896276998790195646509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3534761660339896276998790195646509

private theorem hprime_9380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (151, 1), (1367, 1), (386377031, 1), (49297466961272483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1367
  · exact FacP10.primeP386377031
  · exact FacP20.primeP49297466961272483

private theorem hprime_9381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (583189, 1), (865794092688171098900520043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP583189
  · exact FacP27.primeP865794092688171098900520043

private theorem hprime_9382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (39924346927, 1), (5206656509382745138151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP13.primeP39924346927
  · exact FacP24.primeP5206656509382745138151

private theorem hprime_9383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (2221, 1), (3544488510793, 1), (368225952022127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2221
  · exact FacP16.primeP3544488510793
  · exact FacP18.primeP368225952022127

private theorem hprime_9384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (76519, 1), (130803389901688649145508177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP3.primeP76519
  · exact FacP26.primeP130803389901688649145508177

private theorem hprime_9385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (343507397, 1), (1116169699, 1), (18319598991451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP10.primeP343507397
  · exact FacP11.primeP1116169699
  · exact FacP17.primeP18319598991451

private theorem hprime_9386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1297, 1), (8353, 1), (38261863, 1), (139709951369189543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1297
  · exact FacP0.primeP8353
  · exact FacP9.primeP38261863
  · exact FacP20.primeP139709951369189543

private theorem hprime_9387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167, 1), (349, 1), (2604391, 1), (1224855845523294042937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP349
  · exact FacP6.primeP2604391
  · exact FacP23.primeP1224855845523294042937

private theorem hprime_9388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (257, 1), (347, 1), (1852373, 1), (12816577, 1), (1049840548109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP257
  · exact FacP0.primeP347
  · exact FacP6.primeP1852373
  · exact FacP8.primeP12816577
  · exact FacP15.primeP1049840548109

private theorem hprime_9389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3531657049192461761190807350634709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3531657049192461761190807350634709

private theorem hprime_9390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (200351, 1), (836239, 1), (2574203, 1), (17417363, 1), (470123879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP200351
  · exact FacP5.primeP836239
  · exact FacP6.primeP2574203
  · exact FacP8.primeP17417363
  · exact FacP11.primeP470123879

private theorem hprime_9391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 3), (53, 1), (247991, 1), (671903, 1), (307500823386925433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP4.primeP247991
  · exact FacP5.primeP671903
  · exact FacP21.primeP307500823386925433

private theorem hprime_9392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19993, 1), (71209, 1), (22840656071, 1), (108595683731257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19993
  · exact FacP3.primeP71209
  · exact FacP13.primeP22840656071
  · exact FacP18.primeP108595683731257

private theorem hprime_9393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (39673983856482269451890972323531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP39673983856482269451890972323531

private theorem hprime_9394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (2312411633923, 1), (2216147829116109797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2312411633923
  · exact FacP21.primeP2216147829116109797

private theorem hprime_9395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3187, 1), (1754929637, 1), (631243305535663403431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3187
  · exact FacP11.primeP1754929637
  · exact FacP23.primeP631243305535663403431

private theorem hprime_9396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (12239, 1), (97379, 1), (95538086093535759967999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP12239
  · exact FacP3.primeP97379
  · exact FacP24.primeP95538086093535759967999

private theorem hprime_9397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9730529, 1), (87887843, 1), (589630330348930391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9730529
  · exact FacP9.primeP87887843
  · exact FacP21.primeP589630330348930391

private theorem hprime_9398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (275841804264563, 1), (12795321732979286603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP275841804264563
  · exact FacP22.primeP12795321732979286603

private theorem hprime_9399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (449, 1), (2236921, 1), (1270375181, 1), (12185331796733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP449
  · exact FacP6.primeP2236921
  · exact FacP11.primeP1270375181
  · exact FacP16.primeP12185331796733

private theorem hprime_9400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (6081775271201281, 1), (20010478529287261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP19.primeP6081775271201281
  · exact FacP20.primeP20010478529287261

private theorem hprime_9401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (733, 1), (863, 1), (7311638536312016680403207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP733
  · exact FacP0.primeP863
  · exact FacP26.primeP7311638536312016680403207

private theorem hprime_9402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12479, 1), (606312750539, 1), (466379390644328719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12479
  · exact FacP15.primeP606312750539
  · exact FacP21.primeP466379390644328719

private theorem hprime_9403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (10939, 1), (295617897969235498730988841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP1.primeP10939
  · exact FacP27.primeP295617897969235498730988841

private theorem hprime_9404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (842417, 1), (11167337, 1), (375005172602718307571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP842417
  · exact FacP8.primeP11167337
  · exact FacP23.primeP375005172602718307571

private theorem hprime_9405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (3300776573, 1), (516043069626963976523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP12.primeP3300776573
  · exact FacP23.primeP516043069626963976523

private theorem hprime_9406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (5849687, 1), (3993498310412180247098747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP7.primeP5849687
  · exact FacP25.primeP3993498310412180247098747

private theorem hprime_9407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (587, 1), (1170009495157, 1), (76654089436870903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP587
  · exact FacP15.primeP1170009495157
  · exact FacP20.primeP76654089436870903

private theorem hprime_9408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (2241050356309, 1), (17293929561485994661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2241050356309
  · exact FacP22.primeP17293929561485994661

private theorem hprime_9409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (17491, 1), (246788280966710352349225337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP17491
  · exact FacP26.primeP246788280966710352349225337

private theorem hprime_9410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13859, 1), (14812961, 1), (985803209, 1), (17423937194849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13859
  · exact FacP8.primeP14812961
  · exact FacP11.primeP985803209
  · exact FacP17.primeP17423937194849

private theorem hprime_9411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1933, 1), (66104553693077, 1), (27585946542969649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP17.primeP66104553693077
  · exact FacP20.primeP27585946542969649

private theorem hprime_9412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (5807, 1), (172308337, 1), (4442291794356481547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP5807
  · exact FacP10.primeP172308337
  · exact FacP22.primeP4442291794356481547

private theorem hprime_9413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2053, 1), (4813, 1), (13803101717, 1), (891153508393667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2053
  · exact FacP0.primeP4813
  · exact FacP13.primeP13803101717
  · exact FacP18.primeP891153508393667

private theorem hprime_9414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (891655771, 1), (3952203254712533840151479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP891655771
  · exact FacP25.primeP3952203254712533840151479

private theorem hprime_9415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40009, 1), (434179, 1), (202857411681053498677949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40009
  · exact FacP5.primeP434179
  · exact FacP25.primeP202857411681053498677949

private theorem hprime_9416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13415124851, 1), (37522588260591833064377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP13415124851
  · exact FacP24.primeP37522588260591833064377

private theorem hprime_9417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3523539770883313677260725423633139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3523539770883313677260725423633139

private theorem hprime_9418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (569, 1), (260959, 1), (475873450947143670675623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP4.primeP260959
  · exact FacP25.primeP475873450947143670675623

private theorem hprime_9419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12721, 1), (51347, 1), (3805623377, 1), (1417251689755591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12721
  · exact FacP2.primeP51347
  · exact FacP12.primeP3805623377
  · exact FacP19.primeP1417251689755591

private theorem hprime_9420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1951, 1), (257926806277036886253165473827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1951
  · exact FacP28.primeP257926806277036886253165473827

private theorem hprime_9421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5394536443, 1), (652967083575218240878163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP5394536443
  · exact FacP25.primeP652967083575218240878163

private theorem hprime_9422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3521834779184708390000716036364009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3521834779184708390000716036364009

private theorem hprime_9423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (47087, 1), (2674631, 1), (27962257417767838547647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP47087
  · exact FacP6.primeP2674631
  · exact FacP24.primeP27962257417767838547647

private theorem hprime_9424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (90469, 1), (14956111, 1), (2602209174514610074621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP90469
  · exact FacP8.primeP14956111
  · exact FacP23.primeP2602209174514610074621

private theorem hprime_9425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (2399, 1), (7253, 1), (3687399257, 1), (70441669586279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP2399
  · exact FacP0.primeP7253
  · exact FacP12.primeP3687399257
  · exact FacP17.primeP70441669586279

private theorem hprime_9426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (887, 1), (13184069856665466630967246147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP887
  · exact FacP27.primeP13184069856665466630967246147

private theorem hprime_9427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38231, 1), (76279769, 1), (1206860942788056686681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP38231
  · exact FacP9.primeP76279769
  · exact FacP23.primeP1206860942788056686681

private theorem hprime_9428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3518942404131241562199273242376889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3518942404131241562199273242376889

private theorem hprime_9429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (64667, 1), (145140329, 1), (180492945504510869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP64667
  · exact FacP10.primeP145140329
  · exact FacP20.primeP180492945504510869

private theorem hprime_9430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (10629841900198448927599984984189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP29.primeP10629841900198448927599984984189

private theorem hprime_9431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (354994721, 1), (26287357911996188012417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP354994721
  · exact FacP24.primeP26287357911996188012417

private theorem hprime_9432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3517858069818357843604898478899239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3517858069818357843604898478899239

private theorem hprime_9433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (337, 1), (29401, 1), (23102771, 1), (159096731, 1), (726278129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP2.primeP29401
  · exact FacP8.primeP23102771
  · exact FacP10.primeP159096731
  · exact FacP11.primeP726278129

private theorem hprime_9434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4793, 1), (72718069, 1), (52841611909742867347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4793
  · exact FacP9.primeP72718069
  · exact FacP22.primeP52841611909742867347

private theorem hprime_9435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (7387287963533, 1), (264074786582179081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP16.primeP7387287963533
  · exact FacP21.primeP264074786582179081

private theorem hprime_9436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (317953001, 1), (21231255212991982196279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP10.primeP317953001
  · exact FacP24.primeP21231255212991982196279

private theorem hprime_9437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (911, 1), (13355632964336748957538223071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP27.primeP13355632964336748957538223071

private theorem hprime_9438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (191, 1), (439, 1), (11833, 1), (1767053, 1), (40922841150284141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP439
  · exact FacP1.primeP11833
  · exact FacP6.primeP1767053
  · exact FacP20.primeP40922841150284141

private theorem hprime_9439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (971, 1), (1301, 1), (1034233, 1), (62576037703700424961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP1301
  · exact FacP6.primeP1034233
  · exact FacP22.primeP62576037703700424961

private theorem hprime_9440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (969131, 1), (404404918097, 1), (34216248156599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP5.primeP969131
  · exact FacP15.primeP404404918097
  · exact FacP17.primeP34216248156599

private theorem hprime_9441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (107, 1), (1728905120389556280596212907923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP28.primeP1728905120389556280596212907923

private theorem hprime_9442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (275459, 1), (299063, 1), (16638731, 1), (13016173527911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP4.primeP275459
  · exact FacP4.primeP299063
  · exact FacP8.primeP16638731
  · exact FacP16.primeP13016173527911

private theorem hprime_9443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (502079208927412189012950489652577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP502079208927412189012950489652577

private theorem hprime_9444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (2242485250949, 1), (29570049975128194747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2242485250949
  · exact FacP22.primeP29570049975128194747

private theorem hprime_9445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (817723, 1), (2378394349, 1), (21770271462625879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP5.primeP817723
  · exact FacP12.primeP2378394349
  · exact FacP20.primeP21770271462625879

private theorem hprime_9446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (107, 1), (241, 1), (1489, 1), (1070036017681, 1), (300324661291747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP0.primeP241
  · exact FacP0.primeP1489
  · exact FacP15.primeP1070036017681
  · exact FacP18.primeP300324661291747

private theorem hprime_9447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (467, 1), (2777, 1), (11917484869, 1), (32479219532068747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP2777
  · exact FacP13.primeP11917484869
  · exact FacP20.primeP32479219532068747

private theorem hprime_9448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (45127, 1), (4458661, 1), (9235112094956706857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP2.primeP45127
  · exact FacP7.primeP4458661
  · exact FacP22.primeP9235112094956706857

private theorem hprime_9449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4651, 1), (1307693, 1), (256085564807, 1), (322256044427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4651
  · exact FacP6.primeP1307693
  · exact FacP15.primeP256085564807
  · exact FacP15.primeP322256044427

private theorem hprime_9450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6344929, 1), (50839951, 1), (109993359225393947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP7.primeP6344929
  · exact FacP9.primeP50839951
  · exact FacP20.primeP109993359225393947

private theorem hprime_9451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (547617243332573, 1), (2742818826450037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2339
  · exact FacP18.primeP547617243332573
  · exact FacP19.primeP2742818826450037

private theorem hprime_9452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25997847937, 1), (135128801232613253855557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP25997847937
  · exact FacP25.primeP135128801232613253855557

private theorem hprime_9453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1543, 1), (5457837383, 1), (4687080585150543779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1543
  · exact FacP12.primeP5457837383
  · exact FacP22.primeP4687080585150543779

private theorem hprime_9454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (144369529, 1), (1280669442738057822610309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP144369529
  · exact FacP25.primeP1280669442738057822610309

private theorem hprime_9455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (149, 1), (19483, 1), (11607028421, 1), (67389710610041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP1.primeP19483
  · exact FacP13.primeP11607028421
  · exact FacP17.primeP67389710610041

private theorem hprime_9456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (330689, 1), (10621889714435287452250709281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP330689
  · exact FacP27.primeP10621889714435287452250709281

private theorem hprime_9457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2370617063179, 1), (1481655961717344259591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2370617063179
  · exact FacP23.primeP1481655961717344259591

private theorem hprime_9458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (22452929, 1), (8094022297, 1), (6113763134113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP8.primeP22452929
  · exact FacP13.primeP8094022297
  · exact FacP16.primeP6113763134113

private theorem hprime_9459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (383, 1), (2203, 1), (313471, 1), (377129, 1), (75065378054041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP383
  · exact FacP0.primeP2203
  · exact FacP4.primeP313471
  · exact FacP4.primeP377129
  · exact FacP17.primeP75065378054041

private theorem hprime_9460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9317827928891, 1), (376842714807966802049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP9317827928891
  · exact FacP23.primeP376842714807966802049

private theorem hprime_9461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2099, 1), (3259773091, 1), (237465699071710597121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2099
  · exact FacP12.primeP3259773091
  · exact FacP23.primeP237465699071710597121

private theorem hprime_9462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (1951, 1), (2549, 1), (190583, 1), (13182561455828845757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP1951
  · exact FacP0.primeP2549
  · exact FacP4.primeP190583
  · exact FacP22.primeP13182561455828845757

private theorem hprime_9463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (129719, 1), (27064961642416528031612724961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP129719
  · exact FacP28.primeP27064961642416528031612724961

private theorem hprime_9464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (1217, 1), (2035812696474418674685881131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1217
  · exact FacP27.primeP2035812696474418674685881131

private theorem hprime_9465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (355755539, 1), (6481631627, 1), (1002271348987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP355755539
  · exact FacP12.primeP6481631627
  · exact FacP15.primeP1002271348987

private theorem hprime_9466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39133, 1), (555890301277, 1), (161369458773679829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP39133
  · exact FacP15.primeP555890301277
  · exact FacP20.primeP161369458773679829

private theorem hprime_9467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (147853, 1), (23739196298981530784623386863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP147853
  · exact FacP28.primeP23739196298981530784623386863

private theorem hprime_9468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (811, 1), (149232886001580964592178558161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP28.primeP149232886001580964592178558161

private theorem hprime_9469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (581101, 1), (6457414531, 1), (935182821671543089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP581101
  · exact FacP12.primeP6457414531
  · exact FacP21.primeP935182821671543089

private theorem hprime_9470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (10211, 1), (9876331, 1), (53989609, 1), (3174901786127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP10211
  · exact FacP8.primeP9876331
  · exact FacP9.primeP53989609
  · exact FacP16.primeP3174901786127

private theorem hprime_9471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (241, 1), (743, 1), (2879, 1), (158289658057064630016649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP743
  · exact FacP0.primeP2879
  · exact FacP25.primeP158289658057064630016649

private theorem hprime_9472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (841538709563, 1), (50235409337424371441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP15.primeP841538709563
  · exact FacP22.primeP50235409337424371441

private theorem hprime_9473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (751, 1), (26783, 1), (37200509, 1), (43828373, 1), (4651700693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP1.primeP26783
  · exact FacP9.primeP37200509
  · exact FacP9.primeP43828373
  · exact FacP12.primeP4651700693

private theorem hprime_9474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (281, 1), (16087073, 1), (3389310747569047916107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP281
  · exact FacP8.primeP16087073
  · exact FacP24.primeP3389310747569047916107

private theorem hprime_9475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (46747, 1), (749351, 1), (62338511, 1), (94506202153501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP46747
  · exact FacP5.primeP749351
  · exact FacP9.primeP62338511
  · exact FacP17.primeP94506202153501

private theorem hprime_9476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311551, 1), (6999609821, 1), (1608444078974874859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP311551
  · exact FacP12.primeP6999609821
  · exact FacP21.primeP1608444078974874859

private theorem hprime_9477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (743, 1), (741508906561, 1), (909439481986814399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP15.primeP741508906561
  · exact FacP21.primeP909439481986814399

private theorem hprime_9478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (1279, 1), (8282418950281690805033187341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP1279
  · exact FacP27.primeP8282418950281690805033187341

private theorem hprime_9479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (1123, 1), (16173727591667729222709449101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP1123
  · exact FacP27.primeP16173727591667729222709449101

private theorem hprime_9480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (8273, 1), (15823, 1), (923375150868227227804099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8273
  · exact FacP1.primeP15823
  · exact FacP25.primeP923375150868227227804099

private theorem hprime_9481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (6968115631968907285082236823413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP29.primeP6968115631968907285082236823413

private theorem hprime_9482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (82668401, 1), (3261133027008117065706053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP82668401
  · exact FacP25.primeP3261133027008117065706053

private theorem hprime_9483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9380083, 1), (1491866570599, 1), (250413226905067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9380083
  · exact FacP15.primeP1491866570599
  · exact FacP18.primeP250413226905067

private theorem hprime_9484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113038360048612113283759181204819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP113038360048612113283759181204819

private theorem hprime_9485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (601, 1), (2957, 1), (1157785051212345499067429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP601
  · exact FacP0.primeP2957
  · exact FacP25.primeP1157785051212345499067429

private theorem hprime_9486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (15298985897262239679969067170541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP29.primeP15298985897262239679969067170541

private theorem hprime_9487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (2131, 1), (79139, 1), (3606959, 1), (6847760987778859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2131
  · exact FacP3.primeP79139
  · exact FacP7.primeP3606959
  · exact FacP19.primeP6847760987778859

private theorem hprime_9488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (53512935779, 1), (202671235807550815427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP14.primeP53512935779
  · exact FacP23.primeP202671235807550815427

private theorem hprime_9489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31567726469, 1), (110948307493840592959331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP31567726469
  · exact FacP25.primeP110948307493840592959331

private theorem hprime_9490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3502076726051544187939779467963059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3502076726051544187939779467963059

private theorem hprime_9491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (595963, 1), (1559591669, 1), (3767644332084354637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP595963
  · exact FacP11.primeP1559591669
  · exact FacP21.primeP3767644332084354637

private theorem hprime_9492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 2), (60285783177744422945924336539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP28.primeP60285783177744422945924336539

private theorem hprime_9493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5711, 1), (9150458640814519100438972657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP5711
  · exact FacP27.primeP9150458640814519100438972657

private theorem hprime_9494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5289139, 1), (30570653, 1), (106656318124268239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP5289139
  · exact FacP9.primeP30570653
  · exact FacP20.primeP106656318124268239

private theorem hprime_9495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (134181913, 1), (26087953039462816112166943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP134181913
  · exact FacP26.primeP26087953039462816112166943

private theorem hprime_9496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (152190301554264775986547544334143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP152190301554264775986547544334143

private theorem hprime_9497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (145871717, 1), (926518757, 1), (47001567702511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP145871717
  · exact FacP11.primeP926518757
  · exact FacP17.primeP47001567702511

private theorem hprime_9498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8069, 1), (134399063, 1), (3227457384837284149087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8069
  · exact FacP10.primeP134399063
  · exact FacP24.primeP3227457384837284149087

private theorem hprime_9499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (796921, 1), (4391730082704044811501188909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP796921
  · exact FacP27.primeP4391730082704044811501188909

private theorem hprime_9500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (20955406847422674106169709948367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP29.primeP20955406847422674106169709948367

private theorem hprime_9501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6393619, 1), (547278386546981140624240181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6393619
  · exact FacP27.primeP547278386546981140624240181

private theorem hprime_9502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5717, 1), (612031923233790861173464908527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5717
  · exact FacP28.primeP612031923233790861173464908527

private theorem hprime_9503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (678023, 1), (7878571, 1), (654917316107722828723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP678023
  · exact FacP7.primeP7878571
  · exact FacP23.primeP654917316107722828723

private theorem hprime_9504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (61, 1), (167, 1), (25447, 1), (1109167, 1), (229546942376585401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP167
  · exact FacP1.primeP25447
  · exact FacP6.primeP1109167
  · exact FacP20.primeP229546942376585401

private theorem hprime_9505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (149, 1), (191, 1), (411083458504101918497090629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP191
  · exact FacP27.primeP411083458504101918497090629

private theorem hprime_9506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1447, 1), (58217, 1), (5931346479848308845289013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1447
  · exact FacP2.primeP58217
  · exact FacP26.primeP5931346479848308845289013

private theorem hprime_9507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (571, 1), (587, 1), (16843, 1), (36437652877540321694647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP587
  · exact FacP1.primeP16843
  · exact FacP24.primeP36437652877540321694647

private theorem hprime_9508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (6610253614484183145222067913671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP6610253614484183145222067913671

private theorem hprime_9509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (379, 1), (61093316622453527120995512671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP379
  · exact FacP28.primeP61093316622453527120995512671

private theorem hprime_9510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (283969888241681, 1), (12311347799247857489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP283969888241681
  · exact FacP22.primeP12311347799247857489

private theorem hprime_9511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (8783, 1), (3521611688610800655580601971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP8783
  · exact FacP27.primeP3521611688610800655580601971

private theorem hprime_9512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (160967, 1), (95437977283997, 1), (227502164038861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP160967
  · exact FacP17.primeP95437977283997
  · exact FacP18.primeP227502164038861

private theorem hprime_9513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (39823229, 1), (26375903581, 1), (2875597262623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP9.primeP39823229
  · exact FacP13.primeP26375903581
  · exact FacP16.primeP2875597262623

private theorem hprime_9514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (16073, 1), (7013587256245308453597851743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP16073
  · exact FacP27.primeP7013587256245308453597851743

private theorem hprime_9515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2351, 1), (54935310449, 1), (27054347980080495761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2351
  · exact FacP14.primeP54935310449
  · exact FacP22.primeP27054347980080495761

private theorem hprime_9516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (424829, 1), (7923468347, 1), (1037912242692356593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP424829
  · exact FacP12.primeP7923468347
  · exact FacP21.primeP1037912242692356593

private theorem hprime_9517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (6563, 1), (181283, 1), (4337333098886209205573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP0.primeP6563
  · exact FacP4.primeP181283
  · exact FacP24.primeP4337333098886209205573

private theorem hprime_9518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (557, 1), (46723, 1), (56443859411, 1), (330956965849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP557
  · exact FacP2.primeP46723
  · exact FacP14.primeP56443859411
  · exact FacP15.primeP330956965849

private theorem hprime_9519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3492964497537256140698948623187209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3492964497537256140698948623187209

private theorem hprime_9520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (116794309, 1), (610337441960812155855779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP116794309
  · exact FacP25.primeP610337441960812155855779

private theorem hprime_9521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (1901, 1), (9721, 1), (251941, 1), (894079901233066571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP1901
  · exact FacP1.primeP9721
  · exact FacP4.primeP251941
  · exact FacP21.primeP894079901233066571

private theorem hprime_9522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (183807744683873603795235460665931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP183807744683873603795235460665931

private theorem hprime_9523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3491524102473304463242098783252209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3491524102473304463242098783252209

private theorem hprime_9524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (8069, 1), (419429405117, 1), (147362584071244999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8069
  · exact FacP15.primeP419429405117
  · exact FacP20.primeP147362584071244999

private theorem hprime_9525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (870276503, 1), (4011439087917910396965313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP870276503
  · exact FacP25.primeP4011439087917910396965313

private theorem hprime_9526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2237, 1), (1560484584861351657535460545097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2237
  · exact FacP28.primeP1560484584861351657535460545097

private theorem hprime_9527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (278618269, 1), (74132727031617619026619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP278618269
  · exact FacP24.primeP74132727031617619026619

private theorem hprime_9528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (14057, 1), (1666437244255447823152070023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP1.primeP14057
  · exact FacP27.primeP1666437244255447823152070023

private theorem hprime_9529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (476081, 1), (4011004901, 1), (1827713996086434839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP476081
  · exact FacP12.primeP4011004901
  · exact FacP21.primeP1827713996086434839

private theorem hprime_9530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (2203, 1), (2401428187846251813411215579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP2203
  · exact FacP27.primeP2401428187846251813411215579

private theorem hprime_9531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2969, 1), (38693, 1), (72821912689, 1), (13456667030813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP2.primeP38693
  · exact FacP14.primeP72821912689
  · exact FacP17.primeP13456667030813

private theorem hprime_9532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (2095375552703, 1), (1705130826110394119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP16.primeP2095375552703
  · exact FacP21.primeP1705130826110394119

private theorem hprime_9533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5840257, 1), (8917163361379895389384531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP7.primeP5840257
  · exact FacP26.primeP8917163361379895389384531

private theorem hprime_9534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3488747036568480255127824250722389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3488747036568480255127824250722389

private theorem hprime_9535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21534206779, 1), (161990443816291028775871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP21534206779
  · exact FacP25.primeP161990443816291028775871

private theorem hprime_9536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (56809, 1), (61392866708969857743686235851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP56809
  · exact FacP28.primeP61392866708969857743686235851

private theorem hprime_9537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15559, 1), (224150944643503378070029767001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15559
  · exact FacP28.primeP224150944643503378070029767001

private theorem hprime_9538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15737, 1), (12818959, 1), (596115408600735376387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP15737
  · exact FacP8.primeP12818959
  · exact FacP23.primeP596115408600735376387

private theorem hprime_9539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2713, 1), (1433737, 1), (20994669947, 1), (42702716663177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2713
  · exact FacP6.primeP1433737
  · exact FacP13.primeP20994669947
  · exact FacP17.primeP42702716663177

private theorem hprime_9540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (189967, 1), (932846601173, 1), (2810863692288557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP189967
  · exact FacP15.primeP932846601173
  · exact FacP19.primeP2810863692288557

private theorem hprime_9541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (23549, 1), (1343941, 1), (743337509, 1), (9861831379727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23549
  · exact FacP6.primeP1343941
  · exact FacP11.primeP743337509
  · exact FacP16.primeP9861831379727

private theorem hprime_9542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (507821, 1), (8009287462012677051807737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP5.primeP507821
  · exact FacP26.primeP8009287462012677051807737

private theorem hprime_9543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1267193, 1), (2750493206171894950095794723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1267193
  · exact FacP27.primeP2750493206171894950095794723

private theorem hprime_9544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (197, 1), (2657, 1), (10462073952019, 1), (12988987292591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP2657
  · exact FacP16.primeP10462073952019
  · exact FacP16.primeP12988987292591

private theorem hprime_9545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (24371613107, 1), (4931191375217532125803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP13.primeP24371613107
  · exact FacP24.primeP4931191375217532125803

private theorem hprime_9546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (55439546967803, 1), (89672239510172863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP17.primeP55439546967803
  · exact FacP20.primeP89672239510172863

private theorem hprime_9547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (19244117, 1), (159515357, 1), (66776042954083033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP19244117
  · exact FacP10.primeP159515357
  · exact FacP20.primeP66776042954083033

private theorem hprime_9548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (2320291, 1), (10985509, 1), (88939596806560163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP2320291
  · exact FacP8.primeP10985509
  · exact FacP20.primeP88939596806560163

private theorem hprime_9549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (1051, 1), (2447, 1), (157468747237, 1), (20533101752929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP1051
  · exact FacP0.primeP2447
  · exact FacP14.primeP157468747237
  · exact FacP17.primeP20533101752929

private theorem hprime_9550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (131, 1), (5939, 1), (685202879, 1), (284133976438274453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP5939
  · exact FacP11.primeP685202879
  · exact FacP21.primeP284133976438274453

private theorem hprime_9551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1069, 1), (1363295701, 1), (2508273666318376927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP0.primeP1069
  · exact FacP11.primeP1363295701
  · exact FacP21.primeP2508273666318376927

private theorem hprime_9552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (43417914523, 1), (80217762837996922289843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP43417914523
  · exact FacP24.primeP80217762837996922289843

private theorem hprime_9553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (276550159519, 1), (12593683653973828123411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP276550159519
  · exact FacP24.primeP12593683653973828123411

private theorem hprime_9554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (183293670242560865436941401405031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP183293670242560865436941401405031

private theorem hprime_9555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (122597, 1), (79501013, 1), (357296978906761335119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP122597
  · exact FacP9.primeP79501013
  · exact FacP23.primeP357296978906761335119

private theorem hprime_9556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9701693849, 1), (358860260443371520249061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9701693849
  · exact FacP25.primeP358860260443371520249061

private theorem hprime_9557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (128364342274633, 1), (27122025914821414523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP128364342274633
  · exact FacP22.primeP27122025914821414523

private theorem hprime_9558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1396949, 1), (38315177063, 1), (30338635085234857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1396949
  · exact FacP13.primeP38315177063
  · exact FacP20.primeP30338635085234857

private theorem hprime_9559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1860847, 1), (9820068984611, 1), (27213575994331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1860847
  · exact FacP16.primeP9820068984611
  · exact FacP17.primeP27213575994331

private theorem hprime_9560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3480730607942444720733591952008509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3480730607942444720733591952008509

private theorem hprime_9561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (13754691557, 1), (354872505523927266479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP13.primeP13754691557
  · exact FacP23.primeP354872505523927266479

private theorem hprime_9562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (1318666268822821611146693291881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP28.primeP1318666268822821611146693291881

private theorem hprime_9563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3479703527528228747992129277685109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3479703527528228747992129277685109

private theorem hprime_9564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6733, 1), (56891, 1), (1511393830643, 1), (6009904246571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6733
  · exact FacP2.primeP56891
  · exact FacP15.primeP1511393830643
  · exact FacP16.primeP6009904246571

private theorem hprime_9565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (257, 1), (367, 1), (566582531561, 1), (11706601667441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP257
  · exact FacP0.primeP367
  · exact FacP15.primeP566582531561
  · exact FacP16.primeP11706601667441

private theorem hprime_9566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4503071536511491, 1), (772534759114806379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4503071536511491
  · exact FacP21.primeP772534759114806379

private theorem hprime_9567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (353, 1), (515621, 1), (54760891111892819046857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP353
  · exact FacP5.primeP515621
  · exact FacP24.primeP54760891111892819046857

private theorem hprime_9568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (389269, 1), (8935510429483029275862084811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP389269
  · exact FacP27.primeP8935510429483029275862084811

private theorem hprime_9569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5119, 1), (22167125147, 1), (14309510510989753673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5119
  · exact FacP13.primeP22167125147
  · exact FacP22.primeP14309510510989753673

private theorem hprime_9570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2297, 1), (1529009, 1), (990152276579511958189033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2297
  · exact FacP6.primeP1529009
  · exact FacP25.primeP990152276579511958189033

private theorem hprime_9571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (6243075674546044298774364221087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP29.primeP6243075674546044298774364221087

private theorem hprime_9572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3477239152881785700819499967440789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3477239152881785700819499967440789

private theorem hprime_9573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1553, 1), (2238914248378895148862835844253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1553
  · exact FacP28.primeP2238914248378895148862835844253

private theorem hprime_9574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (32533, 1), (8220347140111927602258316621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32533
  · exact FacP27.primeP8220347140111927602258316621

private theorem hprime_9575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3476469214830064266531332305288639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3476469214830064266531332305288639

private theorem hprime_9576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (65589885139888172582528501176603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP65589885139888172582528501176603

private theorem hprime_9577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (6761, 1), (16057160201, 1), (269063037873680051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP6761
  · exact FacP13.primeP16057160201
  · exact FacP21.primeP269063037873680051

private theorem hprime_9578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9181, 1), (54081379892316312444445142717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9181
  · exact FacP28.primeP54081379892316312444445142717

private theorem hprime_9579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (3923, 1), (7591, 1), (202889, 1), (3329238543358865261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP3923
  · exact FacP0.primeP7591
  · exact FacP4.primeP202889
  · exact FacP21.primeP3329238543358865261

private theorem hprime_9580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (419, 1), (31253, 1), (130004620961412857636497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP419
  · exact FacP2.primeP31253
  · exact FacP25.primeP130004620961412857636497

private theorem hprime_9581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (557, 1), (3529, 1), (14207, 1), (2702999401, 1), (233629884947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP557
  · exact FacP0.primeP3529
  · exact FacP1.primeP14207
  · exact FacP12.primeP2702999401
  · exact FacP14.primeP233629884947

private theorem hprime_9582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (104169713, 1), (2565306894144834612306361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP104169713
  · exact FacP25.primeP2565306894144834612306361

private theorem hprime_9583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (467, 1), (78173, 1), (904879, 1), (3392030895881889071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP3.primeP78173
  · exact FacP5.primeP904879
  · exact FacP21.primeP3392030895881889071

private theorem hprime_9584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75111917, 1), (19873144117, 1), (1087692975242581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP75111917
  · exact FacP13.primeP19873144117
  · exact FacP18.primeP1087692975242581

private theorem hprime_9585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (881521651, 1), (1837943745929, 1), (2143630371041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP881521651
  · exact FacP16.primeP1837943745929
  · exact FacP16.primeP2143630371041

private theorem hprime_9586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1187, 1), (1871, 1), (509867, 1), (557377, 1), (781481, 1), (46631873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1187
  · exact FacP0.primeP1871
  · exact FacP5.primeP509867
  · exact FacP5.primeP557377
  · exact FacP5.primeP781481
  · exact FacP9.primeP46631873

private theorem hprime_9587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (5849, 1), (5447300327014232259868270279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP5849
  · exact FacP27.primeP5447300327014232259868270279

private theorem hprime_9588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6930127, 1), (43169815781, 1), (11605884195670757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6930127
  · exact FacP14.primeP43169815781
  · exact FacP19.primeP11605884195670757

private theorem hprime_9589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (270407, 1), (13972038203570646007129933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP4.primeP270407
  · exact FacP26.primeP13972038203570646007129933

private theorem hprime_9590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (10009, 1), (6987707, 1), (530650721, 1), (1051067405587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP10009
  · exact FacP7.primeP6987707
  · exact FacP11.primeP530650721
  · exact FacP15.primeP1051067405587

private theorem hprime_9591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (431, 1), (16553, 1), (19787627, 1), (225601515600757741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP431
  · exact FacP1.primeP16553
  · exact FacP8.primeP19787627
  · exact FacP20.primeP225601515600757741

private theorem hprime_9592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (19051, 1), (3741307, 1), (8866613116632750433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP1.primeP19051
  · exact FacP7.primeP3741307
  · exact FacP22.primeP8866613116632750433

private theorem hprime_9593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (8627, 1), (4603253483, 1), (3013948135495976551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8627
  · exact FacP12.primeP4603253483
  · exact FacP21.primeP3013948135495976551

private theorem hprime_9594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9696766595911, 1), (21054770519710134047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP16.primeP9696766595911
  · exact FacP22.primeP21054770519710134047

private theorem hprime_9595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (632813, 1), (531133820621, 1), (3349252060171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3083
  · exact FacP5.primeP632813
  · exact FacP15.primeP531133820621
  · exact FacP16.primeP3349252060171

private theorem hprime_9596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (10117380462728010507142289846723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP10117380462728010507142289846723

private theorem hprime_9597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (28081, 1), (943292210258462815457347649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP1.primeP28081
  · exact FacP27.primeP943292210258462815457347649

private theorem hprime_9598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (1395593, 1), (6774336390881852740471889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP6.primeP1395593
  · exact FacP26.primeP6774336390881852740471889

private theorem hprime_9599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (2971, 1), (6613879, 1), (179619514115514359437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP2971
  · exact FacP7.primeP6613879
  · exact FacP23.primeP179619514115514359437

def facTablePart_23 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 1853254269199, Q := 1716481777920, lo := 5103816, hi := 10207630, k := 1227387931315, N0 := 39242224102732172290049047108461950285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (165437, 1), (9836343833060449949563846507, 1)], hprime := hprime_9200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753151822983, Q := 2549970259200, lo := 510389, hi := 1020774, k := 18233591709515, N0 := 86605342490651960236972471043979362485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (18143, 1), (7065605633, 1), (459271068378181021, 1)], hprime := hprime_9201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2753011851361, Q := 2549840616960, lo := 510437, hi := 1020870, k := 18230946535165, N0 := 86596536580262842506463371920476236035, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (31, 1), (41, 1), (53, 1), (67957, 1), (139047222840346919871953, 1)], hprime := hprime_9202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752831887847, Q := 2549673934080, lo := 510499, hi := 1020994, k := 18227545596715, N0 := 86585215353335107064447798459952438485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9241, 1), (23251, 1), (7346371, 1), (2274694156102391399, 1)], hprime := hprime_9203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752671920279, Q := 2549525771520, lo := 510554, hi := 1021104, k := 18224522540315, N0 := 86575152661821044569704105575150701285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1693, 1), (302936080221255251075671744309, 1)], hprime := hprime_9204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752651924333, Q := 2549507251200, lo := 510560, hi := 1021118, k := 18224144658265, N0 := 86573894866497928824651080374263533735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 2), (89490066769, 1), (1806975737225586581, 1)], hprime := hprime_9205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752531948657, Q := 2549396129280, lo := 510602, hi := 1021200, k := 18221877365965, N0 := 86566348286434563999352632414268093235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (8501, 1), (2411433067039, 1), (410099016954313, 1)], hprime := hprime_9206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752431968927, Q := 2549303527680, lo := 510636, hi := 1021269, k := 18219987955715, N0 := 86560059720980405941986870506962751485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (211145271361443099710911857415967, 1)], hprime := hprime_9207, heq := rfl },
  { C := 3380195, D := 1824768, P := 1853214277307, Q := 1716444737280, lo := 5106851, hi := 10213699, k := 1226632167215, N0 := 39240530478587378686491742083499851985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (56957, 1), (258887, 1), (32963510143, 1), (478254166921, 1)], hprime := hprime_9208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752132029737, Q := 2549025722880, lo := 510739, hi := 1021476, k := 18214319724965, N0 := 86541195395156000662887465108815046235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (2876320835153, 1), (23540865542099957221, 1)], hprime := hprime_9209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2752072041899, Q := 2548970161920, lo := 510760, hi := 1021517, k := 18213186078815, N0 := 86537422776687972007807202487463802785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6169765803613, 1), (581631624170713185943, 1)], hprime := hprime_9210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751952066223, Q := 2548859040000, lo := 510801, hi := 1021600, k := 18210918786515, N0 := 86529877786448767098386295703039613485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (1187, 1), (5149795742505296751296241631, 1)], hprime := hprime_9211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751712114871, Q := 2548636796160, lo := 510884, hi := 1021765, k := 18206384201915, N0 := 86514788792757766882502955967304425285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1289, 1), (8747, 1), (64305278087, 1), (380628294300983, 1)], hprime := hprime_9212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751512155411, Q := 2548451592960, lo := 510953, hi := 1021903, k := 18202605381415, N0 := 86502215636409850557465285091621869785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (183461666723, 1), (102367303444781540063, 1)], hprime := hprime_9213, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751452167573, Q := 2548396032000, lo := 510974, hi := 1021944, k := 18201471735265, N0 := 86498443867675424616043708271006984735, pe := [(5, 1), (7, 1), (13, 3), (43, 1), (53, 1), (349, 1), (1903102829, 1), (743152915945527727, 1)], hprime := hprime_9214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751272204059, Q := 2548229349120, lo := 511036, hi := 1022068, k := 18198070796815, N0 := 86487129054865851593258214725718924785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (227219, 1), (24747237539, 1), (1023775652397613, 1)], hprime := hprime_9215, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751112236491, Q := 2548081186560, lo := 511091, hi := 1022179, k := 18195047740415, N0 := 86477072064790155693385703987793398785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (590784107, 1), (6069947111558851443311537, 1)], hprime := hprime_9216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751052248653, Q := 2548025625600, lo := 511112, hi := 1022220, k := 18193914094265, N0 := 86473300844270957309163279296685841735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (277, 1), (8242411, 1), (50663949431201060903077, 1)], hprime := hprime_9217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2751032252707, Q := 2548007105280, lo := 511118, hi := 1022234, k := 18193536212215, N0 := 86472043789038398766329109470633566985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (277, 1), (10937, 1), (2148121676074259128480361, 1)], hprime := hprime_9218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750972264869, Q := 2547951544320, lo := 511139, hi := 1022275, k := 18192402566065, N0 := 86468272678162245893546515205427475535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1861, 1), (5849, 1), (146933, 1), (8995543, 1), (249226829618099, 1)], hprime := hprime_9219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750912277031, Q := 2547895983360, lo := 511160, hi := 1022317, k := 18191268919915, N0 := 86464501649518377154343793759647483285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (193, 1), (89293, 1), (1588197680686964882793361, 1)], hprime := hprime_9220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750752309463, Q := 2547747820800, lo := 511215, hi := 1022427, k := 18188245863515, N0 := 86454445975159227391749248132539544485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12941, 1), (277033461550427446390090345379, 1)], hprime := hprime_9221, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750732313517, Q := 2547729300480, lo := 511222, hi := 1022441, k := 18187867981465, N0 := 86453189056980475738214866338864101735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (94427, 1), (3523993157, 1), (633743593145890603, 1)], hprime := hprime_9222, heq := rfl },
  { C := 3380195, D := 1824768, P := 194565150721, Q := 180206315520, lo := 511298, hi := 1022592, k := 1286276228125, N0 := 432528240995611104134952655741410275, pe := [(5, 2), (7, 1), (31, 1), (79728708017624166660820766035283, 1)], hprime := hprime_9223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750312398651, Q := 2547340373760, lo := 511367, hi := 1022731, k := 18179932458415, N0 := 86426795885855317109209584370283016785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (821, 1), (4603, 1), (20981, 1), (362369057, 1), (284141850511, 1)], hprime := hprime_9224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750272406759, Q := 2547303333120, lo := 511381, hi := 1022759, k := 18179176694315, N0 := 86424282460659234470040184880062627285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (241, 1), (782668531629278869626536861821, 1)], hprime := hprime_9225, heq := rfl },
  { C := 3380195, D := 1824768, P := 76962142753, Q := 71282365440, lo := 511382, hi := 1022761, k := 508715459005, N0 := 67676620028512633809198607238307395, pe := [(5, 1), (13, 2), (17, 1), (23, 1), (463, 1), (10304297, 1), (19996297, 1), (2147119700903, 1)], hprime := hprime_9226, heq := rfl },
  { C := 3380195, D := 1824768, P := 2750032455407, Q := 2547081089280, lo := 511464, hi := 1022925, k := 18174642109715, N0 := 86409202676984057215102600920050549485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3833, 1), (934832736335453852878760194583, 1)], hprime := hprime_9227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749972467569, Q := 2547025528320, lo := 511485, hi := 1022966, k := 18173508463565, N0 := 86405432936645973235317886978612778035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (6781, 1), (89501, 1), (37875727, 1), (105106608683429, 1)], hprime := hprime_9228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749912479731, Q := 2546969967360, lo := 511505, hi := 1023008, k := 18172374817415, N0 := 86401663278540173389113045856601105785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (113, 1), (149, 1), (431, 1), (7569985271, 1), (31402290262891, 1)], hprime := hprime_9229, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749832495947, Q := 2546895886080, lo := 511533, hi := 1023063, k := 18170863289215, N0 := 86396637195649326690853059857470585985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439321942154479, 1), (8155050931103493941, 1)], hprime := hprime_9230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749712520271, Q := 2546784764160, lo := 511575, hi := 1023146, k := 18168595996915, N0 := 86389098345420670422062656923528470285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (16747, 1), (12583044522938775336134116141, 1)], hprime := hprime_9231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749472568919, Q := 2546562520320, lo := 511658, hi := 1023312, k := 18164061412315, N0 := 86374021631750767487440324888757429285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (70017683, 1), (51155005971653580672818173, 1)], hprime := hprime_9232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749372589189, Q := 2546469918720, lo := 511692, hi := 1023382, k := 18162172002065, N0 := 86367740056040760784363752632670519535, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (149650834849, 1), (108291126593397841721, 1)], hprime := hprime_9233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749172629729, Q := 2546284715520, lo := 511762, hi := 1023520, k := 18158393181565, N0 := 86355177589889781824709548282380860035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4297, 1), (119052281255999993196035219471, 1)], hprime := hprime_9234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749052654053, Q := 2546173593600, lo := 511803, hi := 1023603, k := 18156125889265, N0 := 86347640548771376494676347375812926735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5185753, 1), (13752755641, 1), (50206697461411493, 1)], hprime := hprime_9235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2749012662161, Q := 2546136552960, lo := 511817, hi := 1023631, k := 18155370125165, N0 := 86345128274827271725625167357557926035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (115198931, 1), (71946943403, 1), (502917342307, 1)], hprime := hprime_9236, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748952674323, Q := 2546080992000, lo := 511838, hi := 1023672, k := 18154236479015, N0 := 86341359932438018016698291346363840985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (67554727882072942947666872451863, 1)], hprime := hprime_9237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748872690539, Q := 2546006910720, lo := 511865, hi := 1023728, k := 18152724950815, N0 := 86336335603835899501475592161656770785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (61, 1), (1019, 1), (261509, 1), (353531, 1), (629929421923871, 1)], hprime := hprime_9238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748752714863, Q := 2545895788800, lo := 511907, hi := 1023811, k := 18150457658515, N0 := 86328799385040335507241119449349829485, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (25463, 1), (122002197371, 1), (8664421492279871, 1)], hprime := hprime_9239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748532759457, Q := 2545692065280, lo := 511983, hi := 1023964, k := 18146300955965, N0 := 86314983838217197794446598211936023235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (24623, 1), (173259078961833974593167337, 1)], hprime := hprime_9240, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748332799997, Q := 2545506862080, lo := 512053, hi := 1024102, k := 18142522135465, N0 := 86302425209572811735186458768197659735, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (83, 1), (12251, 1), (26959, 1), (26183756993, 1), (54790967449, 1)], hprime := hprime_9241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748152836483, Q := 2545340179200, lo := 512115, hi := 1024227, k := 18139121197015, N0 := 86291123224999563550861125053381074985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (86072611, 1), (317352981457744131605179, 1)], hprime := hprime_9242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748112844591, Q := 2545303138560, lo := 512129, hi := 1024255, k := 18138365432915, N0 := 86288611773378300117608673229387066285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3578213218883611864715267394956959, 1)], hprime := hprime_9243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2748052856753, Q := 2545247577600, lo := 512150, hi := 1024297, k := 18137231786765, N0 := 86284844664473308412379889509584469235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (2969, 1), (302933717, 1), (377545271, 1), (48557987099, 1)], hprime := hprime_9244, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747972872969, Q := 2545173496320, lo := 512178, hi := 1024352, k := 18135720258565, N0 := 86279821980516872568754646713399383035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (55501, 1), (238922911, 1), (8198124001, 1), (32911591619, 1)], hprime := hprime_9245, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747912885131, Q := 2545117935360, lo := 512199, hi := 1024394, k := 18134586612415, N0 := 86276055063487210508545566238924350785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5476483, 1), (93326123918393380783495439, 1)], hprime := hprime_9246, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747872893239, Q := 2545080894720, lo := 512212, hi := 1024422, k := 18133830848315, N0 := 86273543831152038098172775266733273285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1061, 1), (37886543137889202494028706771, 1)], hprime := hprime_9247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747812905401, Q := 2545025333760, lo := 512233, hi := 1024464, k := 18132697202165, N0 := 86269777051176182927263482824635073035, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (3041, 1), (3120424212389810797372951537, 1)], hprime := hprime_9248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747752917563, Q := 2544969772800, lo := 512254, hi := 1024505, k := 18131563556015, N0 := 86266010353432611889934063201962971985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (479, 1), (1033, 1), (512927923, 1), (14094843884291543999, 1)], hprime := hprime_9249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747732921617, Q := 2544951252480, lo := 512261, hi := 1024519, k := 18131185673965, N0 := 86264754805791929129397561732055849235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3137, 1), (41959, 1), (120937, 1), (26112991, 1), (8605788488449, 1)], hprime := hprime_9250, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747612945941, Q := 2544840130560, lo := 512303, hi := 1024602, k := 18128918381665, N0 := 86257221711823162211198256157940677535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (26317, 1), (26813, 1), (59905987, 1), (4453511539084693, 1)], hprime := hprime_9251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747552958103, Q := 2544784569600, lo := 512324, hi := 1024644, k := 18127784735515, N0 := 86253455288187204952468412600022240485, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (479, 1), (689639914247, 1), (28720366838446039, 1)], hprime := hprime_9252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747313006751, Q := 2544562325760, lo := 512407, hi := 1024811, k := 18123250150915, N0 := 86238390415966217253347766562609484285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (508694777, 1), (19582207522793927521313, 1)], hprime := hprime_9253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747273014859, Q := 2544525285120, lo := 512421, hi := 1024839, k := 18122494386815, N0 := 86235879731846272400174127719925734785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (87220159228742633013734117232899, 1)], hprime := hprime_9254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2747213027021, Q := 2544469724160, lo := 512442, hi := 1024881, k := 18121360740665, N0 := 86232113774193258565063563472088526535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (167, 1), (123931924931, 1), (230674868409229133, 1)], hprime := hprime_9255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746953079723, Q := 2544228960000, lo := 512532, hi := 1025062, k := 18116448274015, N0 := 86215795574603259712062982089273325985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (37511, 1), (141041, 1), (2312660929, 1), (292202272998941, 1)], hprime := hprime_9256, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746833104047, Q := 2544117838080, lo := 512574, hi := 1025145, k := 18114180981715, N0 := 86208264618673880266940369820236733485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (420331, 1), (190040639, 1), (844399298578409207, 1)], hprime := hprime_9257, heq := rfl },
  { C := 3380195, D := 1824768, P := 135849374669, Q := 125823741120, lo := 512577, hi := 1025151, k := 895862839865, N0 := 210862642430069476279867177521505735, pe := [(5, 1), (7, 1), (23, 1), (1117, 1), (5402027311, 1), (43410402796211568121, 1)], hprime := hprime_9258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746673136479, Q := 2543969675520, lo := 512630, hi := 1025256, k := 18111157925315, N0 := 86198223855768920060162762115728116285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (151, 1), (359, 1), (2417, 1), (30097, 1), (10920982317943840853, 1)], hprime := hprime_9259, heq := rfl },
  { C := 3380195, D := 1824768, P := 57636071809, Q := 53382551040, lo := 512630, hi := 1025256, k := 380043894685, N0 := 37955359105598179582901316235452515, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (5172278123, 1), (17102836568367702497, 1)], hprime := hprime_9260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746553160803, Q := 2543858553600, lo := 512672, hi := 1025340, k := 18108890633015, N0 := 86190693667340859195118962828001782985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (6079, 1), (1604329, 1), (4426799281, 1), (1235614223527, 1)], hprime := hprime_9261, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746533164857, Q := 2543840033280, lo := 512678, hi := 1025354, k := 18108512750965, N0 := 86189438667915403991781613487601988235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5347, 1), (668431028972981522261977993187, 1)], hprime := hprime_9262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746413189181, Q := 2543728911360, lo := 512720, hi := 1025438, k := 18106245458665, N0 := 86181908863238002416777220690530784535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (151, 1), (367, 1), (863, 1), (1217, 1), (6643958249, 1), (81786028451, 1)], hprime := hprime_9263, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746373197289, Q := 2543691870720, lo := 512734, hi := 1025465, k := 18105489694565, N0 := 86179399001440898899402310042108027035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3134917, 1), (162851629262572572630266611, 1)], hprime := hprime_9264, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746233225667, Q := 2543562228480, lo := 512783, hi := 1025563, k := 18102844520215, N0 := 86170614772964031056119677640619722985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (4882789, 1), (40683581, 1), (30960549659106791, 1)], hprime := hprime_9265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746113249991, Q := 2543451106560, lo := 512825, hi := 1025647, k := 18100577227915, N0 := 86163085790609470816914013037809511285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (6796393, 1), (22857443657812031246708281, 1)], hprime := hprime_9266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2746053262153, Q := 2543395545600, lo := 512846, hi := 1025688, k := 18099443581765, N0 := 86159321422780616897680989965543554235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (593, 1), (57220403, 1), (966012842508528887999, 1)], hprime := hprime_9267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2745713331071, Q := 2543080700160, lo := 512964, hi := 1025926, k := 18093019586915, N0 := 86137991558360256100758123589640560285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157, 1), (53819, 1), (1509289, 1), (14741653225311077603, 1)], hprime := hprime_9268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2745533367557, Q := 2542914017280, lo := 513027, hi := 1026051, k := 18089618648465, N0 := 86126700346216229415396129219642970735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (131, 1), (29147, 1), (19089269358669536284922773, 1)], hprime := hprime_9269, heq := rfl },
  { C := 3380195, D := 1824768, P := 2745353404043, Q := 2542747334400, lo := 513090, hi := 1026177, k := 18086217710015, N0 := 86115409874162759932252990224480273985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (983, 1), (780348886631, 1), (8935390776949283, 1)], hprime := hprime_9270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2745273420259, Q := 2542673253120, lo := 513118, hi := 1026233, k := 18084706181815, N0 := 86110392124143372103420116593861139785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (7001, 1), (302959, 1), (4018003784022700597079, 1)], hprime := hprime_9271, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852894342171, Q := 1716148412160, lo := 5131261, hi := 10262520, k := 1220586054415, N0 := 39226982801145575995311266994620652785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (31812041, 1), (2691240466122957092716321, 1)], hprime := hprime_9272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2745233428367, Q := 2542636212480, lo := 513132, hi := 1026261, k := 18083950417715, N0 := 86107883303955200944723594991502305485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (46722828392509, 1), (2635290668844325799, 1)], hprime := hprime_9273, heq := rfl },
  { C := 3380195, D := 1824768, P := 2744733529717, Q := 2542173204480, lo := 513307, hi := 1026610, k := 18074503366465, N0 := 86076526135313716470262305690495596735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (378949, 1), (11420363, 1), (35859890205998355989, 1)], hprime := hprime_9274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2744613554041, Q := 2542062082560, lo := 513349, hi := 1026694, k := 18072236074165, N0 := 86069001264573362910050282058990345035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (281, 1), (10889, 1), (51787, 1), (21720292521531583879, 1)], hprime := hprime_9275, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852854350279, Q := 1716111371520, lo := 5134330, hi := 10268656, k := 1219830290315, N0 := 39225289505929918926073453247362951285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (167, 1), (1069427, 1), (293798505156909221555221, 1)], hprime := hprime_9276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2744333610797, Q := 2541802798080, lo := 513446, hi := 1026890, k := 18066945725465, N0 := 86051444512014735569686915220995189735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (10849376470943, 1), (365852837481622177, 1)], hprime := hprime_9277, heq := rfl },
  { C := 3380195, D := 1824768, P := 2744153647283, Q := 2541636115200, lo := 513509, hi := 1027016, k := 18063544787015, N0 := 86040158973898314101336145391398444985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (113, 1), (347, 1), (3332245421, 1), (306816727271360821, 1)], hprime := hprime_9278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2744013675661, Q := 2541506472960, lo := 513558, hi := 1027114, k := 18060899612665, N0 := 86031381844808643123782533067030038535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8443, 1), (24851, 1), (100621, 1), (681803147, 1), (247845674099, 1)], hprime := hprime_9279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743973683769, Q := 2541469432320, lo := 513572, hi := 1027142, k := 18060143848565, N0 := 86028874175872449835204230936636593035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (99989, 1), (35678348908602815824650199781, 1)], hprime := hprime_9280, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743953687823, Q := 2541450912000, lo := 513580, hi := 1027156, k := 18059765966515, N0 := 86027620355109733879845058674677553485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (452831, 1), (52872302666473735228513181, 1)], hprime := hprime_9281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743853708093, Q := 2541358310400, lo := 513615, hi := 1027226, k := 18057876556265, N0 := 86021351388349960992348985397259187735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5333, 1), (40620451, 1), (156254909, 1), (15054660280441, 1)], hprime := hprime_9282, heq := rfl },
  { C := 3380195, D := 1824768, P := 194528120669, Q := 180172016640, lo := 513677, hi := 1027350, k := 1280075528585, N0 := 432363613362878635988182357691434615, pe := [(5, 1), (7, 1), (17, 1), (726661535063661573089382113767117, 1)], hprime := hprime_9283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743673744579, Q := 2541191627520, lo := 513678, hi := 1027352, k := 18054475617815, N0 := 86010067823808358729915163233888823785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (284326468859, 1), (19569814223870784361, 1)], hprime := hprime_9284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743473785119, Q := 2541006424320, lo := 513748, hi := 1027492, k := 18050696797315, N0 := 85997531397880688737220685035197244285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3566142707770296028912323658934159, 1)], hprime := hprime_9285, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743053870253, Q := 2540617497600, lo := 513895, hi := 1027787, k := 18042761274265, N0 := 85971207877500191250367681120522181735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (15437711, 1), (265784037523, 1), (349083293417, 1)], hprime := hprime_9286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2743013878361, Q := 2540580456960, lo := 513909, hi := 1027815, k := 18042005510165, N0 := 85968701085708362053308022397340461035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (54262073, 1), (209360527, 1), (44829497885007497, 1)], hprime := hprime_9287, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742933894577, Q := 2540506375680, lo := 513937, hi := 1027871, k := 18040493981965, N0 := 85963687611767749170628535376878485235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1176049241, 1), (28328167872369190121147, 1)], hprime := hprime_9288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742773927009, Q := 2540358213120, lo := 513993, hi := 1027983, k := 18037470925565, N0 := 85953661102458705451028883039560396035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2696707903, 1), (4970181737, 1), (4359544362179, 1)], hprime := hprime_9289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742453991873, Q := 2540061888000, lo := 514106, hi := 1028208, k := 18031424812765, N0 := 85933609838129346194866865179347667235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (11087, 1), (12893, 1), (3561309508468857421471997, 1)], hprime := hprime_9290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742274028359, Q := 2539895205120, lo := 514169, hi := 1028335, k := 18028023874315, N0 := 85922332029847633283024140375804247285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26107, 1), (34757, 1), (215767, 1), (331099, 1), (6745391, 1), (8148347, 1)], hprime := hprime_9291, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742214040521, Q := 2539839644160, lo := 514190, hi := 1028377, k := 18026890228165, N0 := 85918572924884963912902977746808639035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (17431, 1), (286520929, 1), (1429619915572997909, 1)], hprime := hprime_9292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742154052683, Q := 2539784083200, lo := 514211, hi := 1028419, k := 18025756582015, N0 := 85914813902154578676361687937239129985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (15557696862315411628661008058591, 1)], hprime := hprime_9293, heq := rfl },
  { C := 3380195, D := 1824768, P := 2742034077007, Q := 2539672961280, lo := 514253, hi := 1028503, k := 18023489289715, N0 := 85907296103390660604018726776378409485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1123, 1), (3009407, 1), (28634909, 1), (48688403, 1), (108009691, 1)], hprime := hprime_9294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741874109439, Q := 2539524798720, lo := 514309, hi := 1028616, k := 18020466233315, N0 := 85897272883372982227613987216104288285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (3709, 1), (1025393, 1), (187966447, 1), (74368632013943, 1)], hprime := hprime_9295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741814121601, Q := 2539469237760, lo := 514331, hi := 1028658, k := 18019332587165, N0 := 85893514326625540414691976716616008035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1552811495461, 1), (2293793768147638060669, 1)], hprime := hprime_9296, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741674149979, Q := 2539339595520, lo := 514380, hi := 1028757, k := 18016687412815, N0 := 85884744680673725592906790960022628785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (35393, 1), (48463, 1), (62440810291, 1), (211803391123, 1)], hprime := hprime_9297, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741574170249, Q := 2539246993920, lo := 514415, hi := 1028827, k := 18014798002565, N0 := 85878480921958614498802662912923879035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (307, 1), (397, 1), (2247630169571031007450638667, 1)], hprime := hprime_9298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741454194573, Q := 2539135872000, lo := 514457, hi := 1028911, k := 18012530710265, N0 := 85870964713018856342337242927634409735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17839287360469, 1), (199609668975732463081, 1)], hprime := hprime_9299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741434198627, Q := 2539117351680, lo := 514464, hi := 1028926, k := 18012152828215, N0 := 85869712043508118257096290137640758985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (159599743, 1), (769347513844207510709137, 1)], hprime := hprime_9300, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741314222951, Q := 2539006229760, lo := 514507, hi := 1029010, k := 18009885535915, N0 := 85862196218319019390670276643006419285, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (859, 1), (46301, 1), (1544423, 1), (342987447781479623, 1)], hprime := hprime_9301, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852714378657, Q := 1715981729280, lo := 5145099, hi := 10290195, k := 1217185115965, N0 := 39219363260488113651270659999952343235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (134681, 1), (65511575299, 1), (2071089612948779, 1)], hprime := hprime_9302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741214243221, Q := 2538913628160, lo := 514542, hi := 1029080, k := 18007996125665, N0 := 85855933281926749632364876790168661535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (209427701288987205016074634509077, 1)], hprime := hprime_9303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741154255383, Q := 2538858067200, lo := 514563, hi := 1029123, k := 18006862479515, N0 := 85852175629734433288821467304367472485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (132439, 1), (4838333637041, 1), (292414384388219, 1)], hprime := hprime_9304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2741074271599, Q := 2538783985920, lo := 514591, hi := 1029179, k := 18005350951315, N0 := 85847165554728231260776723486850930285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (375451, 1), (9481682941580791561010826509, 1)], hprime := hprime_9305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740914304031, Q := 2538635823360, lo := 514647, hi := 1029292, k := 18002327894915, N0 := 85837145843288009250446557555423708285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4607956332268847, 1), (110352355434805271, 1)], hprime := hprime_9306, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740834320247, Q := 2538561742080, lo := 514676, hi := 1029348, k := 18000816366715, N0 := 85832136206853989268161135441513028485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15121, 1), (61297, 1), (3840103431260595631164647, 1)], hprime := hprime_9307, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740674352679, Q := 2538413579520, lo := 514732, hi := 1029461, k := 17997793310315, N0 := 85822117372558131349349612917297531285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2549, 1), (17681, 1), (109576371329, 1), (720640033570859, 1)], hprime := hprime_9308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740654356733, Q := 2538395059200, lo := 514739, hi := 1029475, k := 17997415428265, N0 := 85820865059387291176288109011483643735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (94727742337, 1), (37568896146519027822797, 1)], hprime := hprime_9309, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740614364841, Q := 2538358018560, lo := 514753, hi := 1029503, k := 17996659664165, N0 := 85818360460456372208025058806331235035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1363975663, 1), (84163663571401841921353, 1)], hprime := hprime_9310, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740474393219, Q := 2538228376320, lo := 514803, hi := 1029602, k := 17994014489815, N0 := 85809594652011150286633937956289151785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (4679, 1), (5689, 1), (748883, 1), (3367982014401641011, 1)], hprime := hprime_9311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740374413489, Q := 2538135774720, lo := 514838, hi := 1029673, k := 17992125079565, N0 := 85803333634372176978525570556727042035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (402361, 1), (58563101517079770945948319, 1)], hprime := hprime_9312, heq := rfl },
  { C := 3380195, D := 1824768, P := 194509605643, Q := 180154867200, lo := 514875, hi := 1029747, k := 1276975178815, N0 := 432281311297515237989993865996213185, pe := [(5, 1), (7, 2), (157, 1), (20173, 1), (3513739, 1), (2407230037, 1), (65863247731, 1)], hprime := hprime_9313, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740254437813, Q := 2538024652800, lo := 514880, hi := 1029757, k := 17989857787265, N0 := 85795820714723784165255063348481540735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193327, 1), (79872530417, 1), (230403414892634171, 1)], hprime := hprime_9314, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740134462137, Q := 2537913530880, lo := 514923, hi := 1029842, k := 17987590494965, N0 := 85788308124004527886304047417940436235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (359, 1), (6029, 1), (812167, 1), (70476053, 1), (1248493700863, 1)], hprime := hprime_9315, heq := rfl },
  { C := 3380195, D := 1824768, P := 2740054478353, Q := 2537839449600, lo := 514951, hi := 1029899, k := 17986078966765, N0 := 85783299912930099552736420840748809235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (191, 1), (241687, 1), (24510200101, 1), (28843998840313, 1)], hprime := hprime_9316, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852654390819, Q := 1715926168320, lo := 5149729, hi := 10299454, k := 1216051469815, N0 := 39216823578066861137083536640581771785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (594242227, 1), (402444911789, 1), (971442629779, 1)], hprime := hprime_9317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739774535109, Q := 2537580165120, lo := 515050, hi := 1030096, k := 17980788618065, N0 := 85765772325421578255367947292543503535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (14957, 1), (22248449191, 1), (3225975485130239, 1)], hprime := hprime_9318, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739634563487, Q := 2537450522880, lo := 515099, hi := 1030195, k := 17978143443715, N0 := 85757009203230971364252671877087327485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (3079, 1), (3821, 1), (185021, 1), (84683483, 1), (8985533201, 1)], hprime := hprime_9319, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739514587811, Q := 2537339400960, lo := 515142, hi := 1030280, k := 17975876151415, N0 := 85749498311978920512619027548018939785, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (109, 1), (569, 1), (9433, 1), (15838717, 1), (3224695877012381, 1)], hprime := hprime_9320, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739414608081, Q := 2537246799360, lo := 515177, hi := 1030351, k := 17973986741165, N0 := 85743239487200857433307268666486142035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 2), (1367, 1), (1141299906453246442636089313, 1)], hprime := hprime_9321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739234644567, Q := 2537080116480, lo := 515241, hi := 1030478, k := 17970585802715, N0 := 85731974178226332825605212415709800485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (593, 1), (6091, 1), (10816104462047538336427583, 1)], hprime := hprime_9322, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739154660783, Q := 2537006035200, lo := 515269, hi := 1030535, k := 17969074274515, N0 := 85726967611797587163635042227040157485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8494699, 1), (119687279, 1), (3496505430768356659, 1)], hprime := hprime_9323, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852614398927, Q := 1715889127680, lo := 5152820, hi := 10305637, k := 1215295705715, N0 := 39215130502137295090725383745127001485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9216611, 1), (176439224591537695072082549, 1)], hprime := hprime_9324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2739114668891, Q := 2536968994560, lo := 515283, hi := 1030563, k := 17968318510415, N0 := 85724464383404737088369872345656068785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (68239, 1), (148345867, 1), (198509628260961047, 1)], hprime := hprime_9325, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738874717539, Q := 2536746750720, lo := 515368, hi := 1030733, k := 17963783925815, N0 := 85709445780548955216857666038661795785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (187062967536145782199019317608961, 1)], hprime := hprime_9326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738854721593, Q := 2536728230400, lo := 515375, hi := 1030747, k := 17963406043765, N0 := 85708194289700956379594890327108900235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (122556706427822082949652012736541, 1)], hprime := hprime_9327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738734745917, Q := 2536617108480, lo := 515417, hi := 1030832, k := 17961138751465, N0 := 85700685536488293001037939303119091735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16073, 1), (221105774509048921379551069093, 1)], hprime := hprime_9328, heq := rfl },
  { C := 3380195, D := 1824768, P := 1323887371, Q := 1226184960, lo := 515426, hi := 1030849, k := 8682161215, N0 := 20025641227211117218335864961985, pe := [(5, 1), (7, 1), (13, 2), (461, 1), (61153, 1), (126461, 1), (949634268019243, 1)], hprime := hprime_9329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738634766187, Q := 2536524506880, lo := 515453, hi := 1030903, k := 17959249341215, N0 := 85694428493409719482623424842485109985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3553573646834323843359876626269339, 1)], hprime := hprime_9330, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738574778349, Q := 2536468945920, lo := 515474, hi := 1030945, k := 17958115695065, N0 := 85690674377205620883014546592006186535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3553417971271226244371326833589309, 1)], hprime := hprime_9331, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738454802673, Q := 2536357824000, lo := 515517, hi := 1031030, k := 17955848402765, N0 := 85683166391494276084536408549326637235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (273315894644234441010339586115653, 1)], hprime := hprime_9332, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738434806727, Q := 2536339303680, lo := 515524, hi := 1031044, k := 17955470520715, N0 := 85681915092521606892293336083101306485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6233267, 1), (1284798943079, 1), (443660738570123, 1)], hprime := hprime_9333, heq := rfl },
  { C := 3380195, D := 1824768, P := 61324017463, Q := 56798327040, lo := 515559, hi := 1031115, k := 402063908155, N0 := 42968040594707860562627213485122245, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (31, 1), (137, 1), (1224354721973, 1), (34331198072161, 1)], hprime := hprime_9334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738254843213, Q := 2536172620800, lo := 515587, hi := 1031172, k := 17952069582265, N0 := 85670653812929004830005047984203825735, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (449, 1), (27568718400103811290883753603, 1)], hprime := hprime_9335, heq := rfl },
  { C := 3380195, D := 1824768, P := 2738014891861, Q := 2535950376960, lo := 515673, hi := 1031342, k := 17947534997665, N0 := 85655639924724179950405549990972573535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (465281, 1), (5895335280799, 1), (1294925759063611, 1)], hprime := hprime_9336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2737714952671, Q := 2535672572160, lo := 515779, hi := 1031555, k := 17941866766915, N0 := 85636874414694541856453315936520740285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (2677183, 1), (4280533, 1), (57760529, 1), (15919761997, 1)], hprime := hprime_9337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2737654964833, Q := 2535617011200, lo := 515800, hi := 1031597, k := 17940733120765, N0 := 85633121559385466638402487583908671235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (586801561, 1), (444428637511, 1), (13616365894559, 1)], hprime := hprime_9338, heq := rfl },
  { C := 3380195, D := 1824768, P := 2737475001319, Q := 2535450328320, lo := 515864, hi := 1031725, k := 17937332182315, N0 := 85621863486851945785729239442629059285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (30313, 1), (1244591, 1), (5535959603377912483169, 1)], hprime := hprime_9339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2737415013481, Q := 2535394767360, lo := 515885, hi := 1031768, k := 17936198536165, N0 := 85618110960472007101997902367721387035, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (1657, 1), (70541144911, 1), (10767385855637027, 1)], hprime := hprime_9340, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852534415143, Q := 1715815046400, lo := 5159014, hi := 10318025, k := 1213784177515, N0 := 39211744459921208509448908380118926485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (556517671, 1), (7709225131892929417571, 1)], hprime := hprime_9341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2737315033751, Q := 2535302165760, lo := 515921, hi := 1031839, k := 17934309125915, N0 := 85611856932577185148178724619377709285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (122971, 1), (65762668235027162164707811, 1)], hprime := hprime_9342, heq := rfl },
  { C := 3380195, D := 1824768, P := 2737175062129, Q := 2535172523520, lo := 515971, hi := 1031938, k := 17931663951565, N0 := 85603101677275093702871282262351690035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (50647, 1), (1046101214324935564381952141, 1)], hprime := hprime_9343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2736835131047, Q := 2534857678080, lo := 516091, hi := 1032180, k := 17925239956715, N0 := 85581840778330359601601753778470558485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (983, 1), (71972748779, 1), (1166552514837153289, 1)], hprime := hprime_9344, heq := rfl },
  { C := 3380195, D := 1824768, P := 2736715155371, Q := 2534746556160, lo := 516134, hi := 1032265, k := 17922972664415, N0 := 85574337562091494550756239262504762785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (83, 1), (2579, 1), (113759, 1), (2974027632702948684557, 1)], hprime := hprime_9345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2736635171587, Q := 2534672474880, lo := 516163, hi := 1032322, k := 17921461136215, N0 := 85569335600670660369258946961696674985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1831, 1), (671015591, 1), (222160367924798928943, 1)], hprime := hprime_9346, heq := rfl },
  { C := 3380195, D := 1824768, P := 2736535191857, Q := 2534579873280, lo := 516198, hi := 1032393, k := 17919571725965, N0 := 85563083354475327976337013634251813235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (122349207968248876398774569604341, 1)], hprime := hprime_9347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2736415216181, Q := 2534468751360, lo := 516241, hi := 1032479, k := 17917304433665, N0 := 85555580960559304261290227312547009535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (977299, 1), (3630225675114184233387254791, 1)], hprime := hprime_9348, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735975305369, Q := 2534061304320, lo := 516397, hi := 1032792, k := 17908991028565, N0 := 85528074997038718766407658397767013035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (601, 1), (213467, 1), (3882913, 1), (165573220788384553, 1)], hprime := hprime_9349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735875325639, Q := 2533968702720, lo := 516433, hi := 1032863, k := 17907101618315, N0 := 85521824258435262155783393426467303285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3989, 1), (1476928890667, 1), (85993975664279399, 1)], hprime := hprime_9350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735855329693, Q := 2533950182400, lo := 516440, hi := 1032877, k := 17906723736265, N0 := 85520574138125332211518498038682727735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (197, 1), (154406959849007, 1), (8968233165171107, 1)], hprime := hprime_9351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735735354017, Q := 2533839060480, lo := 516483, hi := 1032963, k := 17904456443965, N0 := 85513073608141082190948828957302839235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (45823, 1), (1579303695461171993621323007, 1)], hprime := hprime_9352, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735615378341, Q := 2533727938560, lo := 516526, hi := 1033048, k := 17902189151665, N0 := 85505573407085968704698651153627347535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (4519, 1), (8878033, 1), (9410501, 1), (12639983360369, 1)], hprime := hprime_9353, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735575386449, Q := 2533690897920, lo := 516540, hi := 1033077, k := 17901433387565, N0 := 85503073413162961216908478836336494035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8221, 1), (51859, 1), (8316597307376169911986231, 1)], hprime := hprime_9354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735455410773, Q := 2533579776000, lo := 516583, hi := 1033162, k := 17899166095265, N0 := 85495573650680029776417622736266864735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (61, 1), (3391, 1), (1085600119801, 1), (118707242325283, 1)], hprime := hprime_9355, heq := rfl },
  { C := 3380195, D := 1824768, P := 2735135475637, Q := 2533283450880, lo := 516697, hi := 1033391, k := 17893119982465, N0 := 85475575892156880102892852715969348735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3544498274607376326058173448723589, 1)], hprime := hprime_9356, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734955512123, Q := 2533116768000, lo := 516761, hi := 1033519, k := 17889719044015, N0 := 85464328180891160081283579822378235985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9715222921, 1), (364791614532945991781459, 1)], hprime := hprime_9357, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734715560771, Q := 2532894524160, lo := 516847, hi := 1033690, k := 17885184459415, N0 := 85449332383788844589256102102888807785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49141261932559, 1), (72106614082432193501, 1)], hprime := hprime_9358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734655572933, Q := 2532838963200, lo := 516868, hi := 1033733, k := 17884050813265, N0 := 85445583640093976050198914721581698735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (22973, 1), (62682869, 1), (70625833, 1), (20505898991, 1)], hprime := hprime_9359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734615581041, Q := 2532801922560, lo := 516882, hi := 1033762, k := 17883295049165, N0 := 85443084523315332653927385811502570035, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (83, 1), (487, 1), (32411, 1), (707869, 1), (23730746382169571, 1)], hprime := hprime_9360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734475609419, Q := 2532672280320, lo := 516932, hi := 1033862, k := 17880649874815, N0 := 85434337902403075234506589494216966785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (3651133, 1), (14062834507, 1), (339898019957263, 1)], hprime := hprime_9361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734175670229, Q := 2532394475520, lo := 517040, hi := 1034076, k := 17874981644065, N0 := 85415596650897256546616837170464397535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3847786003, 1), (16868206913, 1), (54572026648231, 1)], hprime := hprime_9362, heq := rfl },
  { C := 3380195, D := 1824768, P := 2734015702661, Q := 2532246312960, lo := 517097, hi := 1034191, k := 17871958587665, N0 := 85405602157357502167447669196374263535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2278823, 1), (85510952537, 1), (18174679223636059, 1)], hprime := hprime_9363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2733775751309, Q := 2532024069120, lo := 517183, hi := 1034362, k := 17867424003065, N0 := 85390611513478325713092221494253718535, pe := [(5, 1), (7, 4), (13, 2), (53, 1), (592087, 1), (240980171, 1), (5565684079259363, 1)], hprime := hprime_9364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2733115885091, Q := 2531412898560, lo := 517419, hi := 1034835, k := 17854953895415, N0 := 85349394026974031483954247916075403785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1153, 1), (215297, 1), (14257582397945474716770899, 1)], hprime := hprime_9365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2733035901307, Q := 2531338817280, lo := 517448, hi := 1034892, k := 17853442367215, N0 := 85344398644135927988846781169355251985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3539058620946959485334720347060139, 1)], hprime := hprime_9366, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732935921577, Q := 2531246215680, lo := 517483, hi := 1034964, k := 17851552956965, N0 := 85338154621169008953912129784520310235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (1069, 1), (15287, 1), (128363316002158232494349, 1)], hprime := hprime_9367, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732675974279, Q := 2531005451520, lo := 517577, hi := 1035150, k := 17846640490315, N0 := 85321921230474713199620382836488751285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (8209110274528009705969066709689, 1)], hprime := hprime_9368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732575994549, Q := 2530912849920, lo := 517613, hi := 1035222, k := 17844751080065, N0 := 85315678029830635500484459645914801535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (50549, 1), (534266220334249889118006811, 1)], hprime := hprime_9369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732555998603, Q := 2530894329600, lo := 517620, hi := 1035236, k := 17844373198015, N0 := 85314429417112581338517232614275377985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (16651, 1), (574163, 1), (316872923, 1), (37671496874831, 1)], hprime := hprime_9370, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732336043197, Q := 2530690606080, lo := 517699, hi := 1035394, k := 17840216495465, N0 := 85300695280250735869796802608699779735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (12953695419023, 1), (432755169372153653, 1)], hprime := hprime_9371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732276055359, Q := 2530635045120, lo := 517720, hi := 1035437, k := 17839082849315, N0 := 85296949798436471296074570397961272285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (136382412497, 1), (84479141331122130821, 1)], hprime := hprime_9372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732256059413, Q := 2530616524800, lo := 517727, hi := 1035452, k := 17838704967265, N0 := 85295701322772224023407131398698680735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1806885373, 1), (12468368335139401081949, 1)], hprime := hprime_9373, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732156079683, Q := 2530523923200, lo := 517763, hi := 1035523, k := 17836815557015, N0 := 85289459081504794549369724434762554985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (169567, 1), (719231598420545355420973073, 1)], hprime := hprime_9374, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852294463791, Q := 1715592802560, lo := 5177689, hi := 10355375, k := 1209249592915, N0 := 39201587210417312857138125692306426285, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (67, 1), (131, 1), (503917071421, 1), (1663102213518287, 1)], hprime := hprime_9375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2732136083737, Q := 2530505402880, lo := 517770, hi := 1035538, k := 17836437674965, N0 := 85288210660662070032422200648450696235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (1117, 1), (22751793541, 1), (350543903776961021, 1)], hprime := hprime_9376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2731976116169, Q := 2530357240320, lo := 517828, hi := 1035653, k := 17833414618565, N0 := 85278223622849410431161501635660223035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30355487, 1), (116496713672043801238048007, 1)], hprime := hprime_9377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2731776156709, Q := 2530172037120, lo := 517900, hi := 1035796, k := 17829635798065, N0 := 85265740647906427265384356063933123535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1241813, 1), (151875937, 1), (18747446817674618689, 1)], hprime := hprime_9378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2731376237789, Q := 2529801630720, lo := 518043, hi := 1036084, k := 17822078157065, N0 := 85240777439096598719825825568015564535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3534761660339896276998790195646509, 1)], hprime := hprime_9379, heq := rfl },
  { C := 3380195, D := 1824768, P := 2731316249951, Q := 2529746069760, lo := 518065, hi := 1036127, k := 17820944510915, N0 := 85237033272998880283381558468094644285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (151, 1), (1367, 1), (386377031, 1), (49297466961272483, 1)], hprime := hprime_9380, heq := rfl },
  { C := 3380195, D := 1824768, P := 2731256262113, Q := 2529690508800, lo := 518087, hi := 1036170, k := 17819810864765, N0 := 85233289189133445980517164187599823235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (583189, 1), (865794092688171098900520043, 1)], hprime := hprime_9381, heq := rfl },
  { C := 3380195, D := 1824768, P := 2731016310761, Q := 2529468264960, lo := 518173, hi := 1036343, k := 17815276280165, N0 := 85218313675994550104858315259881531035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (39924346927, 1), (5206656509382745138151, 1)], hprime := hprime_9382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730936326977, Q := 2529394183680, lo := 518202, hi := 1036400, k := 17813764751965, N0 := 85213322130663039510144913419712675235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 2), (2221, 1), (3544488510793, 1), (368225952022127, 1)], hprime := hprime_9383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730756363463, Q := 2529227500800, lo := 518267, hi := 1036530, k := 17810363813515, N0 := 85202091688176987540308932605602394485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (76519, 1), (130803389901688649145508177, 1)], hprime := hprime_9384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730716371571, Q := 2529190460160, lo := 518281, hi := 1036559, k := 17809608049415, N0 := 85199596134797323265831892537320897785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (343507397, 1), (1116169699, 1), (18319598991451, 1)], hprime := hprime_9385, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730576399949, Q := 2529060817920, lo := 518331, hi := 1036660, k := 17806962875065, N0 := 85190861985781492772691807166327006535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1297, 1), (8353, 1), (38261863, 1), (139709951369189543, 1)], hprime := hprime_9386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730516412111, Q := 2529005256960, lo := 518353, hi := 1036703, k := 17805829228915, N0 := 85187118916114229450645844325420742285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (167, 1), (349, 1), (2604391, 1), (1224855845523294042937, 1)], hprime := hprime_9387, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730276460759, Q := 2528783013120, lo := 518439, hi := 1036876, k := 17801294644315, N0 := 85172147459768017498260721156056677285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (257, 1), (347, 1), (1852373, 1), (12816577, 1), (1049840548109, 1)], hprime := hprime_9388, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730176481029, Q := 2528690411520, lo := 518476, hi := 1036948, k := 17799405234065, N0 := 85165909741276215371116319260556007535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3531657049192461761190807350634709, 1)], hprime := hprime_9389, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730116493191, Q := 2528634850560, lo := 518497, hi := 1036991, k := 17798271587915, N0 := 85162167219824179606269508549157071285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (200351, 1), (836239, 1), (2574203, 1), (17417363, 1), (470123879, 1)], hprime := hprime_9390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730056505353, Q := 2528579289600, lo := 518519, hi := 1037035, k := 17797137941765, N0 := 85158424780604427975002570657184234235, pe := [(5, 1), (7, 1), (13, 1), (41, 3), (53, 1), (247991, 1), (671903, 1), (307500823386925433, 1)], hprime := hprime_9391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2730036509407, Q := 2528560769280, lo := 518526, hi := 1037049, k := 17796760059715, N0 := 85157177319138351683153563097510199485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19993, 1), (71209, 1), (22840656071, 1), (108595683731257, 1)], hprime := hprime_9392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729916533731, Q := 2528449647360, lo := 518569, hi := 1037136, k := 17794492767415, N0 := 85149692742217223577079220984793555785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (39673983856482269451890972323531, 1)], hprime := hprime_9393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729876541839, Q := 2528412606720, lo := 518584, hi := 1037164, k := 17793737003315, N0 := 85147197956338877882680993897822318285, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (2312411633923, 1), (2216147829116109797, 1)], hprime := hprime_9394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729736570217, Q := 2528282964480, lo := 518634, hi := 1037265, k := 17791091828965, N0 := 85138466493577662419816753961414334235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3187, 1), (1754929637, 1), (631243305535663403431, 1)], hprime := hprime_9395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729456626973, Q := 2528023680000, lo := 518735, hi := 1037468, k := 17785801480265, N0 := 85121004911182539009226196805891319735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (12239, 1), (97379, 1), (95538086093535759967999, 1)], hprime := hprime_9396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729436631027, Q := 2528005159680, lo := 518742, hi := 1037482, k := 17785423598215, N0 := 85119757723824076495976765310970948985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9730529, 1), (87887843, 1), (589630330348930391, 1)], hprime := hprime_9397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729336651297, Q := 2527912558080, lo := 518779, hi := 1037554, k := 17783534187965, N0 := 85113521924085570819029395868745927235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (275841804264563, 1), (12795321732979286603, 1)], hprime := hprime_9398, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729276663459, Q := 2527856997120, lo := 518800, hi := 1037598, k := 17782400541815, N0 := 85109780553885512924300804629312379785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (449, 1), (2236921, 1), (1270375181, 1), (12185331796733, 1)], hprime := hprime_9399, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729256667513, Q := 2527838476800, lo := 518807, hi := 1037612, k := 17782022659765, N0 := 85108533448759334544631245953818108235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (6081775271201281, 1), (20010478529287261, 1)], hprime := hprime_9400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729156687783, Q := 2527745875200, lo := 518844, hi := 1037684, k := 17780133249515, N0 := 85102298060182249535583240608723582485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (733, 1), (863, 1), (7311638536312016680403207, 1)], hprime := hprime_9401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2729036712107, Q := 2527634753280, lo := 518887, hi := 1037771, k := 17777865957215, N0 := 85094815895408122681185167865839181985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12479, 1), (606312750539, 1), (466379390644328719, 1)], hprime := hprime_9402, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728776764809, Q := 2527393989120, lo := 518981, hi := 1037959, k := 17772953490565, N0 := 85078605666807191218557598389492231035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1091, 1), (10939, 1), (295617897969235498730988841, 1)], hprime := hprime_9403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728716776971, Q := 2527338428160, lo := 519003, hi := 1038002, k := 17771819844415, N0 := 85074865064108451903907820131368942785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (842417, 1), (11167337, 1), (375005172602718307571, 1)], hprime := hprime_9404, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728616797241, Q := 2527245826560, lo := 519039, hi := 1038075, k := 17769930434165, N0 := 85068630909015628898557907077665905035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (3300776573, 1), (516043069626963976523, 1)], hprime := hprime_9405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728556809403, Q := 2527190265600, lo := 519061, hi := 1038118, k := 17768796788015, N0 := 85064890525602980606787789671345547985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (5849687, 1), (3993498310412180247098747, 1)], hprime := hprime_9406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728476825619, Q := 2527116184320, lo := 519089, hi := 1038176, k := 17767285259815, N0 := 85059903475636335981107435293136781785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (587, 1), (1170009495157, 1), (76654089436870903, 1)], hprime := hprime_9407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728316858051, Q := 2526968021760, lo := 519147, hi := 1038292, k := 17764262203415, N0 := 85049929814275228775506048240325111785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (2241050356309, 1), (17293929561485994661, 1)], hprime := hprime_9408, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728236874267, Q := 2526893940480, lo := 519176, hi := 1038350, k := 17762750675215, N0 := 85044943202880766195585015565722207985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (17491, 1), (246788280966710352349225337, 1)], hprime := hprime_9409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2728076906699, Q := 2526745777920, lo := 519234, hi := 1038465, k := 17759727618815, N0 := 85034970418664023081502271920122262785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13859, 1), (14812961, 1), (985803209, 1), (17423937194849, 1)], hprime := hprime_9410, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727577008049, Q := 2526282769920, lo := 519415, hi := 1038828, k := 17750280567565, N0 := 85003809236966390305737868917985314035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1933, 1), (66104553693077, 1), (27585946542969649, 1)], hprime := hprime_9411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727537016157, Q := 2526245729280, lo := 519430, hi := 1038857, k := 17749524803465, N0 := 85001316589127432084416335136092655735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (5807, 1), (172308337, 1), (4442291794356481547, 1)], hprime := hprime_9412, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727517020211, Q := 2526227208960, lo := 519437, hi := 1038871, k := 17749146921415, N0 := 85000070278913333662685547048384009785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2053, 1), (4813, 1), (13803101717, 1), (891153508393667, 1)], hprime := hprime_9413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727217081021, Q := 2525949404160, lo := 519546, hi := 1039089, k := 17743478690665, N0 := 84981376722132312451122029991768976535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (891655771, 1), (3952203254712533840151479, 1)], hprime := hprime_9414, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727157093183, Q := 2525893843200, lo := 519568, hi := 1039132, k := 17742345044515, N0 := 84977638257472960609548945038724267485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40009, 1), (434179, 1), (202857411681053498677949, 1)], hprime := hprime_9415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727057113453, Q := 2525801241600, lo := 519604, hi := 1039205, k := 17740455634265, N0 := 84971407665779116725993520826818861735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13415124851, 1), (37522588260591833064377, 1)], hprime := hprime_9416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2727037117507, Q := 2525782721280, lo := 519611, hi := 1039219, k := 17740077752215, N0 := 84970161574851109327142393590913146985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3523539770883313677260725423633139, 1)], hprime := hprime_9417, heq := rfl },
  { C := 3380195, D := 1824768, P := 1852054512439, Q := 1715370558720, lo := 5196505, hi := 10393006, k := 1204715008315, N0 := 39191431276629963342105308115311513285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (569, 1), (260959, 1), (475873450947143670675623, 1)], hprime := hprime_9418, heq := rfl },
  { C := 3380195, D := 1824768, P := 2726817162101, Q := 2525578997760, lo := 519691, hi := 1039379, k := 17735921049665, N0 := 84956455177679778252699061338408345535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12721, 1), (51347, 1), (3805623377, 1), (1417251689755591, 1)], hprime := hprime_9419, heq := rfl },
  { C := 3380195, D := 1824768, P := 2726637198587, Q := 2525412314880, lo := 519756, hi := 1039510, k := 17732520111215, N0 := 84945241675044257800316881326074499985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1951, 1), (257926806277036886253165473827, 1)], hprime := hprime_9420, heq := rfl },
  { C := 3380195, D := 1824768, P := 2726617202641, Q := 2525393794560, lo := 519764, hi := 1039524, k := 17732142229165, N0 := 84943995775991580046485457335496350035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5394536443, 1), (652967083575218240878163, 1)], hprime := hprime_9421, heq := rfl },
  { C := 3380195, D := 1824768, P := 2726377251289, Q := 2525171550720, lo := 519851, hi := 1039699, k := 17727607644565, N0 := 84929045700039242824867267216918077035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3521834779184708390000716036364009, 1)], hprime := hprime_9422, heq := rfl },
  { C := 3380195, D := 1824768, P := 2726277271559, Q := 2525078949120, lo := 519887, hi := 1039772, k := 17725718234315, N0 := 84922816890044888502209087425911487285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (47087, 1), (2674631, 1), (27962257417767838547647, 1)], hprime := hprime_9423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2726037320207, Q := 2524856705280, lo := 519975, hi := 1039946, k := 17721183649715, N0 := 84907868678024324975068014547658129485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (90469, 1), (14956111, 1), (2602209174514610074621, 1)], hprime := hprime_9424, heq := rfl },
  { C := 3380195, D := 1824768, P := 2725957336423, Q := 2524782624000, lo := 520004, hi := 1040004, k := 17719672121515, N0 := 84902886233065591829860538057310918485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (2399, 1), (7253, 1), (3687399257, 1), (70441669586279, 1)], hprime := hprime_9425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2725657397233, Q := 2524504819200, lo := 520113, hi := 1040223, k := 17714003890765, N0 := 84884203366481507983680487526088781235, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (887, 1), (13184069856665466630967246147, 1)], hprime := hprime_9426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2725477433719, Q := 2524338136320, lo := 520178, hi := 1040354, k := 17710602952315, N0 := 84872994633318467278930931040468689285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38231, 1), (76279769, 1), (1206860942788056686681, 1)], hprime := hprime_9427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2725257478313, Q := 2524134412800, lo := 520258, hi := 1040514, k := 17706446249765, N0 := 84859296075624890272435474239918678235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3518942404131241562199273242376889, 1)], hprime := hprime_9428, heq := rfl },
  { C := 3380195, D := 1824768, P := 2725117506691, Q := 2524004770560, lo := 520309, hi := 1040616, k := 17703801075415, N0 := 84850579387264057476088384193733183785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (64667, 1), (145140329, 1), (180492945504510869, 1)], hprime := hprime_9429, heq := rfl },
  { C := 3380195, D := 1824768, P := 2725077514799, Q := 2523967729920, lo := 520324, hi := 1040645, k := 17703045311315, N0 := 84848088987107532239283374142820570285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (10629841900198448927599984984189, 1)], hprime := hprime_9430, heq := rfl },
  { C := 3380195, D := 1824768, P := 2724937543177, Q := 2523838087680, lo := 520375, hi := 1040747, k := 17700400136965, N0 := 84839372874372688377995393832617770235, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (354994721, 1), (26287357911996188012417, 1)], hprime := hprime_9431, heq := rfl },
  { C := 3380195, D := 1824768, P := 2724837563447, Q := 2523745486080, lo := 520412, hi := 1040820, k := 17698510726715, N0 := 84833147353669699398532126818655148485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3517858069818357843604898478899239, 1)], hprime := hprime_9432, heq := rfl },
  { C := 3380195, D := 1824768, P := 2724817567501, Q := 2523726965760, lo := 520419, hi := 1040835, k := 17698132844665, N0 := 84831902276939862980499431022337990535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (337, 1), (29401, 1), (23102771, 1), (159096731, 1), (726278129, 1)], hprime := hprime_9433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2724777575609, Q := 2523689925120, lo := 520433, hi := 1040864, k := 17697377080565, N0 := 84829412150890951522293997036179041035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4793, 1), (72718069, 1), (52841611909742867347, 1)], hprime := hprime_9434, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851954532709, Q := 1715277957120, lo := 5204386, hi := 10408770, k := 1202825598065, N0 := 39187200025871020563857700216631323535, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (7387287963533, 1), (264074786582179081, 1)], hprime := hprime_9435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2724517628311, Q := 2523449160960, lo := 520528, hi := 1041053, k := 17692464613915, N0 := 84813227222422771824407298336595277285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (317953001, 1), (21231255212991982196279, 1)], hprime := hprime_9436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2724217689121, Q := 2523171356160, lo := 520638, hi := 1041272, k := 17686796383165, N0 := 84794554223712784007811986136505044035, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (911, 1), (13355632964336748957538223071, 1)], hprime := hprime_9437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723977737769, Q := 2522949112320, lo := 520725, hi := 1041448, k := 17682261798565, N0 := 84779617304925908158973447126102643035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (191, 1), (439, 1), (11833, 1), (1767053, 1), (40922841150284141, 1)], hprime := hprime_9438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723937745877, Q := 2522912071680, lo := 520740, hi := 1041477, k := 17681506034465, N0 := 84777127946378315280846826121253952735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (971, 1), (1301, 1), (1034233, 1), (62576037703700424961, 1)], hprime := hprime_9439, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788367424429, Q := 1656383339520, lo := 5208184424, hi := 10416368846, k := 1160679065, N0 := 36542395278927310099816687398282162535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (969131, 1), (404404918097, 1), (34216248156599, 1)], hprime := hprime_9440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723677798579, Q := 2522671307520, lo := 520835, hi := 1041667, k := 17676593567815, N0 := 84760948006668706353472411800186873785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (107, 1), (1728905120389556280596212907923, 1)], hprime := hprime_9441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723617810741, Q := 2522615746560, lo := 520857, hi := 1041711, k := 17675459921665, N0 := 84757214393714118393111823193282017535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (275459, 1), (299063, 1), (16638731, 1), (13016173527911, 1)], hprime := hprime_9442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723557822903, Q := 2522560185600, lo := 520879, hi := 1041755, k := 17674326275515, N0 := 84753480862991814566331107405803260485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (502079208927412189012950489652577, 1)], hprime := hprime_9443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723517831011, Q := 2522523144960, lo := 520893, hi := 1041784, k := 17673570511415, N0 := 84750991888194880978243892891609699785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (2242485250949, 1), (29570049975128194747, 1)], hprime := hprime_9444, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723437847227, Q := 2522449063680, lo := 520923, hi := 1041842, k := 17672058983215, N0 := 84746014048244059313509294289124043985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (817723, 1), (2378394349, 1), (21770271462625879, 1)], hprime := hprime_9445, heq := rfl },
  { C := 3380195, D := 1824768, P := 194417030513, Q := 180069120000, lo := 520954, hi := 1041905, k := 1261473429965, N0 := 431869918480726608751017980817770035, pe := [(5, 1), (7, 1), (107, 1), (241, 1), (1489, 1), (1070036017681, 1), (300324661291747, 1)], hprime := hprime_9446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723277879659, Q := 2522300901120, lo := 520981, hi := 1041960, k := 17669035926815, N0 := 84736058806914598029799418787758594785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (467, 1), (2777, 1), (11917484869, 1), (32479219532068747, 1)], hprime := hprime_9447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723257883713, Q := 2522282380800, lo := 520989, hi := 1041974, k := 17668658044765, N0 := 84734814442864557436125620759800963235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (45127, 1), (4458661, 1), (9235112094956706857, 1)], hprime := hprime_9448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723137908037, Q := 2522171258880, lo := 521032, hi := 1042062, k := 17666390752465, N0 := 84727348450439643519102535837382738735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4651, 1), (1307693, 1), (256085564807, 1), (322256044427, 1)], hprime := hprime_9449, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794466187959, Q := 1662032037120, lo := 52103777, hi := 104207551, k := 116414704315, N0 := 36792057690180369812980094481154217285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (6344929, 1), (50839951, 1), (109993359225393947, 1)], hprime := hprime_9450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2723037928307, Q := 2522078657280, lo := 521069, hi := 1042135, k := 17664501342215, N0 := 84721127041350861218632909794725076985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (547617243332573, 1), (2742818826450037, 1)], hprime := hprime_9451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722977940469, Q := 2522023096320, lo := 521091, hi := 1042179, k := 17663367696065, N0 := 84717394305540637349790964595031945535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25997847937, 1), (135128801232613253855557, 1)], hprime := hprime_9452, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722957944523, Q := 2522004576000, lo := 521098, hi := 1042194, k := 17662989814015, N0 := 84716150078544403645416954599451145985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1543, 1), (5457837383, 1), (4687080585150543779, 1)], hprime := hprime_9453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722917952631, Q := 2521967535360, lo := 521113, hi := 1042223, k := 17662234049915, N0 := 84713661651962697614528892214764913285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (144369529, 1), (1280669442738057822610309, 1)], hprime := hprime_9454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722857964793, Q := 2521911974400, lo := 521135, hi := 1042267, k := 17661100403765, N0 := 84709929080617042012846692653923980235, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (149, 1), (19483, 1), (11607028421, 1), (67389710610041, 1)], hprime := hprime_9455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722777981009, Q := 2521837893120, lo := 521164, hi := 1042326, k := 17659588875565, N0 := 84704952446739720973950228736354446035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (330689, 1), (10621889714435287452250709281, 1)], hprime := hprime_9456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722737989117, Q := 2521800852480, lo := 521179, hi := 1042355, k := 17658833111465, N0 := 84702464184622583210221911990520411735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2370617063179, 1), (1481655961717344259591, 1)], hprime := hprime_9457, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722618013441, Q := 2521689730560, lo := 521223, hi := 1042443, k := 17656565819165, N0 := 84694999617557260941916622604821240035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (22452929, 1), (8094022297, 1), (6113763134113, 1)], hprime := hprime_9458, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722438049927, Q := 2521523047680, lo := 521289, hi := 1042575, k := 17653164880715, N0 := 84683803383701408541307734671968226485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (383, 1), (2203, 1), (313471, 1), (377129, 1), (75065378054041, 1)], hprime := hprime_9459, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722318074251, Q := 2521411925760, lo := 521333, hi := 1042663, k := 17650897588415, N0 := 84676339638958927608801173480530046785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9317827928891, 1), (376842714807966802049, 1)], hprime := hprime_9460, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851834557033, Q := 1715166835200, lo := 5213877, hi := 10427752, k := 1200558305765, N0 := 39182122826478664386420104409444126235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2099, 1), (3259773091, 1), (237465699071710597121, 1)], hprime := hprime_9461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722138110737, Q := 2521245242880, lo := 521399, hi := 1042795, k := 17647496649965, N0 := 84665144638587337211890377839068521235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (1951, 1), (2549, 1), (190583, 1), (13182561455828845757, 1)], hprime := hprime_9462, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722118114791, Q := 2521226722560, lo := 521406, hi := 1042809, k := 17647118767915, N0 := 84663900795341762797555774334142851285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (129719, 1), (27064961642416528031612724961, 1)], hprime := hprime_9463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722078122899, Q := 2521189681920, lo := 521421, hi := 1042839, k := 17646363003815, N0 := 84661413136261375346746524930766877785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (1217, 1), (2035812696474418674685881131, 1)], hprime := hprime_9464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2722018135061, Q := 2521134120960, lo := 521443, hi := 1042883, k := 17645229357665, N0 := 84657681716167697615182544841891333535, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (355755539, 1), (6481631627, 1), (1002271348987, 1)], hprime := hprime_9465, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721938151277, Q := 2521060039680, lo := 521472, hi := 1042941, k := 17643717829465, N0 := 84652706617293013736443706886942317735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39133, 1), (555890301277, 1), (161369458773679829, 1)], hprime := hprime_9466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721758187763, Q := 2520893356800, lo := 521538, hi := 1043073, k := 17640316891015, N0 := 84641513179334821877550494814576676985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (147853, 1), (23739196298981530784623386863, 1)], hprime := hprime_9467, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721718195871, Q := 2520856316160, lo := 521553, hi := 1043103, k := 17639561126915, N0 := 84639025849183570961060736688905100285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (811, 1), (149232886001580964592178558161, 1)], hprime := hprime_9468, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721478244519, Q := 2520634072320, lo := 521641, hi := 1043279, k := 17635026542315, N0 := 84624102635777384042201000916185899285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (581101, 1), (6457414531, 1), (935182821671543089, 1)], hprime := hprime_9469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721458248573, Q := 2520615552000, lo := 521648, hi := 1043294, k := 17634648660265, N0 := 84622859094050184784325931082489259735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (10211, 1), (9876331, 1), (53989609, 1), (3174901786127, 1)], hprime := hprime_9470, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721358268843, Q := 2520522950400, lo := 521685, hi := 1043367, k := 17632759250015, N0 := 84616641522467995384250369946382893985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (241, 1), (743, 1), (2879, 1), (158289658057064630016649, 1)], hprime := hprime_9471, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721338272897, Q := 2520504430080, lo := 521692, hi := 1043382, k := 17632381367965, N0 := 84615398035562318882095215325636987235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (841538709563, 1), (50235409337424371441, 1)], hprime := hprime_9472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721278285059, Q := 2520448869120, lo := 521715, hi := 1043426, k := 17631247721815, N0 := 84611667629666812131349666676349999785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (751, 1), (26783, 1), (37200509, 1), (43828373, 1), (4651700693, 1)], hprime := hprime_9473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721238293167, Q := 2520411828480, lo := 521729, hi := 1043455, k := 17630491957715, N0 := 84609180738087743260619230254284285485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (281, 1), (16087073, 1), (3389310747569047916107, 1)], hprime := hprime_9474, heq := rfl },
  { C := 3380195, D := 1824768, P := 2721158309383, Q := 2520337747200, lo := 521759, hi := 1043514, k := 17628980429515, N0 := 84604207064572651030598187836054322485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (46747, 1), (749351, 1), (62338511, 1), (94506202153501, 1)], hprime := hprime_9475, heq := rfl },
  { C := 3380195, D := 1824768, P := 2720858370193, Q := 2520059942400, lo := 521869, hi := 1043735, k := 17623312198765, N0 := 84585557090902220616367265075271865235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311551, 1), (6999609821, 1), (1608444078974874859, 1)], hprime := hprime_9476, heq := rfl },
  { C := 3380195, D := 1824768, P := 2720758390463, Q := 2519967340800, lo := 521906, hi := 1043808, k := 17621422788515, N0 := 84579340889858100109289584262933819485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (743, 1), (741508906561, 1), (909439481986814399, 1)], hprime := hprime_9477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2720378467489, Q := 2519615454720, lo := 522045, hi := 1044088, k := 17614243029565, N0 := 84555721409108306899751175268177092035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (1279, 1), (8282418950281690805033187341, 1)], hprime := hprime_9478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2720038536407, Q := 2519300609280, lo := 522171, hi := 1044338, k := 17607819034715, N0 := 84534590985387731411879853607040024485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (1123, 1), (16173727591667729222709449101, 1)], hprime := hprime_9479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719978548569, Q := 2519245048320, lo := 522193, hi := 1044383, k := 17606685388565, N0 := 84530862361191714222031549378651853035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (8273, 1), (15823, 1), (923375150868227227804099, 1)], hprime := hprime_9480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719838576947, Q := 2519115406080, lo := 522244, hi := 1044486, k := 17604040214215, N0 := 84522162557859890187418344921292060985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (6968115631968907285082236823413, 1)], hprime := hprime_9481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719738597217, Q := 2519022804480, lo := 522281, hi := 1044559, k := 17602150803965, N0 := 84515948686730486798437060659360159235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (82668401, 1), (3261133027008117065706053, 1)], hprime := hprime_9482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719558633703, Q := 2518856121600, lo := 522348, hi := 1044692, k := 17598749865515, N0 := 84504764294323549633329858723865430485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9380083, 1), (1491866570599, 1), (250413226905067, 1)], hprime := hprime_9483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719538637757, Q := 2518837601280, lo := 522355, hi := 1044707, k := 17598371983465, N0 := 84503521629740714466973432297380515735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113038360048612113283759181204819, 1)], hprime := hprime_9484, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719478649919, Q := 2518782040320, lo := 522377, hi := 1044751, k := 17597238337315, N0 := 84499793690813731723624068230876504285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (131, 1), (601, 1), (2957, 1), (1157785051212345499067429, 1)], hprime := hprime_9485, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719258694513, Q := 2518578316800, lo := 522458, hi := 1044914, k := 17593081634765, N0 := 84486125284957670363081978553229533235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (15298985897262239679969067170541, 1)], hprime := hprime_9486, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719138718837, Q := 2518467194880, lo := 522503, hi := 1045002, k := 17590814342465, N0 := 84478670256837307590041936220957868735, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (2131, 1), (79139, 1), (3606959, 1), (6847760987778859, 1)], hprime := hprime_9487, heq := rfl },
  { C := 3380195, D := 1824768, P := 2719118722891, Q := 2518448674560, lo := 522510, hi := 1045017, k := 17590436460415, N0 := 84477427784129802068705213039800518785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (53512935779, 1), (202671235807550815427, 1)], hprime := hprime_9488, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718838779647, Q := 2518189390080, lo := 522613, hi := 1045224, k := 17585146111715, N0 := 84460034125601372995089604730235443485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31567726469, 1), (110948307493840592959331, 1)], hprime := hprime_9489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718718803971, Q := 2518078268160, lo := 522658, hi := 1045312, k := 17582878819415, N0 := 84452580248732988092167781869929167785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3502076726051544187939779467963059, 1)], hprime := hprime_9490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718638820187, Q := 2518004186880, lo := 522687, hi := 1045371, k := 17581367291215, N0 := 84447611180225807342619617339560759985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (595963, 1), (1559591669, 1), (3767644332084354637, 1)], hprime := hprime_9491, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718478852619, Q := 2517856024320, lo := 522746, hi := 1045490, k := 17578344234815, N0 := 84437673481783627889282609982429806785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 2), (60285783177744422945924336539, 1)], hprime := hprime_9492, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718418864781, Q := 2517800463360, lo := 522769, hi := 1045534, k := 17577210588665, N0 := 84433946995626998172510999059120214535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5711, 1), (9150458640814519100438972657, 1)], hprime := hprime_9493, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718238901267, Q := 2517633780480, lo := 522835, hi := 1045667, k := 17573809650215, N0 := 84422768030550813823675403205748032985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5289139, 1), (30570653, 1), (106656318124268239, 1)], hprime := hprime_9494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718118925591, Q := 2517522658560, lo := 522879, hi := 1045756, k := 17571542357915, N0 := 84415315798328111592351036733963741285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (134181913, 1), (26087953039462816112166943, 1)], hprime := hprime_9495, heq := rfl },
  { C := 3380195, D := 1824768, P := 2718058937753, Q := 2517467097600, lo := 522902, hi := 1045800, k := 17570408711765, N0 := 84411589805565186677058662727210744235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (152190301554264775986547544334143, 1)], hprime := hprime_9496, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717978953969, Q := 2517393016320, lo := 522931, hi := 1045859, k := 17568897183565, N0 := 84406621943131506553348632881758458035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (145871717, 1), (926518757, 1), (47001567702511, 1)], hprime := hprime_9497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717938962077, Q := 2517355975680, lo := 522946, hi := 1045889, k := 17568141419465, N0 := 84404138066736189247213533171983047735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8069, 1), (134399063, 1), (3227457384837284149087, 1)], hprime := hprime_9498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717858978293, Q := 2517281894400, lo := 522976, hi := 1045948, k := 17566629891265, N0 := 84399170423588600146383164178333692735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (796921, 1), (4391730082704044811501188909, 1)], hprime := hprime_9499, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717739002617, Q := 2517170772480, lo := 523020, hi := 1046037, k := 17564362598965, N0 := 84391719232974830273737186752613324235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (20955406847422674106169709948367, 1)], hprime := hprime_9500, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717559039103, Q := 2517004089600, lo := 523087, hi := 1046170, k := 17560961660515, N0 := 84380543063796306466617266759728515485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6393619, 1), (547278386546981140624240181, 1)], hprime := hprime_9501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717519047211, Q := 2516967048960, lo := 523102, hi := 1046200, k := 17560205896415, N0 := 84378059571151648450521573540608234785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5717, 1), (612031923233790861173464908527, 1)], hprime := hprime_9502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717319087751, Q := 2516781845760, lo := 523176, hi := 1046348, k := 17556427075915, N0 := 84365642656143585927242259574514159285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (678023, 1), (7878571, 1), (654917316107722828723, 1)], hprime := hprime_9503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717159120183, Q := 2516633683200, lo := 523235, hi := 1046467, k := 17553404019515, N0 := 84355709781995408977257790957047692485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (61, 1), (167, 1), (25447, 1), (1109167, 1), (229546942376585401, 1)], hprime := hprime_9504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2717139124237, Q := 2516615162880, lo := 523242, hi := 1046482, k := 17553026137465, N0 := 84354468213843028925299668789577433735, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (149, 1), (191, 1), (411083458504101918497090629, 1)], hprime := hprime_9505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2716979156669, Q := 2516467000320, lo := 523302, hi := 1046600, k := 17550003081065, N0 := 84344535997553125043954182727519760535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1447, 1), (58217, 1), (5931346479848308845289013, 1)], hprime := hprime_9506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2716739205317, Q := 2516244756480, lo := 523391, hi := 1046778, k := 17545468496465, N0 := 84329638769548724336334257893447906735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (571, 1), (587, 1), (16843, 1), (36437652877540321694647, 1)], hprime := hprime_9507, heq := rfl },
  { C := 3380195, D := 1824768, P := 2716679217479, Q := 2516189195520, lo := 523413, hi := 1046823, k := 17544334850315, N0 := 84325914668128334493378958733495191285, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (6610253614484183145222067913671, 1)], hprime := hprime_9508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2716479258019, Q := 2516003992320, lo := 523487, hi := 1046971, k := 17540556029815, N0 := 84313501590626864870493709673952411785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (379, 1), (61093316622453527120995512671, 1)], hprime := hprime_9509, heq := rfl },
  { C := 3380195, D := 1824768, P := 2716379278289, Q := 2515911390720, lo := 523524, hi := 1047046, k := 17538666619565, N0 := 84307295394510647282300555225123102035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (283969888241681, 1), (12311347799247857489, 1)], hprime := hprime_9510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2716019351261, Q := 2515578024960, lo := 523658, hi := 1047313, k := 17531864742665, N0 := 84284954979834799037142274056137868535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (8783, 1), (3521611688610800655580601971, 1)], hprime := hprime_9511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715959363423, Q := 2515522464000, lo := 523680, hi := 1047358, k := 17530731096515, N0 := 84281231865201818797145448729298343485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (160967, 1), (95437977283997, 1), (227502164038861, 1)], hprime := hprime_9512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715839387747, Q := 2515411342080, lo := 523725, hi := 1047447, k := 17528463804215, N0 := 84273785882632710717891416533897590985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (39823229, 1), (26375903581, 1), (2875597262623, 1)], hprime := hprime_9513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715819391801, Q := 2515392821760, lo := 523732, hi := 1047462, k := 17528085922165, N0 := 84272544917517080978852361708885393035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (16073, 1), (7013587256245308453597851743, 1)], hprime := hprime_9514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715639428287, Q := 2515226138880, lo := 523799, hi := 1047596, k := 17524684983715, N0 := 84261376642637833995400232380906107485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2351, 1), (54935310449, 1), (27054347980080495761, 1)], hprime := hprime_9515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715479460719, Q := 2515077976320, lo := 523859, hi := 1047715, k := 17521661927315, N0 := 84251449908500205686046267613921714285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (424829, 1), (7923468347, 1), (1037912242692356593, 1)], hprime := hprime_9516, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715419472881, Q := 2515022415360, lo := 523881, hi := 1047759, k := 17520528281165, N0 := 84247727533957782648268297661917082035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (6563, 1), (181283, 1), (4337333098886209205573, 1)], hprime := hprime_9517, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851514621897, Q := 1714870510080, lo := 5239362, hi := 10478722, k := 1194512192965, N0 := 39168585236197048747704028503499762235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (557, 1), (46723, 1), (56443859411, 1), (330956965849, 1)], hprime := hprime_9518, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715179521529, Q := 2514800171520, lo := 523970, hi := 1047938, k := 17515993696565, N0 := 84232838858110931832955146048159545035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3492964497537256140698948623187209, 1)], hprime := hprime_9519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2715159525583, Q := 2514781651200, lo := 523978, hi := 1047953, k := 17515615814515, N0 := 84231598194513677250375624894376377485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (116794309, 1), (610337441960812155855779, 1)], hprime := hprime_9520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714979562069, Q := 2514614968320, lo := 524045, hi := 1048087, k := 17512214876065, N0 := 84220432633299806675059298607458365535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (1901, 1), (9721, 1), (251941, 1), (894079901233066571, 1)], hprime := hprime_9521, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714939570177, Q := 2514577927680, lo := 524060, hi := 1048117, k := 17511459111965, N0 := 84217951497980627154919959545219595235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (183807744683873603795235460665931, 1)], hprime := hprime_9522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714619635041, Q := 2514281602560, lo := 524179, hi := 1048355, k := 17505412999165, N0 := 84198103731143737131083212158127020035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3491524102473304463242098783252209, 1)], hprime := hprime_9523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714459667473, Q := 2514133440000, lo := 524239, hi := 1048474, k := 17502389942765, N0 := 84188180724869656210683481871792457235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (8069, 1), (419429405117, 1), (147362584071244999, 1)], hprime := hprime_9524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714439671527, Q := 2514114919680, lo := 524246, hi := 1048489, k := 17502012060715, N0 := 84186940390201538162423451995713686485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (870276503, 1), (4011439087917910396965313, 1)], hprime := hprime_9525, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714339691797, Q := 2514022318080, lo := 524283, hi := 1048564, k := 17500122650465, N0 := 84180738853914754810423090647696664735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2237, 1), (1560484584861351657535460545097, 1)], hprime := hprime_9526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714279703959, Q := 2513966757120, lo := 524306, hi := 1048609, k := 17498989004315, N0 := 84177018041785730310662704264787917285, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (278618269, 1), (74132727031617619026619, 1)], hprime := hprime_9527, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714159728283, Q := 2513855635200, lo := 524351, hi := 1048698, k := 17496721712015, N0 := 84169576664224533711881549957248719985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (14057, 1), (1666437244255447823152070023, 1)], hprime := hprime_9528, heq := rfl },
  { C := 3380195, D := 1824768, P := 2714079744499, Q := 2513781553920, lo := 524380, hi := 1048758, k := 17495210183815, N0 := 84164615928588811831760497795391697785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (476081, 1), (4011004901, 1), (1827713996086434839, 1)], hprime := hprime_9529, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851454634059, Q := 1714814949120, lo := 5244170, hi := 10488336, k := 1193378546815, N0 := 39166047198421478905114361532651174785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (2203, 1), (2401428187846251813411215579, 1)], hprime := hprime_9530, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713959768823, Q := 2513670432000, lo := 524425, hi := 1048847, k := 17492942891515, N0 := 84157175099242842790178495617359828485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2969, 1), (38693, 1), (72821912689, 1), (13456667030813, 1)], hprime := hprime_9531, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794426196067, Q := 1661994996480, lo := 52443076, hi := 104886150, k := 115658940215, N0 := 36790417791127876814939698147910262985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (2095375552703, 1), (1705130826110394119, 1)], hprime := hprime_9532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713739813417, Q := 2513466708480, lo := 524507, hi := 1049012, k := 17488786188965, N0 := 84143534433077295823913503692783654235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (5840257, 1), (8917163361379895389384531, 1)], hprime := hprime_9533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713539853957, Q := 2513281505280, lo := 524582, hi := 1049161, k := 17485007368465, N0 := 84131134786848901352407481806170410735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3488747036568480255127824250722389, 1)], hprime := hprime_9534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713379886389, Q := 2513133342720, lo := 524642, hi := 1049281, k := 17481984312065, N0 := 84121215727724458843841646852288609535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21534206779, 1), (161990443816291028775871, 1)], hprime := hprime_9535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713119939091, Q := 2512892578560, lo := 524739, hi := 1049475, k := 17477071845415, N0 := 84105098503836882460050236146859853785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (56809, 1), (61392866708969857743686235851, 1)], hprime := hprime_9536, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713079947199, Q := 2512855537920, lo := 524754, hi := 1049505, k := 17476316081315, N0 := 84102619067984908367228268686093800285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15559, 1), (224150944643503378070029767001, 1)], hprime := hprime_9537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2713019959361, Q := 2512799976960, lo := 524776, hi := 1049550, k := 17475182435165, N0 := 84098899982733850672645211511133136035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (15737, 1), (12818959, 1), (596115408600735376387, 1)], hprime := hprime_9538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712959971523, Q := 2512744416000, lo := 524799, hi := 1049595, k := 17474048789015, N0 := 84095180979715077111642027155598570985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2713, 1), (1433737, 1), (20994669947, 1), (42702716663177, 1)], hprime := hprime_9539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712780008009, Q := 2512577733120, lo := 524866, hi := 1049729, k := 17470647850565, N0 := 84084024464052461230111711005551471035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (189967, 1), (932846601173, 1), (2810863692288557, 1)], hprime := hprime_9540, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851394646221, Q := 1714759388160, lo := 5248986, hi := 10497969, k := 1192244900665, N0 := 39163509242878193196104567381228686535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (23549, 1), (1343941, 1), (743337509, 1), (9861831379727, 1)], hprime := hprime_9541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712340097197, Q := 2512170286080, lo := 525031, hi := 1050059, k := 17462334445465, N0 := 84056756097011499025341675019247429735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (507821, 1), (8009287462012677051807737, 1)], hprime := hprime_9542, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712240117467, Q := 2512077684480, lo := 525068, hi := 1050134, k := 17460445035215, N0 := 84050559357607956798833894804419527985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1267193, 1), (2750493206171894950095794723, 1)], hprime := hprime_9543, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712220121521, Q := 2512059164160, lo := 525076, hi := 1050149, k := 17460067153165, N0 := 84049320037138009731392296367929314035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (197, 1), (2657, 1), (10462073952019, 1), (12988987292591, 1)], hprime := hprime_9544, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712180129629, Q := 2512022123520, lo := 525091, hi := 1050179, k := 17459311389065, N0 := 84046841423608876974369057101424252535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (24371613107, 1), (4931191375217532125803, 1)], hprime := hprime_9545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2712060153953, Q := 2511911001600, lo := 525136, hi := 1050269, k := 17457044096765, N0 := 84039405802307569726179000153711999235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (55439546967803, 1), (89672239510172863, 1)], hprime := hprime_9546, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711980170169, Q := 2511836920320, lo := 525166, hi := 1050329, k := 17455532568565, N0 := 84034448904178440746452012898406273035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (19244117, 1), (159515357, 1), (66776042954083033, 1)], hprime := hprime_9547, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711860194493, Q := 2511725798400, lo := 525211, hi := 1050418, k := 17453265276265, N0 := 84027013831092361055461108080201347735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (2320291, 1), (10985509, 1), (88939596806560163, 1)], hprime := hprime_9548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711760214763, Q := 2511633196800, lo := 525248, hi := 1050493, k := 17451375866015, N0 := 84020818188119273943351632124388101985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (1051, 1), (2447, 1), (157468747237, 1), (20533101752929, 1)], hprime := hprime_9549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711620243141, Q := 2511503554560, lo := 525301, hi := 1050599, k := 17448730691665, N0 := 84012144671707611276437772276904687535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (131, 1), (5939, 1), (685202879, 1), (284133976438274453, 1)], hprime := hprime_9550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711560255303, Q := 2511447993600, lo := 525323, hi := 1050644, k := 17447597045515, N0 := 84008427587442134165631620374645770485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1069, 1), (1363295701, 1), (2508273666318376927, 1)], hprime := hprime_9551, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711260316113, Q := 2511170188800, lo := 525436, hi := 1050869, k := 17441928814765, N0 := 83989843399599010615298953154742673235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (43417914523, 1), (80217762837996922289843, 1)], hprime := hprime_9552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711220324221, Q := 2511133148160, lo := 525451, hi := 1050899, k := 17441173050665, N0 := 83987365663214241949794357295449336535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (276550159519, 1), (12593683653973828123411, 1)], hprime := hprime_9553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711140340437, Q := 2511059066880, lo := 525481, hi := 1050959, k := 17439661522465, N0 := 83982410300087750130224996002764128735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (183293670242560865436941401405031, 1)], hprime := hprime_9554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2711080352599, Q := 2511003505920, lo := 525503, hi := 1051004, k := 17438527876315, N0 := 83978693873680546088057826655914005285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (122597, 1), (79501013, 1), (357296978906761335119, 1)], hprime := hprime_9555, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710740421517, Q := 2510688660480, lo := 525631, hi := 1051259, k := 17432103881465, N0 := 83957635677316201261174798057367401735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9701693849, 1), (358860260443371520249061, 1)], hprime := hprime_9556, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710720425571, Q := 2510670140160, lo := 525639, hi := 1051274, k := 17431725999415, N0 := 83956397042115288640232139782761347785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (128364342274633, 1), (27122025914821414523, 1)], hprime := hprime_9557, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851294666491, Q := 1714666786560, lo := 5257034, hi := 10514064, k := 1190355490415, N0 := 39159279499711126200154627838693648785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1396949, 1), (38315177063, 1), (30338635085234857, 1)], hprime := hprime_9558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710540462057, Q := 2510503457280, lo := 525706, hi := 1051410, k := 17428325060965, N0 := 83945249736468495719647579408437358235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1860847, 1), (9820068984611, 1), (27213575994331, 1)], hprime := hprime_9559, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710420486381, Q := 2510392335360, lo := 525751, hi := 1051500, k := 17426057768665, N0 := 83937818610532054440490569922685194535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3480730607942444720733591952008509, 1)], hprime := hprime_9560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710240522867, Q := 2510225652480, lo := 525819, hi := 1051635, k := 17422656830215, N0 := 83926672538369523523604101839752692985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (13754691557, 1), (354872505523927266479, 1)], hprime := hprime_9561, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710120547191, Q := 2510114530560, lo := 525864, hi := 1051726, k := 17420389537915, N0 := 83919242234755923580245820548261521285, pe := [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (1318666268822821611146693291881, 1)], hprime := hprime_9562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2710020567461, Q := 2510021928960, lo := 525902, hi := 1051801, k := 17418500127665, N0 := 83913050566343236257830197531376403535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3479703527528228747992129277685109, 1)], hprime := hprime_9563, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709880595839, Q := 2509892286720, lo := 525955, hi := 1051906, k := 17415854953315, N0 := 83904382614316133296487731798392368285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6733, 1), (56891, 1), (1511393830643, 1), (6009904246571, 1)], hprime := hprime_9564, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709720628271, Q := 2509744124160, lo := 526015, hi := 1052027, k := 17412831896915, N0 := 83894476931643243183581208804489370285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (257, 1), (367, 1), (566582531561, 1), (11706601667441, 1)], hprime := hprime_9565, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709660640433, Q := 2509688563200, lo := 526038, hi := 1052072, k := 17411698250765, N0 := 83890762451400096969471029517390261235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4503071536511491, 1), (772534759114806379, 1)], hprime := hprime_9566, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709580656649, Q := 2509614481920, lo := 526068, hi := 1052132, k := 17410186722565, N0 := 83885809938992788447337259298143159035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (353, 1), (515621, 1), (54760891111892819046857, 1)], hprime := hprime_9567, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709480676919, Q := 2509521880320, lo := 526105, hi := 1052208, k := 17408297312315, N0 := 83879619504064363128619728572649529285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (389269, 1), (8935510429483029275862084811, 1)], hprime := hprime_9568, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851234678653, Q := 1714611225600, lo := 5261874, hi := 10523746, k := 1189221844265, N0 := 39156741763453931514024494539074091735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5119, 1), (22167125147, 1), (14309510510989753673, 1)], hprime := hprime_9569, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709180737729, Q := 2509244075520, lo := 526218, hi := 1052434, k := 17402629081565, N0 := 83861049569817156065465016719936960035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2297, 1), (1529009, 1), (990152276579511958189033, 1)], hprime := hprime_9570, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709120749891, Q := 2509188514560, lo := 526241, hi := 1052479, k := 17401495435415, N0 := 83857335829664567053573692807672743785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (6243075674546044298774364221087, 1)], hprime := hprime_9571, heq := rfl },
  { C := 3380195, D := 1824768, P := 2709060762053, Q := 2509132953600, lo := 526264, hi := 1052525, k := 17400361789265, N0 := 83853622171744262175262241714834626735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3477239152881785700819499967440789, 1)], hprime := hprime_9572, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708980778269, Q := 2509058872320, lo := 526294, hi := 1052585, k := 17398850261065, N0 := 83848670755767408767526775754602180535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1553, 1), (2238914248378895148862835844253, 1)], hprime := hprime_9573, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708820810701, Q := 2508910709760, lo := 526354, hi := 1052706, k := 17395827204665, N0 := 83838768362385883997815165537743150535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (32533, 1), (8220347140111927602258316621, 1)], hprime := hprime_9574, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708760822863, Q := 2508855148800, lo := 526377, hi := 1052751, k := 17394693558515, N0 := 83835055115626999787403078542035529485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3476469214830064266531332305288639, 1)], hprime := hprime_9575, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708680839079, Q := 2508781067520, lo := 526407, hi := 1052811, k := 17393182030315, N0 := 83830104247865373936866764711310411285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (65589885139888172582528501176603, 1)], hprime := hprime_9576, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708580859349, Q := 2508688465920, lo := 526445, hi := 1052887, k := 17391292620065, N0 := 83823915868744051957646054471469261535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (6761, 1), (16057160201, 1), (269063037873680051, 1)], hprime := hprime_9577, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708440887727, Q := 2508558823680, lo := 526498, hi := 1052993, k := 17388647445715, N0 := 83815252521724860476776466626346781485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9181, 1), (54081379892316312444445142717, 1)], hprime := hprime_9578, heq := rfl },
  { C := 3380195, D := 1824768, P := 135733737091, Q := 125716631040, lo := 526559, hi := 1053114, k := 871332884695, N0 := 210503803707370056554858087010488105, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (3923, 1), (7591, 1), (202889, 1), (3329238543358865261, 1)], hprime := hprime_9579, heq := rfl },
  { C := 3380195, D := 1824768, P := 2708040968807, Q := 2508188417280, lo := 526649, hi := 1053295, k := 17381089804715, N0 := 83790502568638551681688114508779814485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (419, 1), (31253, 1), (130004620961412857636497, 1)], hprime := hprime_9580, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707861005293, Q := 2508021734400, lo := 526717, hi := 1053431, k := 17377688866265, N0 := 83779366282117832660806511937553117735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (557, 1), (3529, 1), (14207, 1), (2702999401, 1), (233629884947, 1)], hprime := hprime_9581, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707781021509, Q := 2507947653120, lo := 526747, hi := 1053492, k := 17376177338065, N0 := 83774417059001889481867654495349983535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (104169713, 1), (2565306894144834612306361, 1)], hprime := hprime_9582, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707661045833, Q := 2507836531200, lo := 526793, hi := 1053582, k := 17373910045765, N0 := 83766993498435588492058944396798946235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (467, 1), (78173, 1), (904879, 1), (3392030895881889071, 1)], hprime := hprime_9583, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851154694869, Q := 1714537144320, lo := 5268343, hi := 10536683, k := 1187710316065, N0 := 39153358243027891695864118969799725535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75111917, 1), (19873144117, 1), (1087692975242581, 1)], hprime := hprime_9584, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707441090427, Q := 2507632807680, lo := 526876, hi := 1053749, k := 17369753343215, N0 := 83753384491699432954044987951270963985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (881521651, 1), (1837943745929, 1), (2143630371041, 1)], hprime := hprime_9585, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707421094481, Q := 2507614287360, lo := 526883, hi := 1053764, k := 17369375461165, N0 := 83752147364090396115399998032810062035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1187, 1), (1871, 1), (509867, 1), (557377, 1), (781481, 1), (46631873, 1)], hprime := hprime_9586, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707361106643, Q := 2507558726400, lo := 526906, hi := 1053809, k := 17368241815015, N0 := 83748436036084808355184943490378088985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (5849, 1), (5447300327014232259868270279, 1)], hprime := hprime_9587, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707081163399, Q := 2507299441920, lo := 527012, hi := 1054022, k := 17362951466315, N0 := 83731117592685600129293007349218415285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6930127, 1), (43169815781, 1), (11605884195670757, 1)], hprime := hprime_9588, heq := rfl },
  { C := 3380195, D := 1824768, P := 2707061167453, Q := 2507280921600, lo := 527020, hi := 1054037, k := 17362573584265, N0 := 83729880629541131557807763069609711735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (270407, 1), (13972038203570646007129933, 1)], hprime := hprime_9589, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706941191777, Q := 2507169799680, lo := 527065, hi := 1054128, k := 17360306291965, N0 := 83722459042549649773916000637285055235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (10009, 1), (6987707, 1), (530650721, 1), (1051067405587, 1)], hprime := hprime_9590, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706821216101, Q := 2507058677760, lo := 527111, hi := 1054219, k := 17358038999665, N0 := 83715037784487304524343729482664795535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (431, 1), (16553, 1), (19787627, 1), (225601515600757741, 1)], hprime := hprime_9591, heq := rfl },
  { C := 3380195, D := 1824768, P := 1851114702977, Q := 1714500103680, lo := 5271584, hi := 10543165, k := 1186954551965, N0 := 39151666537636394542503846398113275235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (19051, 1), (3741307, 1), (8866613116632750433, 1)], hprime := hprime_9592, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706641252587, Q := 2506891994880, lo := 527179, hi := 1054355, k := 17354638061215, N0 := 83703906514135917651834368896430149985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (8627, 1), (4603253483, 1), (3013948135495976551, 1)], hprime := hprime_9593, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706541272857, Q := 2506799393280, lo := 527217, hi := 1054431, k := 17352748650965, N0 := 83697722794844029908806451757401288235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9696766595911, 1), (21054770519710134047, 1)], hprime := hprime_9594, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706461289073, Q := 2506725312000, lo := 527247, hi := 1054492, k := 17351237122765, N0 := 83692775983875087981543863685030397235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (632813, 1), (531133820621, 1), (3349252060171, 1)], hprime := hprime_9595, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706341313397, Q := 2506614190080, lo := 527293, hi := 1054583, k := 17348969830465, N0 := 83685356041529288869249557641227724735, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (10117380462728010507142289846723, 1)], hprime := hprime_9596, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706241333667, Q := 2506521588480, lo := 527331, hi := 1054659, k := 17347080420215, N0 := 83679173007506435572720580664083022985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (28081, 1), (943292210258462815457347649, 1)], hprime := hprime_9597, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706121357991, Q := 2506410466560, lo := 527376, hi := 1054750, k := 17344813127915, N0 := 83671753668197386773345341962738411285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (1395593, 1), (6774336390881852740471889, 1)], hprime := hprime_9598, heq := rfl },
  { C := 3380195, D := 1824768, P := 2706041374207, Q := 2506336385280, lo := 527407, hi := 1054810, k := 17343301599715, N0 := 83666807624729763426161566871677779485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (2971, 1), (6613879, 1), (179619514115514359437, 1)], hprime := hprime_9599, heq := rfl }]
